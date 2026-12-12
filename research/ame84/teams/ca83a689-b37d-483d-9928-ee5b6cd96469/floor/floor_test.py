import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import sys
import time

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "3"

import numpy as np
from scipy.linalg import polar, schur
from scipy.linalg.blas import zhemm, zherk
from scipy.linalg.lapack import zpotrf, zpotrs
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, cg
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
SITES = tuple(range(8))
ARMS = ("plain", "barrier", "pin", "escape")
TRIPLES = ((0, 5, 7), (1, 2, 3))
G2 = (2, 7, 0, 5, 6, 3, 4, 1)
G3 = (5, 2, 3, 1, 4, 7, 6, 0)
G6 = tuple(G2[i] for i in G3)
SHIFT = 0.002
PIN_TOL = 1e-10
DIAG = np.diag_indices(P.D)
IDENTITY = np.eye(4, dtype=np.complex128)


def spec(s):
    axes = tuple(s) + tuple(i for i in SITES if i not in s)
    return axes, tuple(np.argsort(axes)), 4 ** len(s)


CUTS = [spec(s) for s, _ in P.cuts]
PINS = [spec(s) for s in TRIPLES]


def norm(x):
    return float(np.linalg.norm(x.ravel()))


def unit(x):
    return np.ascontiguousarray(x.reshape(-1) / norm(x), dtype=np.complex128)


def tangent(x, v):
    return v - x * np.vdot(x, v).real


def flat(x, cut):
    return x.reshape(P.shape).transpose(cut[0]).reshape(cut[2], -1)


def unflat(m, cut):
    return m.reshape(P.shape).transpose(cut[1]).ravel()


def score(x):
    return P.metrics(x.reshape(P.shape))["max_err"]


def local(x, u, i):
    a = np.moveaxis(x.reshape(P.shape), i, 0)
    return np.moveaxis((u @ a.reshape(4, -1)).reshape(a.shape), 0, i).ravel()


def orbit(start, p):
    o = [start]
    while p[o[-1]] != start:
        o.append(p[o[-1]])
    return o


def random_unitary(rng, dim, angle):
    h = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    e, v = np.linalg.eigh(h + h.conj().T)
    return (v * np.exp(1j * angle * e / np.sqrt(np.mean(e * e)))) @ v.conj().T


class Space:
    def __init__(self, name, p=None, gates=None, order=1):
        self.name, self.p, self.gates, self.order = name, p, gates, order
        self.cuts, sizes = [], []
        remaining = {tuple(sorted(s)): k for k, (s, _) in enumerate(P.cuts)}
        while remaining:
            s = next(iter(remaining))
            self.cuts.append(CUTS[remaining[s]])
            seen = set()
            for _ in range(order):
                seen.add(tuple(sorted(s if 0 in s else (i for i in SITES if i not in s))))
                if p is not None:
                    s = tuple(p[i] for i in s)
            for t in seen:
                remaining.pop(t)
            sizes.append(len(seen))
        self.weights = np.asarray(sizes, dtype=float) / len(CUTS)
        if p is not None:
            self.index = np.arange(4**8).reshape(P.shape).transpose(p).ravel()
            self.phase = np.ones(P.shape, dtype=complex)
            for i, diag in enumerate(gates):
                self.phase *= diag.reshape((1,) * i + (4,) + (1,) * (7 - i))
            self.phase = self.phase.ravel()

    def act(self, x):
        return self.phase * x[self.index]

    def project(self, x):
        if self.order == 1:
            return x
        y = x.copy()
        for _ in range(1, self.order):
            x = self.act(x)
            y += x
        return y / self.order

    def retract(self, x):
        return unit(self.project(x))

    def residual(self, x):
        return norm(self.act(x) - x) if self.order > 1 else 0.0


def canonical_twist(x, p, gates, base_order):
    """Use local bases that put the twist into a permutation times diagonal phases."""
    done = set()
    holonomies = []
    y = x
    for i in SITES:
        if i in done:
            continue
        cycle = orbit(i, p)
        done.update(cycle)
        walk = [IDENTITY]
        for j in cycle:
            walk.append(walk[-1] @ gates[j])
        d, v = schur(walk[-1], output="complex")
        for j, w in zip(cycle, walk):
            y = local(y, v.conj().T @ w, j)
        spectrum = d.diagonal()
        holonomies.append((cycle, np.angle(spectrum / spectrum[0])))
    for order in range(base_order, 8 * base_order + 1, base_order):
        phase_steps = [a * (order // len(c)) / (2 * np.pi) for c, a in holonomies]
        if all(np.max(abs(a - np.rint(a))) < 3e-5 for a in phase_steps):
            break
    else:
        return None
    phases = [np.ones(4, complex) for _ in SITES]
    for (cycle, _), steps in zip(holonomies, phase_steps):
        phases[cycle[-1]] = np.exp(2j * np.pi * np.rint(steps) / (order // len(cycle)))
    y = unit(y)
    space = Space("twisted", p, phases, order)
    eigenphase = np.angle(np.vdot(y, space.act(y)))
    space.phase *= np.exp(-2j * np.pi * np.rint(order * eigenphase / (2 * np.pi)) / order)
    return space, y


def fit_twist(x, log, seconds):
    rng = np.random.default_rng(19241)
    deadline = time.monotonic() + seconds
    target = [flat(x, spec((i,))) for i in SITES]
    best = None
    for attempt in itertools.count():
        if attempt and time.monotonic() >= deadline:
            break
        p, order = (G6, 6) if attempt % 3 != 1 else (G2, 2)
        gates = [IDENTITY.copy() if attempt < 2 else random_unitary(rng, 4, 0.35)
                 for _ in SITES]
        y = x.reshape(P.shape).transpose(p).ravel()
        for i in SITES:
            y = local(y, gates[i], i)
        overlap = 0.0
        for sweep in range(160):
            for i in SITES:
                corr, _ = polar(target[i] @ flat(y, spec((i,))).conj().T)
                gates[i] = corr @ gates[i]
                y = local(y, corr, i)
            new = abs(np.vdot(x, y))
            if new > 1 - 1e-13 or new - overlap < 5e-14 or time.monotonic() >= deadline:
                break
            overlap = new
        if new < 1 - 1e-8:
            log("symmetry_fit_miss", attempt=attempt, permutation_order=order, als_overlap=float(new))
            continue
        can = canonical_twist(x, p, gates, order)
        if can is None:
            log("symmetry_closure_miss", attempt=attempt, permutation_order=order, als_overlap=float(new))
            continue
        space, rotated = can
        y = space.retract(rotated)
        loss = norm(y - rotated)
        residual = space.residual(y)
        log("symmetry_fit", attempt=attempt, permutation_order=order, order=space.order,
            sweeps=sweep + 1, als_overlap=float(new), projection_distance=loss,
            residual=residual, cut_orbits=len(space.cuts))
        if residual < 1e-9 and loss < 1e-5:
            record = (order != 6, space.order, loss, space, y)
            if best is None or record[:3] < best[:3]:
                best = record
            if order == 6 and loss < 1e-8:
                return space, y
    if best is not None:
        return best[3:]
    raise RuntimeError("could not recover an incumbent-preserving twist")


def traceless(m):
    a = m.reshape((4,) * 6)
    eye = IDENTITY[:, :, None, None, None, None] / 4
    for i in range(3):
        r = np.moveaxis(a, (i, i + 3), (0, 1))
        a = np.moveaxis(r - eye * np.trace(r)[None, None, ...], (0, 1), (i, i + 3))
    return a.reshape(64, 64)


def pin_data(x):
    mats = [flat(x, cut) for cut in PINS]
    return [(m, 8 * traceless(m @ m.conj().T)) for m in mats]


def weights3(x):
    return [norm(c) ** 2 for _, c in pin_data(x)]


class Pins:
    def __init__(self):
        self.dual = np.zeros((2, 64, 64), complex)
        self.rho = 2.0

    def fg(self, x):
        value = 0.0
        g = np.zeros_like(x)
        for cut, z, (m, c) in zip(PINS, self.dual, pin_data(x)):
            value += np.vdot(z + (self.rho / 2) * c, c).real
            g += unflat(16 * ((z + self.rho * c) @ m), cut)
        return float(value), g

    def update(self, x):
        for i, (_, c) in enumerate(pin_data(x)):
            self.dual[i] += self.rho * c
        self.rho *= 4


def cuts_fg(x, space, mu=0.0, grad=True, spectral=False):
    vals = np.empty(len(space.cuts))
    rows = np.empty((len(space.cuts), x.size), dtype=x.dtype) if grad else None
    mineig = np.inf
    for i, cut in enumerate(space.cuts):
        m = flat(x, cut)
        c = zherk(P.D, m, lower=1)
        if spectral:
            mineig = min(mineig, float(np.linalg.eigvalsh(c, UPLO="L")[0]))
        c[DIAG] -= 1
        diag = c.diagonal().real
        vals[i] = (2 * norm(c)**2 - np.dot(diag, diag)) / P.D
        if grad:
            g = 4 * zhemm(1, c, m, lower=1)
        if mu:
            c[DIAG] += 1 + SHIFT
            chol, info = zpotrf(c, lower=1, overwrite_a=True, clean=False)
            if info:
                raise ArithmeticError(f"Cholesky: {info}")
            vals[i] += mu * (np.log1p(SHIFT) - 2 * np.log(chol.diagonal().real).mean())
            if grad:
                inv_m, info = zpotrs(chol, m, lower=1)
                if info:
                    raise ArithmeticError(f"Cholesky solve: {info}")
                g -= 2 * mu * inv_m
        if grad:
            rows[i] = tangent(x, unflat(g, cut))
    return vals, rows, mineig


def smooth(x, space, tau, mu, pin):
    vals, rows, _ = cuts_fg(x, space, mu)
    a = (vals - vals.max()) / tau + np.log(space.weights)
    lse = logsumexp(a)
    f, g = float(vals.max() + tau * lse), np.exp(a - lse) @ rows
    if pin:
        fp, gp = pin.fg(x)
        f, g = f + fp, g + gp
    return f, tangent(x, space.project(g))


class Deadline(Exception):
    pass


class Trace:
    def __init__(self, tag, save):
        self.path = HERE / f"{tag}.jsonl"
        self.file = HERE / "best_state.npy"
        self.save = save
        self.start = time.monotonic()
        self.high = np.inf
        self.baseline = self.best = np.inf
        self.cell = "setup"

    def log(self, event, **data):
        r = dict(event=event, cell=self.cell, elapsed=round(time.monotonic() - self.start, 3), **data)
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(r, allow_nan=False) + "\n")

    def consider(self, x, source, a3=None):
        # Score exactly the array that would be persisted.
        x = unit(x).reshape(P.shape)
        s = score(x)
        prev = self.best
        if a3 is None or max(a3) <= PIN_TOL:
            self.best = min(self.best, s)
        if s < self.high:
            if self.save:
                tmp = self.file.with_name("best_state.new.npy")
                with tmp.open("wb") as f:
                    np.save(f, x, allow_pickle=False)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp, self.file)
            self.high = s
            self.log("best_seen", score=s, source=source, saved=self.save, A3=a3)
        if self.best < prev:
            self.log("cell_best", score=self.best, source=source, A3=a3)
        return s


def optimize(x, space, stop, tr, tau, mu, pin, stage):
    phase = np.exp(1j * np.angle(x[np.argmax(abs(x))]))
    origin = np.ascontiguousarray(x / phase)
    accepted = x
    calls = steps = 0
    next_log = 0.0

    def objective(packed):
        nonlocal calls
        if time.monotonic() >= stop:
            raise Deadline
        z = space.project(packed.view(np.complex128))
        nz = norm(z)
        y = z / nz
        f, g = smooth(y, space, tau, mu, pin)
        calls += 1
        return f, (g / nz).view(np.float64)

    def callback(intermediate_result):
        nonlocal accepted, steps, next_log
        accepted = space.retract(phase * intermediate_result.x.view(np.complex128))
        a3 = weights3(accepted) if pin else None
        s = tr.consider(accepted, stage, a3)
        steps += 1
        if time.monotonic() >= next_log:
            next_log = time.monotonic() + 20
            tr.log("step", stage=stage, steps=steps, evaluations=calls,
                   score=s, loss=float(intermediate_result.fun), A3=a3)

    try:
        r = minimize(objective, origin.view(np.float64), jac=True, method="L-BFGS-B",
                     callback=callback, options={"gtol": 2e-10, "ftol": 2e-15,
                                                 "maxls": 35, "maxcor": 16})
        why = str(r.message)
    except Deadline:
        why = "budget"
    tr.log("stage_end", stage=stage, evaluations=calls, steps=steps, status=why,
           tau=tau, mu=mu, rho=pin.rho if pin else None)
    return accepted


def pin_polish(x, space, stop, tr):
    for it in range(30):
        if time.monotonic() >= stop:
            break
        data = pin_data(x)
        c = np.array([ci for _, ci in data]).ravel().view(np.float64)
        if norm(c)**2 < 1e-19:
            break

        def adj(q):
            z = q.view(np.complex128).reshape(2, 64, 64)
            g = sum(unflat(16 * (zi @ m), cut) for cut, (m, _), zi in zip(PINS, data, z))
            return tangent(x, space.project(g))

        def op(q):
            if time.monotonic() >= stop:
                raise Deadline
            g = adj(q)
            a = [flat(g, cut) @ m.conj().T for cut, (m, _) in zip(PINS, data)]
            return np.array([8 * traceless(r + r.conj().T) for r in a]).ravel().view(np.float64) + 1e-7 * q

        try:
            z, info = cg(LinearOperator((c.size, c.size), matvec=op, dtype=float),
                         c, rtol=5e-6, maxiter=110)
        except Deadline:
            break
        direction = adj(z)
        for step in (1, 0.5, 0.25, 0.1):
            y = space.retract(x - step * direction)
            a3 = weights3(y)
            if sum(a3) < 0.999 * norm(c)**2:
                x = y
                tr.log("pin_restore", step=step, iteration=it, cg_info=int(info), A3=a3,
                       score=tr.consider(x, "pin_restore", a3))
                break
        else:
            break
    return x


def qp(gram, shift):
    n = len(shift)
    scale = max(float(np.max(gram.diagonal())), 1e-30)
    a, b = gram / scale, shift / scale
    r = minimize(lambda w: (0.5 * w @ a @ w + b @ w, a @ w + b),
                 np.eye(n)[int(np.argmin(b))], jac=True, method="SLSQP",
                 bounds=[(0, 1)] * n,
                 constraints=[{"type": "eq", "fun": lambda w: w.sum() - 1,
                               "jac": lambda w: np.ones(n)}],
                 options={"ftol": 1e-14, "maxiter": 120})
    w = np.maximum(r.x, 0)
    return w / w.sum(), bool(r.success)


def diagnose(x, space, tr, witness=False, pin=None, spectra=False):
    a3 = weights3(x)
    s = tr.consider(x, "diagnostic", a3 if pin else None)
    vals, rows, mineig = cuts_fg(x, space, spectral=spectra)
    if space.order != 1:
        rows = np.array([space.project(g) for g in rows])
    gram = (rows @ rows.conj().T).real
    active = []
    for gap in (1e-12, 1e-8, 1e-6, 1e-4, 1e-3):
        mask = vals >= vals.max() - gap
        sub = gram[np.ix_(mask, mask)]
        w, ok = qp(sub, np.zeros(len(sub)))
        g = w @ rows[mask]
        ng = norm(g)
        row = dict(gap_squared=gap, count=int(mask.sum()), grad_norm=ng, qp_ok=ok)
        if witness and ng > 1e-13:
            steps = (1e-9, 1e-7, 1e-5, 1e-4, 1e-3) if gap <= 1e-8 else (1e-5, 1e-3)
            trials = [(step, tr.consider(space.retract(x - step * g / ng), "witness"))
                      for step in steps]
            row["best_trial"] = min(trials, key=lambda a: a[1])
        active.append(row)
    tr.log("diagnostic", score=s, A3=a3, active=active,
           residual=space.residual(x), min_scaled_eig=mineig if spectra else None)


def start_witness(x, tr):
    vals, rows, _ = cuts_fg(x, Space("full"))
    active = rows[vals >= vals.max() - 1e-12]
    w, ok = qp((active @ active.conj().T).real, np.zeros(len(active)))
    g = w @ active
    gnorm = norm(g)
    if gnorm > 1e-13:
        step = 1e-4
        candidate = tr.consider(unit(x - step * g / gnorm), "incumbent_witness")
        tr.log("incumbent_witness", step=step, score=candidate, delta=candidate - tr.baseline,
               active=len(active), grad_norm=gnorm, qp_ok=ok)


def bundle(x, space, deadline, tr):
    eta = 0.2
    sx = score(x)
    k = rejects = 0
    next_log = 0.0
    while time.monotonic() < deadline:
        vals, rows, _ = cuts_fg(x, space)
        if space.order != 1:
            rows = np.array([space.project(g) for g in rows])
        gram = (rows @ rows.conj().T).real
        offsets = vals.max() - vals
        gain = 0.0
        for _ in range(18):
            if time.monotonic() >= deadline:
                break
            w, ok = qp(gram, offsets / eta)
            gain = float(np.min(offsets + eta * gram @ w))
            if gain < 2e-15:
                break
            y = space.retract(x - eta * (w @ rows))
            sy = tr.consider(y, "bundle_trial")
            actual = sx**2 - sy**2
            if actual >= 0.1 * gain:
                x, sx, k = y, sy, k + 1
                eta = min(2.0, eta * (1.6 if actual > 0.65 * gain else 1))
                if time.monotonic() >= next_log:
                    tr.log("bundle_step", iteration=k, score=sx, actual=actual, model=gain, qp_ok=ok)
                    next_log = time.monotonic() + 20
                break
            eta *= 0.45
            rejects += 1
        else:
            break
        if gain < 2e-15 or time.monotonic() >= deadline:
            break
    tr.log("bundle_end", steps=k, rejected=rejects, score=sx)
    return x


def kick(x, space, rng, case):
    strength, count = ((0.20, 2), (0.45, 3), (0.75, 4))[case]
    pairs = []
    y = x
    for _ in range(count):
        pair = tuple(sorted(int(i) for i in rng.choice(8, 2, replace=False)))
        cut = spec(pair)
        y = unflat(random_unitary(rng, 16, strength) @ flat(y, cut), cut)
        pairs.append(pair)
    return space.retract(y), pairs, strength


def continuation(x, space, seconds, tr, arm):
    start = time.monotonic()
    pin = Pins() if arm == "pin" else None
    if pin:
        schedule = ((0.18, 3e-4, 0), (0.38, 3e-5, 0), (0.59, 3e-6, 0), (0.81, 3e-7, 0))
    elif arm == "escape":
        schedule = ((0.28, 3e-3, 0), (0.59, 3e-4, 0), (0.83, 3e-6, 0))
    else:
        mu = 0.02625 if arm == "barrier" else 0
        schedule = ((0.20, 3e-4, mu), (0.41, 3e-5, mu), (0.62, 3e-6, mu), (0.82, 3e-7, mu / 4))
    for stage, (frac, tau, mu) in enumerate(schedule):
        x = optimize(x, space, start + frac * seconds, tr, tau, mu, pin, stage)
        if pin:
            pin.update(x)
    if pin:
        x = pin_polish(x, space, start + seconds, tr)
    else:
        x = bundle(x, space, start + seconds, tr)
    return x, pin


def check(x, full, space, tr):
    a, _, _ = cuts_fg(x, full, grad=False)
    b, _, _ = cuts_fg(x, space, grad=False)
    assert abs(max(a) - max(b)) < 2e-11
    assert abs(max(a) - score(x)**2) < 2e-12
    rng = np.random.default_rng(91771)
    v = unit(tangent(x, space.project(P.random_state(rng).ravel())))
    h = 1e-5
    checks = []
    for mu, pin in ((0, None), (0.02625, None), (0, Pins())):
        f, g = smooth(x, space, 3e-4, mu, pin)
        fp = smooth(unit(x + h * v), space, 3e-4, mu, pin)[0]
        fm = smooth(unit(x - h * v), space, 3e-4, mu, pin)[0]
        err = abs((fp - fm) / (2 * h) - np.vdot(g, v).real)
        assert err < 5e-8, err
        checks.append(err)
    def scaled_purity(s):
        m = flat(x, spec(s))
        return 4 ** len(s) * norm(m @ m.conj().T)**2

    expected = [sum((-1)**(3 - k) * scaled_purity(s)
                    for k in range(4) for s in itertools.combinations(t, k)) for t in TRIPLES]
    mismatch = max(abs(np.array(expected) - weights3(x)))
    assert mismatch < 1e-12
    tr.log("checks_passed", finite_differences=checks, A3_identity_mismatch=float(mismatch),
           space=space.name, score=score(x), residual=space.residual(x))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=305, help="wall budget per cell")
    parser.add_argument("--fit-seconds", type=float, default=75)
    parser.add_argument("--tag", default="session1")
    parser.add_argument("--space", choices=("both", "full", "twisted"), default="both")
    parser.add_argument("--arm", choices=("all", *ARMS), default="all")
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    if not (args.seconds > 0 and args.fit_seconds > 0 and args.tag.isidentifier()):
        parser.error("positive budgets and an identifier tag are required")
    tr = Trace(args.tag, not (args.smoke or args.check or args.witness))
    incumbent = ROOT / "evo" / "best_state.npy"
    raw = np.load(incumbent, allow_pickle=False)
    if raw.shape != P.shape:
        raise ValueError("wrong incumbent shape")
    x = unit(raw)
    tr.baseline = score(raw)
    tr.log("incumbent", score=tr.baseline, A3=weights3(x),
           sha256=hashlib.sha256(incumbent.read_bytes()).hexdigest(),
           seconds_per_cell=args.seconds, threads=3)
    tr.consider(x, "incumbent")
    if not (args.check or args.smoke) or args.witness:
        start_witness(x, tr)
    if args.witness:
        return
    full = Space("full")
    setups = [(full, x)] if args.space != "twisted" else []
    if args.space != "full":
        try:
            twisted, y = fit_twist(x, tr.log, args.fit_seconds)
        except RuntimeError as e:
            tr.log("symmetry_unavailable", reason=str(e))
            if args.check or args.space == "twisted":
                raise
        else:
            tr.log("symmetry_start", score=score(y), order=twisted.order,
                   gauge="locally_rotated", residual=twisted.residual(y))
            setups.append((twisted, y))
    if args.check:
        for space, seed in setups:
            check(seed, full, space, tr)
            tr.cell = f"{space.name}_start"
            diagnose(seed, space, tr, witness=True, spectra=True)
        return
    arms = ARMS if args.arm == "all" else (args.arm,)
    for arm, (space, seed) in itertools.product(arms, setups):
        tr.cell = f"{space.name}_{arm}"
        tr.best = np.inf
        pin = arm == "pin"
        seed_score = tr.consider(seed, "cell_start", weights3(seed) if pin else None)
        tr.log("cell_start", score=seed_score, space=space.name, order=space.order,
               budget=args.seconds, A3=weights3(seed))
        if arm == "escape":
            rng = np.random.default_rng(94317)
            for case in range(3):
                z, pairs, strength = kick(seed, space, rng, case)
                tr.log("kick", case=case, pairs=pairs, strength=strength,
                       overlap_sq=float(abs(np.vdot(z, seed))**2), score=tr.consider(z, "kick"))
                z, _ = continuation(z, space, args.seconds / 3, tr, arm)
                diagnose(z, space, tr, spectra=not args.smoke)
        else:
            z, pins = continuation(seed, space, args.seconds, tr, arm)
            diagnose(z, space, tr, pin=pins, spectra=not args.smoke)
        endpoint = score(z)
        a3 = weights3(z)
        tr.log("cell_end", score=endpoint, A3=a3, pin_feasible=max(a3) <= PIN_TOL if pin else None,
               best=tr.best if np.isfinite(tr.best) else None,
               delta_from_incumbent=tr.best - tr.baseline if np.isfinite(tr.best) else None,
               overlap_sq=float(abs(np.vdot(z, seed))**2), global_best=tr.high)
    tr.log("job_end", best=tr.high, delta_from_incumbent=tr.high - tr.baseline)


if __name__ == "__main__":
    main()
