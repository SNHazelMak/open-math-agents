import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import sys
import time

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "4"

import numpy as np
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
CUTS = [(tuple(s + sc), tuple(np.argsort(s + sc)), 256) for s, sc in P.cuts]
TRIPLES = ((0, 5, 7), (1, 2, 3))
PINS = [(t + tuple(i for i in range(8) if i not in t), None, 64) for t in TRIPLES]
PINS = [(t, tuple(np.argsort(t)), d) for t, _, d in PINS]
DIAG = np.diag_indices(256)
SHIFT = 0.002
MU = 0.075 * 0.35
TAUS = (3e-4, 3e-5, 3e-6, 3e-7)
FRACTIONS = (0.20, 0.45, 0.70, 1.0)
GTOL = 1e-6
PIN_TOL = 1e-8


def norm(x):
    return float(np.linalg.norm(x.ravel()))


def unit(x):
    return np.ascontiguousarray(x / norm(x)).reshape(-1)


def tangent(x, v):
    return v - x * np.vdot(x, v).real


def flat(x, cut):
    axes, _, d = cut
    return x.reshape(P.shape).transpose(axes).reshape(d, -1)


def unflat(m, cut):
    return m.reshape(P.shape).transpose(cut[1]).ravel()


def score(x):
    return P.metrics(x.reshape(P.shape))["max_err"]


def pin_residual(x):
    vals = []
    for cut in PINS:
        m = flat(x, cut)
        vals.append(norm(64 * (m @ m.conj().T) - np.eye(64)) / 8)
    return vals


def traceless_part(m):
    # Orthogonal projection onto tensor products with three traceless factors.
    r = m.reshape((4,) * 6)
    eye = np.eye(4)[:, :, None, None, None, None] / 4
    for i in range(3):
        t = np.moveaxis(r, (i, i + 3), (0, 1))
        t = t - eye * np.trace(t)[None, None, ...]
        r = np.moveaxis(t, (0, 1), (i, i + 3))
    return r.reshape(64, 64)


def pin_data(x):
    mats = [flat(x, cut) for cut in PINS]
    return [(m, 8 * traceless_part(m @ m.conj().T)) for m in mats]


def exact_weights(x):
    return [norm(c) ** 2 for _, c in pin_data(x)]


class Pins:
    def __init__(self):
        self.dual = np.zeros((2, 64, 64), complex)
        self.rho = 2.0

    def value_grad(self, x):
        value = 0.0
        g = np.zeros_like(x)
        for cut, z, (m, c) in zip(PINS, self.dual, pin_data(x)):
            value += np.vdot(z + (self.rho / 2) * c, c).real
            g += unflat(16 * ((z + self.rho * c) @ m), cut)
        return float(value), tangent(x, g)

    def update(self, x, stage):
        for i, (_, c) in enumerate(pin_data(x)):
            self.dual[i] += self.rho * c
        self.rho *= 4 if stage < 3 else 1


def components(x, mu, grad=True, spectral=False):
    vals = np.empty(len(CUTS))
    rows = np.empty((len(CUTS), x.size), dtype=x.dtype) if grad else None
    min_eig = None
    for i, cut in enumerate(CUTS):
        m = flat(x, cut)
        c = zherk(256, m, lower=1)
        if spectral:
            e = float(np.linalg.eigvalsh(c, UPLO="L")[0])
            min_eig = e if min_eig is None else min(min_eig, e)
        c[DIAG] -= 1
        diag = c.diagonal().real
        vals[i] = (2 * norm(c) ** 2 - np.dot(diag, diag)) / 256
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
                g += 2 * mu * (m / (1 + SHIFT) - inv_m)
        if grad:
            rows[i] = tangent(x, unflat(g, cut))
    return vals, rows, min_eig


def smooth(vals, rows, tau):
    a = (vals - vals.max()) / tau
    lse = logsumexp(a)
    return float(vals.max() + tau * (lse - np.log(len(vals)))), np.exp(a - lse) @ rows


def pair_kick(x, rng, case):
    strength, count = ((0.20, 2), (0.45, 3), (0.75, 4))[case]
    pairs = []
    for _ in range(count):
        a, b = sorted(int(i) for i in rng.choice(8, 2, replace=False))
        cut = (a, b) + tuple(i for i in range(8) if i not in (a, b))
        cut = (cut, tuple(np.argsort(cut)), 16)
        h = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        h = (h + h.conj().T) / 2
        e, v = np.linalg.eigh(h)
        gate = (v * np.exp(1j * strength * e / np.sqrt(np.mean(e * e)))) @ v.conj().T
        x = unflat(gate @ flat(x, cut), cut)
        pairs.append((a, b))
    return unit(x), {"strength": strength, "pairs": pairs}


def active_gradient(vals, rows, gap):
    mask = vals >= vals.max() - gap
    active = rows[mask]
    gram = (active @ active.conj().T).real
    count = len(active)
    scale = max(float(np.max(gram.diagonal())), 1e-30)
    scaled = gram / scale
    res = minimize(
        lambda w: (0.5 * w @ scaled @ w, scaled @ w),
        np.full(count, 1 / count), jac=True, method="SLSQP",
        bounds=[(0, 1)] * count,
        constraints=[{"type": "eq", "fun": lambda w: w.sum() - 1, "jac": lambda w: np.ones_like(w)}],
        options={"ftol": 1e-14, "maxiter": 500},
    )
    w = np.maximum(res.x, 0)
    w /= w.sum()
    g = w @ active
    return g, {"gap_squared_objective": gap, "active": count, "norm": norm(g), "qp_ok": bool(res.success)}


def linearized_pins(x, deadline):
    data = pin_data(x)

    def forward(v):
        out = []
        for cut, (m, _) in zip(PINS, data):
            a = flat(v, cut) @ m.conj().T
            out.append(8 * traceless_part(a + a.conj().T))
        return np.array(out).ravel().view(np.float64)

    def adjoint(b):
        g = np.zeros_like(x)
        for cut, (m, _), zi in zip(PINS, data, b.view(np.complex128).reshape(2, 64, 64)):
            g += unflat(16 * (zi @ m), cut)
        return tangent(x, g)

    def correction(b, ridge, iters):
        def op(q):
            if time.monotonic() >= deadline:
                raise TimeUp
            return forward(adjoint(q)) + ridge * q

        z, info = cg(LinearOperator((b.size, b.size), matvec=op, dtype=float), b,
                     rtol=1e-6, maxiter=iters)
        return adjoint(z), int(info)

    c = np.array([ci for _, ci in data]).ravel().view(np.float64)
    return c, forward, correction


def polish_pin(x, deadline, t):
    for i in range(12):
        if time.monotonic() >= deadline or max(exact_weights(x)) <= 1e-16:
            break
        c, _, correction = linearized_pins(x, deadline)
        try:
            v, info = correction(c, ridge=1e-6, iters=140)
        except TimeUp:
            break
        for step in (1, 0.5, 0.25, 0.1):
            y = unit(x - step * v)
            a3 = exact_weights(y)
            if sum(a3) < 0.999 * norm(c)**2:
                x = y
                t.log("pin_polish", iteration=i, cg_info=info, A3=a3, step=step,
                      score=t.consider(x, "pin_polish", arm_best=max(a3) <= PIN_TOL))
                break
        else:
            break
    return x


def diagnostics(x, mu, pin, tau, witness=False):
    vals, rows, mineig = components(x, mu, spectral=True)
    loss, g = smooth(vals, rows, tau)
    best_two = np.sort(vals)[-2:]
    result = dict(score=score(x), loss=loss, grad=norm(g), max_objective=float(vals.max()),
                  objective_top_gap=float(best_two[1] - best_two[0]), pin_residual=pin_residual(x),
                  A3=exact_weights(x), min_scaled_eig=mineig)
    if pin:
        pin_loss, pin_grad = pin.value_grad(x)
        result.update(augmented_loss=loss + pin_loss, augmented_grad=norm(g + pin_grad),
                      penalty=pin.rho, pin_feasible=max(result["A3"]) <= PIN_TOL)
        rows = rows + pin_grad
    gaps = (1e-12, 1e-9, 1e-7, 1e-5, 1e-3)
    ds = [active_gradient(vals, rows, gap) for gap in gaps]
    result["active"] = [d for _, d in ds]
    if witness:
        trials = []
        for v, d in ds:
            if norm(v) < 1e-12:
                continue
            steps = (1e-11, 1e-10, 1e-9, 1e-8) if d["gap_squared_objective"] == gaps[0] else ()
            for step in steps + (1e-5, 1e-4, 1e-3, 1e-2):
                y = unit(x - step * v / norm(v))
                obj = float(components(y, mu, grad=False)[0].max()) if mu else None
                trials.append((d["gap_squared_objective"], step, score(y), obj))
        result["direction_tests"] = trials
    return result


class Trace:
    def __init__(self, name, incumbent, tag):
        self.path = HERE / f"{tag}.jsonl"
        self.arm = name
        self.start = time.monotonic()
        self.best = np.inf
        self.file = HERE / "best_state.npy"
        self.global_best = np.inf
        if self.file.exists():
            self.global_best = score(np.load(self.file).ravel())
        self.consider(incumbent, source="incumbent", arm_best=False)

    def log(self, event, **data):
        row = dict(arm=self.arm, event=event, elapsed_s=round(time.monotonic() - self.start, 3), **data)
        line = json.dumps(row, allow_nan=False)
        with self.path.open("a", encoding="utf-8") as f:
            f.write(line + "\n")
        print(line, flush=True)

    def consider(self, x, source, arm_best=True):
        x = unit(x)
        s = score(x)
        if arm_best:
            self.best = min(self.best, s)
        if s < self.global_best:
            path = self.file.with_name("best_state.new.npy")
            np.save(path, x.reshape(P.shape))
            persisted = score(np.load(path))
            if persisted < self.global_best:
                path.replace(self.file)
                self.global_best = persisted
                self.log("saved", score=persisted, source=source)
            else:
                path.unlink()
        return s


class TimeUp(Exception):
    pass


def optimize(x, deadline, t, mu, pin, tau, stage):
    iterations = evaluations = 0
    accepted = x
    next_log = time.monotonic()

    def f(z):
        nonlocal evaluations
        if time.monotonic() >= deadline:
            raise TimeUp
        raw = z.view(np.complex128)
        y = unit(raw)
        vals, rows, _ = components(y, mu)
        loss, g = smooth(vals, rows, tau)
        if pin:
            pin_loss, pin_grad = pin.value_grad(y)
            loss += pin_loss
            g += pin_grad
        evaluations += 1
        return loss, (tangent(unit(raw), g) / norm(raw)).view(np.float64)

    def cb(intermediate_result):
        nonlocal accepted, iterations, next_log
        accepted = unit(intermediate_result.x.view(np.complex128))
        a3 = exact_weights(accepted) if pin else None
        s = t.consider(accepted, stage, arm_best=not pin or max(a3) <= PIN_TOL)
        iterations += 1
        if time.monotonic() >= next_log:
            t.log("step", stage=stage, tau=tau, iterations=iterations, evaluations=evaluations,
                  score=s, best=t.best if np.isfinite(t.best) else None,
                  loss=float(intermediate_result.fun), A3=a3)
            next_log = time.monotonic() + 25

    try:
        res = minimize(f, unit(x).view(np.float64), jac=True, method="L-BFGS-B", callback=cb,
                       options={"gtol": GTOL / np.sqrt(2 * x.size), "ftol": 2e-15,
                                "maxls": 35, "maxiter": 100000, "maxcor": 16})
        why = str(res.message)
    except TimeUp:
        why = "time limit"
    t.log("stage_end", stage=stage, tau=tau, iterations=iterations, evaluations=evaluations, status=why,
          **diagnostics(accepted, mu, pin, tau))
    # Use a fixed schedule, even if an earlier objective reaches the gradient tolerance.
    return accepted


def anneal(x, duration, t, mu, pin, prefix):
    start = time.monotonic()
    for i, (fraction, tau) in enumerate(zip(FRACTIONS, TAUS)):
        x = optimize(x, start + duration * fraction, t, mu, pin, tau, f"{prefix}.{i}")
        if pin and i < len(TAUS) - 1:
            pin.update(x, i)
    return x


def bundle(x, duration, t):
    deadline = time.monotonic() + duration
    eta = 0.3
    next_log = 0
    i = rejects = 0
    while time.monotonic() < deadline:
        vals, rows, _ = components(x, 0)
        score_x = score(x)
        offset = vals.max() - vals
        gram = (rows @ rows.conj().T).real
        scale = float(gram.diagonal().max())
        for _ in range(12):
            if time.monotonic() >= deadline:
                return x, "time limit", i
            lam = offset / (eta * scale)
            a = gram / scale
            w0 = np.eye(len(vals))[int(np.argmax(vals))]
            q = minimize(lambda w: (0.5 * w @ a @ w + lam @ w, a @ w + lam),
                         w0, jac=True, method="SLSQP", bounds=[(0, 1)] * len(vals),
                         constraints=[{"type": "eq", "fun": lambda w: w.sum() - 1,
                                       "jac": lambda w: np.ones_like(w)}],
                         options={"ftol": 1e-14, "maxiter": 500})
            w = np.maximum(q.x, 0)
            w /= w.sum()
            model_gain = -float(np.max(-offset - eta * (gram @ w)))
            if model_gain <= 1e-14:
                break
            y = unit(x - eta * (w @ rows))
            actual_gain = score_x**2 - score(y)**2
            if actual_gain >= 0.15 * model_gain:
                x = y
                i += 1
                s = t.consider(x, "bundle")
                if time.monotonic() >= next_log:
                    t.log("bundle_step", iteration=i, rejections=rejects, score=s, eta=eta,
                          model_gain=model_gain, actual_gain=actual_gain, qp_ok=bool(q.success))
                    next_log = time.monotonic() + 25
                eta = min(10, eta * (1.45 if actual_gain > 0.7 * model_gain else 1))
                break
            eta *= 0.4
            rejects += 1
        else:
            return x, "line search stalled", i
        if model_gain <= 1e-14:
            return x, "model improvement below tolerance", i
    return x, "time limit", i


def checks(x):
    rng = np.random.default_rng(371)
    direction = unit(tangent(x, P.random_state(rng).ravel()))
    for pin, mu in [(None, 0), (None, MU), (Pins(), 0)]:
        def value(y):
            y = unit(y)
            a = components(y, mu, grad=False)[0]
            return TAUS[0] * (logsumexp(a / TAUS[0]) - np.log(len(a))) + (pin.value_grad(y)[0] if pin else 0)
        a, rows, _ = components(x, mu)
        g = smooth(a, rows, TAUS[0])[1]
        if pin:
            g += pin.value_grad(x)[1]
        h = 1e-5
        fd = (value(x + h * direction) - value(x - h * direction)) / (2 * h)
        ad = np.vdot(g, direction).real
        print(dict(pin=bool(pin), mu=mu, fd=fd, ad=ad, absolute_difference=abs(fd - ad)), flush=True)
        assert abs(fd - ad) < 5e-8
        if pin:
            def purity(s):
                axes = s + tuple(i for i in range(8) if i not in s)
                d = 4 ** len(s)
                m = x.reshape(P.shape).transpose(axes).reshape(d, -1)
                return d * norm(m @ m.conj().T) ** 2
            expected = [sum((-1) ** (3 - k) * purity(s)
                            for k in range(4) for s in itertools.combinations(t, k)) for t in TRIPLES]
            assert np.max(np.abs(np.array(expected) - exact_weights(x))) < 1e-12
            _, forward, _ = linearized_pins(x, time.monotonic() + 20)
            delta = (np.array([ci for _, ci in pin_data(unit(x + h * direction))])
                     - np.array([ci for _, ci in pin_data(unit(x - h * direction))])).ravel()
            assert norm(delta.view(np.float64) / (2 * h) - forward(direction)) < 5e-8


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--arm", choices=["all", "remaining", "plain", "barrier", "pin", "escape",
                                         "bundle", "check", "inspect", "verify"], default="all")
    parser.add_argument("--seconds", type=float, default=600)
    parser.add_argument("--tag", default="session1")
    args = parser.parse_args()
    incumbent_file = ROOT / "evo" / "best_state.npy"
    incumbent = unit(np.load(incumbent_file))
    if args.arm == "check":
        checks(incumbent)
        return
    if args.arm == "inspect":
        for mu in (0, MU):
            print(json.dumps(dict(mu=mu, **diagnostics(incumbent, mu, None, TAUS[-1],
                                                     witness=True))))
        return
    best_file = HERE / "best_state.npy"
    if args.arm == "verify":
        x = np.load(best_file)
        assert x.shape == P.shape and abs(norm(x) - 1) < 5e-15
        print(json.dumps(dict(score=score(x), incumbent=score(incumbent), norm=norm(x),
                              incumbent_overlap_sq=float(abs(np.vdot(x.ravel(), incumbent)) ** 2),
                              A3=exact_weights(x.ravel()), sha256=hashlib.sha256(best_file.read_bytes()).hexdigest(),
                              diagnostics=diagnostics(x.ravel(), 0, None, TAUS[-1]))))
        return
    order = ["plain", "barrier", "pin", "escape"]
    arms = {"all": order, "remaining": order[1:]}.get(args.arm, [args.arm])
    for arm in arms:
        t = Trace(arm, incumbent, args.tag)
        t.log("warm_start", sha256=hashlib.sha256(incumbent_file.read_bytes()).hexdigest(),
              seconds=args.seconds, score=score(incumbent))
        mu, pin = (MU if arm == "barrier" else 0), (Pins() if arm == "pin" else None)
        t.log("incumbent_diagnostics", **diagnostics(incumbent, mu, False, TAUS[-1],
                                                     witness=arm in ("plain", "barrier")))
        if arm == "bundle":
            t.consider(incumbent, "start")
            x, status, steps = bundle(incumbent, args.seconds, t)
            t.log("endpoint", status=status, steps=steps, **diagnostics(x, 0, None, TAUS[-1], witness=True))
        elif arm == "escape":
            rng = np.random.default_rng(94317)
            for case in range(3):
                x, params = pair_kick(incumbent, rng, case)
                t.log("kick", case=case, overlap_sq=float(abs(np.vdot(x, incumbent)) ** 2),
                      score=t.consider(x, f"kick.{case}"), **params)
                x = anneal(x, args.seconds / 3, t, mu, pin, f"kick.{case}")
                t.log("endpoint", case=case, **diagnostics(x, mu, pin, TAUS[-1]))
        else:
            x = incumbent
            t.log("start", **diagnostics(x, mu, pin, TAUS[0]))
            t.consider(x, "start", arm_best=not pin)
            if pin:
                deadline = time.monotonic() + args.seconds
                x = anneal(x, 0.85 * args.seconds, t, mu, pin, arm)
                x = polish_pin(x, deadline, t)
                report = diagnostics(x, mu, pin, TAUS[-1])
                _, forward, correction = linearized_pins(x, time.monotonic() + 10)
                vals, rows, _ = components(x, 0)
                g = smooth(vals, rows, TAUS[-1])[1]
                try:
                    v, info = correction(forward(g), ridge=1e-8, iters=140)
                    report.update(projected_grad=norm(g - v), projected_grad_cg_info=info)
                except TimeUp:
                    report["projected_grad"] = None
                t.log("endpoint", **report)
            else:
                x = anneal(x, args.seconds, t, mu, pin, arm)
                t.log("endpoint", **diagnostics(x, mu, pin, TAUS[-1], witness=True))
        t.log("done", best=t.best if np.isfinite(t.best) else None, saved_score=score(np.load(t.file).ravel()))


if __name__ == "__main__":
    main()
