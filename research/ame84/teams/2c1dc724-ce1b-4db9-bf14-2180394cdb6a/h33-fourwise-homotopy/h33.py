"""H33: exact Walsh probability chart and a vanishing second-basis penalty."""
import argparse
import itertools
import json
import math
import os
import sys
import time
import traceback
from pathlib import Path

START = time.monotonic()
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "4"

import numpy as np
from scipy.linalg import hadamard
from scipy.optimize import minimize
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
N = 65536
C = 2 * math.sqrt(3) - 3
H = hadamard(256).astype(float) / 16
HC = H.astype(complex)
WEIGHT = sum(((np.arange(N) >> (2*i)) & 3) != 0 for i in range(8))
HIGH = WEIGHT >= 5
MULT = np.array([math.comb(8-i, 4-i) if 1 <= i <= 4 else 0 for i in range(9)])[WEIGHT] / 70
assert HIGH.sum() == 58077


def walsh(x):
    h = HC if np.iscomplexobj(x) else H
    return (h @ x.reshape(256, 256) @ h).ravel()


def project(x):
    return walsh(HIGH * walsh(x))


def diagonal(x):
    p = abs(x.reshape(P.shape))**2
    return float(max(abs(256*p.sum(axis=axes)-1).max()
                     for axes in itertools.combinations(range(8), 4)))


def save(name, x):
    path = HERE / (name + ".npy")
    tmp = path.with_suffix(".part")
    with tmp.open("wb") as f:
        np.save(f, x.reshape(P.shape))
    os.replace(tmp, path)


def independent(x):
    errors = []
    for axes in itertools.combinations(range(8), 4):
        order = axes + tuple(i for i in range(8) if i not in axes)
        m = x.reshape(P.shape).transpose(order).reshape(256, 256)
        rho = np.einsum("ik,jk->ij", m, m.conj(), optimize=False)
        errors.append(float(np.linalg.norm(256*rho-np.eye(256))/16))
    return max(errors)


class Timeout(Exception):
    pass


class Run:
    def __init__(self, seconds):
        self.end = START + min(5400, seconds)
        self.next = START + 120
        self.best = np.inf
        self.x = None
        self.label = "start"
        self.outcomes = {}
        self.logfile = HERE / ("dry.jsonl" if seconds < 5400 else "progress.jsonl")
        self.log("start", seconds=seconds)

    def log(self, event, **data):
        with self.logfile.open("a", encoding="utf-8") as f:
            print(json.dumps(dict(t=round(time.monotonic()-START, 3), event=event,
                                  label=self.label, **data)), file=f)

    def tick(self, until):
        now = time.monotonic()
        if now >= self.next:
            if self.x is not None:
                save("checkpoint", self.x)
            self.log("checkpoint", best=self.best, endpoints=self.outcomes)
            self.next = now + 119
        if now >= min(self.end, until):
            raise Timeout

    def score(self, x, event=None):
        x = x.reshape(P.shape) / np.linalg.norm(x)
        value = P.metrics(x)["max_err"]
        if value < self.best:
            self.best, self.x = value, x.copy()
            save("best_state", x)
            if value < C - 1e-9:
                save(f"below_incumbent_{value:.12f}", x)
            self.log("best", score=value)
        if value < 1e-10:
            save("ame_candidate", x)
            self.log("ame_check", score=value, independent70=independent(x))
        if event:
            self.log(event, score=value, diag=diagonal(x))
        return value

    def cuts(self, x, until):
        self.tick(until)
        state = x.reshape(P.shape)
        e = np.empty(35)
        grads = np.empty((35, N), complex)
        for i, cut in enumerate(P.cuts):
            m = P.flatten(state, cut)
            r = 256*(m @ m.conj().T)
            r.flat[::257] -= 1
            e[i] = np.vdot(r, r).real/256
            grads[i] = P.unflatten(4*(r @ m), cut).ravel()
        # Squared residuals are objective terms only; never report them as scores.
        if e.max() < self.best**2:
            self.score(x)
        return e, grads


def smooth(e, beta):
    a = beta*e
    z = logsumexp(a)
    return z/beta, np.exp(a-z)


def second(x):
    y = walsh(x)
    a = walsh(N*abs(y)**2-1)
    b = MULT*a
    return a@b/N, 4*walsh(y*walsh(b))


def chart(seed):
    h = project(N*abs(seed)**2-1)
    scale = min(1., .999999/max(-h.min(), 1e-12))
    return np.stack((np.where(seed == 0, 0., np.angle(seed)), scale*h)), scale


def decode(z):
    return np.sqrt((1+z[1])/N)*np.exp(1j*z[0])


def pull(x, z, g, frozen):
    u = x.conj()*g
    return np.stack((u.imag, np.zeros(N) if frozen else project(u.real/(2*(1+z[1])))))


def feasible(z, d):
    # Alternate projection on a positive half-space box and the high-weight span.
    for _ in range(10):
        short = np.minimum(0, 1+z[1]+d[1]-1e-5)
        if short.min() >= -1e-7:
            break
        d[1] -= project(short)
    return min(1., .995/max(.001, np.max(-d[1]/(1+z[1]))))


def descent(run, z, frozen, beta, penalty, until, steps):
    def fg(q):
        x = decode(q)
        e, grads = run.cuts(x, until)
        f, w = smooth(e, beta)
        g = w @ grads
        if penalty:
            v, dg = second(x)
            f += penalty*v
            g += penalty*dg
        return f, pull(x, q, g, frozen).ravel()

    f, g = fg(z)
    memory = []
    for _ in range(steps):
        d = g.copy()
        coeff = []
        for s, y, rho in reversed(memory):
            coeff.append(rho*(s@d))
            d -= coeff[-1]*y
        d *= (s@y)/(y@y) if memory else N/(10+penalty)
        for (s, y, rho), a in zip(memory, reversed(coeff)):
            d += (a-rho*(y@d))*s
        d = -d.reshape(2, N)
        d *= min(1., .15/max(1e-20, np.sqrt(np.mean(d*d))))
        alpha = feasible(z, d)
        slope = g @ d.ravel()
        if slope >= 0:
            if not memory:
                break
            memory.clear()
            continue
        for _ in range(12):
            q = z+alpha*d
            fn, gn = fg(q)
            if fn <= f+1e-4*alpha*slope:
                break
            alpha *= .5
        else:
            break
        s, y = alpha*d.ravel(), gn-g
        if s@y > 1e-18:
            memory = memory[-7:] + [(s, y, 1/(s@y))]
        z[:], f, g = q, fn, gn


def polish(run, z, frozen, until):
    # Dense full-space SLSQP is quadratic in 131072 variables. Rebuild the
    # subspace spanned by the current 35 constraint normals after each solve.
    for sweep in range(4):
        x = decode(z)
        e, grads = run.cuts(x, until)
        rows = np.array([pull(x, z, g, frozen).ravel() for g in grads])
        del grads
        lam, v = np.linalg.eigh(rows @ rows.T)
        keep = lam > max(1e-20, lam.max()*1e-10)
        if not keep.any():
            return
        basis = ((v[:, keep]/np.sqrt(lam[keep])).T @ rows)*256
        del rows
        k = len(basis)
        cache = {}
        best = [e.max(), z.copy()]

        def constraints(a):
            if cache and np.array_equal(a[:-1], cache["key"]):
                return cache["e"], cache["jac"]
            q = z + (a[:-1] @ basis).reshape(2, N)
            idx = np.argmin(q[1])
            margin = 1+q[1, idx]-1e-10
            jac = np.zeros((36, k+1))
            jac[-1, :-1] = basis[:, N+idx]
            jac[:-1, -1] = 1
            if margin > 0:
                xx = decode(q)
                ee, gg = run.cuts(xx, until)
                for i, g in enumerate(gg):
                    u = xx.conj()*g
                    jac[i, :-1] = -(basis[:, :N] @ u.imag)
                    if not frozen:
                        jac[i, :-1] -= basis[:, N:] @ (u.real/(2*(1+q[1])))
                if ee.max() < best[0]:
                    best[:] = [ee.max(), q]
            else:
                ee = e
            cache.update(key=a[:-1].copy(), e=np.r_[-ee, margin], jac=jac)
            return cache["e"], jac

        result = minimize(lambda a: a[-1], np.r_[np.zeros(k), e.max()],
                          jac=lambda a: np.eye(1, k+1, k).ravel(), method="SLSQP",
                          bounds=[(-.04, .04)]*k + [(0, None)],
                          constraints=dict(type="ineq",
                                           fun=lambda a: constraints(a)[0]+np.r_[np.full(35, a[-1]), 0],
                                           jac=lambda a: constraints(a)[1]),
                          options={"maxiter": 20, "ftol": 1e-11})
        z[:] = best[1]
        run.log("slsqp", sweep=sweep, status=int(result.status), rank=k)
        if e.max()-best[0] < 1e-12:
            return


def trial(run, name, seed, frozen, budget, strength, short=False):
    run.label = name + ("_frozen" if frozen else "_variable")
    z, scale = chart(seed)
    run.log("projection", scale=scale, penalty=strength)
    run.score(decode(z), "projected")
    start = time.monotonic()
    for beta, p, frac in [(12, strength, .21), (65, strength*.12, .4),
                          (400, strength*.008, .56), (3000, 0, .71), (30000, 0, .83)]:
        try:
            descent(run, z, frozen, beta, p, start+frac*budget, 10 if short else 180)
        except Timeout:
            pass
        run.tick(run.end)
        x = decode(z)
        run.log("stage", beta=beta, penalty=p, score=run.score(x),
                second=float(second(x)[0]), diag=diagonal(x))
    try:
        polish(run, z, frozen, start+budget)
        complete = True
    except Timeout:
        complete = False
    x = decode(z)
    score = run.score(x, "endpoint")
    assert diagonal(x) < 2e-10
    run.outcomes.setdefault(run.label, []).append(score)
    run.log("distribution", finished_polish=complete, endpoints=run.outcomes)


def union():
    # Construct fresh H11 states from exact logical generators, not checkpoints.
    sys.path.insert(0, str(next((ROOT/"notes"/"aletheia").glob("36426e0b-*"))))
    from model import encode
    E = np.stack([encode(v) for v in np.eye(8)]).reshape((8,)+P.shape)
    triples = {frozenset(map(int, s)) for s in "057 123 145 367 016 034 247 256".split()}
    group = [p for p in itertools.permutations(range(8))
             if all(frozenset(p[i] for i in t) in triples for t in triples)]
    assert len(group) == 48
    def compose(p, q):
        return tuple(p[i] for i in q)
    sub = {tuple(range(8))}
    for _ in range(8):
        sub |= {compose(p, q) for p in sub for q in
                [(4, 3, 6, 7, 2, 1, 0, 5), (0, 3, 2, 1, 6, 7, 4, 5)]}
    seen, blocks = set(), []
    for p in group:
        if p not in seen:
            seen.update(compose(p, q) for q in sub)
            block = E.transpose((0, *(np.argsort(p)+1))).reshape(8, N)
            blocks.extend([block, block.conj()])
    B = np.vstack(blocks)
    lam, v = np.linalg.eigh(B @ B.conj().T)
    assert len(B) == 96 and lam.min() > 1e-8
    return (v.conj().T @ B)/np.sqrt(lam[:, None])


def synthesize(run, B, rng, until):
    a = rng.standard_normal(192)
    a /= np.linalg.norm(a)
    best = [np.inf, None]
    def fg(a):
        b = a.view(complex)/np.linalg.norm(a)
        x = b @ B
        e, grads = run.cuts(x, until)
        if e.max() < best[0]:
            best[:] = [e.max(), x]
        f, w = smooth(e, beta)
        g = ((w @ grads).conj() @ B.T).conj()
        g -= b*np.vdot(b, g).real
        return f, g.view(float)/np.linalg.norm(a)
    try:
        for beta in (10, 60, 400, 3000, 30000):
            res = minimize(fg, a, jac=True, method="L-BFGS-B",
                           options={"maxiter": 42, "ftol": 1e-12})
            a = res.x/np.linalg.norm(res.x)
    except Timeout:
        pass
    return best[1]


def graph(i):
    # Edge vectors from strategies.r5s1._NEAR_GRAPHS; trace in F4 is the
    # coefficient of u in the basis (1,u), with u^2 = u + 1.
    edges = ("0330330332000022323221032010", "1201233131023112231111030333")[i]
    mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
    digits = np.unravel_index(np.arange(N), P.shape)
    phase = np.zeros(N, int)
    for (a, b), w in zip(itertools.combinations(range(8), 2), edges, strict=True):
        phase ^= mul[int(w), mul[digits[a], digits[b]]]
    return (1.-2*(phase >> 1))/256


def nonflat_triples(x):
    count = 0
    for sites in itertools.combinations(range(8), 3):
        order = sites + tuple(i for i in range(8) if i not in sites)
        m = x.reshape(P.shape).transpose(order).reshape(64, -1)
        count += int(np.linalg.norm(64*(m @ m.conj().T)-np.eye(64)) > 1e-7)
    return count


def rotate(x, rng):
    for _ in range(8):
        q, _ = np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))
        x = (q @ x.reshape(4, -1)).T.copy().ravel()
    return x


def main(run):
    rng = np.random.default_rng(3302)
    psi = np.load(ROOT/"evo"/"best_state.npy", allow_pickle=False).ravel()
    psi /= np.linalg.norm(psi)
    run.score(psi, "incumbent")
    for frozen in (False, True):
        trial(run, "psi", psi, frozen, 110, 20., True)
    B = union()
    run.log("union", rank=len(B))
    shared = HERE.parent/"shared_best.npy"
    seeds = [("psi", psi)]
    if shared.exists():
        seeds.append(("shared", np.load(shared, allow_pickle=False).ravel()))
    for i in range(2):
        x = graph(i)
        # Break exact graph stationarity in phases; keep the graph probabilities.
        seeds.append((f"graph{i}", x*np.exp(.08j*rng.normal(size=N))))
    generated, reserves = [], []
    generation_end = min(run.end-2500, time.monotonic()+1700)
    for i in range(18):
        run.label = f"W{i}"
        x = synthesize(run, B, rng, min(time.monotonic()+280, generation_end))
        if x is None:
            break
        s = run.score(x, "generated")
        count = nonflat_triples(x)
        run.log("fingerprint", nonflat=count, score=s)
        if count == 56:
            dest = generated if .48 <= s <= .50 else reserves
            dest.append((s, run.label, rotate(x, rng)))
        if len(generated) == 5:
            break
    generated.extend(sorted(reserves)[:5-len(generated)])
    seeds = [(label, x) for _, label, x in sorted(generated)] + seeds
    run.log("queue", seeds=[name for name, _ in seeds])
    cycle = 0
    while time.monotonic() < run.end-10:
        budget = min(260, (run.end-time.monotonic()-5)/(2*len(seeds)))
        if budget < 10:
            break
        for name, x in seeds:
            if cycle:
                x = rotate(x, rng)
            for frozen in (False, True):
                run.tick(run.end)
                trial(run, name, x/np.linalg.norm(x), frozen, budget, (80., 800., 8.)[cycle%3])
        cycle += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=5400)
    run = Run(parser.parse_args().seconds)
    try:
        main(run)
    except Timeout:
        run.log("deadline")
    except Exception:
        run.log("failure", trace=traceback.format_exc())
        raise
    finally:
        run.log("end", best=run.best, endpoints=run.outcomes)
