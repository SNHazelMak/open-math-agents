import argparse
import itertools
import json
import logging
import os
from pathlib import Path
import sys
import time

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "4"

import numpy as np
from scipy.linalg import svd
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)


def unit(x):
    return np.ascontiguousarray(x / np.linalg.norm(x))


def sweep(p, x, order, t):
    for i in order:
        cut = p.cuts[i]
        try:
            y = p.project_cut(x, cut)
        except np.linalg.LinAlgError:
            u, _, v = svd(p.flatten(x, cut), lapack_driver="gesvd")
            y = p.unflatten(u @ v / np.sqrt(p.D), cut)
        x = unit(y if t == 1 else (1-t)*x + t*y)
    return x


def perturb(x, rng, eps):
    d = int(np.sqrt(x.size))
    h = rng.normal(size=(d, d))
    w, u = np.linalg.eigh((h+h.T)/2)
    return unit((x.reshape(d, d) @ ((u*np.exp(1j*eps*w)) @ u.T)).reshape(x.shape))


def calibrate():
    p = Problem(4, 6)
    # Rather et al., supplementary Fig. S4: one nonzero per 6-by-6 block.
    pairs = ("11 22 33 44 55 66 23 14 45 36 61 52 32 41 64 53 16 25 "
             "46 35 51 62 24 13 64 56 26 15 43 31 55 63 12 21 42 34")
    x = np.zeros(p.shape, complex)
    for k, (a, b) in enumerate(pairs.split()):
        x[k//6, int(a)-1, k%6, int(b)-1] = 1/6
    x = perturb(x, np.random.default_rng(99), .001)
    check(p, x, [2, 1, 0], 650)
    p = Problem(6, 4)
    a, b, c = np.indices((4,)*3).reshape(3, -1)
    w = np.array([0, 2, 3, 1])
    v = w[w]
    x = np.zeros(p.shape, complex)
    x[a, b, c, a^b^c, a^w[b]^v[c], a^v[b]^w[c]] = 1/8
    # Amplitude errors on an OA retain monomial flattenings. Also test
    # coherent off-support errors, which can stall even near this solution.
    check(p, unit(x*np.random.default_rng(12).uniform(.7, 1.3, p.shape)), range(10), 10)
    check(p, perturb(x, np.random.default_rng(13), .0001), range(10), 250)


def check(p, x, order, limit):
    start = p.metrics(x)["max_err"]
    for i in range(limit):
        x = sweep(p, x, order, 1)
        if i % 10 == 9 and p.metrics(x)["max_err"] < 1e-10:
            break
    logging.info("control %s initial %.12g sweeps %d final %.12g",
                 p.shape, start, i+1, p.metrics(x)["max_err"])


def mk():
    lines = {frozenset(map(int, s)) for s in "123 034 145 016 256 247 057 367".split()}
    group = [a for a in itertools.permutations(range(8))
             if all(frozenset(a[i] for i in line) in lines for line in lines)]
    assert len(group) == 48
    return group


def codes():
    m = np.indices((4,)*4).reshape(4, -1).T
    a = np.array([[2, 1, 1, 1], [-1, 2, 1, -1], [-1, -1, 2, 1], [-1, 1, -1, 2]])
    z = np.column_stack((m, m @ a % 4))
    f = np.column_stack((m, m ^ np.bitwise_xor.reduce(m, axis=1)[:, None]))
    for name, words in (("z4", z), ("f4", f)):
        assert np.min(np.count_nonzero(words[1:], axis=1)) == 4
        full = sum(len(np.unique(words[:, s], axis=0)) == 256 for s, _ in P.cuts)
        logging.info("code %s distance 4 bijective half projections %d/35", name, full)
    return {"z4": z, "f4": f}


def oa(words, rng, trial):
    x = np.zeros(P.shape, complex)
    x[tuple(words.T)] = (1 if trial % 3 == 0 else 1j**rng.integers(4, size=256))/16
    if trial % 3 == 2:
        # Nearby permutations: exchange outputs on a few inputs, preserving cut 0123.
        a = x.reshape(256, 256)
        idx = rng.choice(256, 2*(1+trial % 7), replace=False)
        a[idx] = a[idx[::-1]]
    return x


def orders(rng):
    # Bundle pairs of sites into four superparties A,B,C,D. PT and R
    # give AD|BC and AC|BD. Skip repeats until all cuts have been used.
    lookup = {tuple(s): i for i, (s, _) in enumerate(P.cuts)}
    out = []
    while len(out) < 35:
        a, b, c, d = np.split(np.r_[0, rng.permutation(np.arange(1, 8))], 4)
        for pair in (d, c, b):
            i = lookup[tuple(sorted(np.r_[a, pair]))]
            if i not in out:
                out.append(i)
    return out


def polish(x, directions, score):
    # Restricted epigraph SQP. For real coefficients q, every normalized
    # squared constraint is quartic(q) / ||q||^4; cache the tiny quartics.
    basis = [x]
    for y in directions:
        for b in basis:
            y = y - np.vdot(b, y).real*b
        if np.linalg.norm(y) > 1e-9:
            basis.append(unit(y))
    n = len(basis)
    if n == 1:
        return x
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    grams = []
    for cut in P.cuts:
        m = [P.flatten(b, cut) for b in basis]
        blocks = []
        for i, j in pairs:
            h = m[i] @ m[j].conj().T
            blocks.append((h if i == j else h+h.conj().T).ravel())
        mat = np.stack(blocks)
        grams.append(256*(mat @ mat.conj().T).real)
    grams = np.asarray(grams)
    ii, jj = np.array(pairs).T
    eye = np.eye(n)

    def cons(z, jac=False):
        q = np.r_[1., z[1:]]
        norm = q @ q
        v = q[ii]*q[jj]/norm
        h = grams @ v
        if not jac:
            return z[0]+1-h @ v
        dv = (eye[ii]*q[jj, None]+eye[jj]*q[ii, None]-2*v[:, None]*q)/norm
        return np.column_stack((np.ones(35), -2*h @ dv[:, 1:]))

    res = minimize(lambda z: z[0], np.r_[score**2, np.zeros(n-1)], method="SLSQP",
                   jac=lambda z: eye[0], constraints={"type": "ineq", "fun": cons,
                   "jac": lambda z: cons(z, True)}, bounds=[(0, None)]+[(-1., 1.)]*(n-1),
                   options={"maxiter": 90, "ftol": 1e-13})
    logging.info("sqp status %d iterations %d", res.status, res.nit)
    return unit(x+sum(t*b for t, b in zip(res.x[1:], basis[1:])))


def main(seconds):
    start = time.monotonic()
    logging.basicConfig(filename=HERE/"progress.log", level=logging.INFO,
                        format="%(asctime)s %(message)s")
    logging.info("start seconds %d", seconds)
    best = np.inf

    def evaluate(x):
        nonlocal best
        e = P.metrics(x)["max_err"]
        if e < best:
            with (HERE/"candidate.npy").open("wb") as f:
                np.save(f, x)
            os.replace(HERE/"candidate.npy", HERE/"best_state.npy")
            best = e
            logging.info("saved %.17g", best)
        return e

    roots = [unit(np.load(ROOT/"evo"/"best_state.npy"))]
    if (HERE.parent/"shared_best.npy").exists():
        roots.append(unit(np.load(HERE.parent/"shared_best.npy")))
    for x in roots:
        evaluate(x)
    calibrate()
    group, supports = mk(), codes()
    rng = np.random.default_rng(410812)
    classes = ["mk", "z4", "f4", "mixture", "conjugate"]
    if len(roots) > 1:
        classes.append("shared")
    results = {name: [] for name in classes}
    for k in itertools.count():
        if time.monotonic()-start >= seconds:
            break
        trial, j = divmod(k, len(classes))
        name = classes[j]
        x = roots[0].transpose(group[trial % 48])
        if name == "shared":
            x = roots[1].transpose(group[trial % 48])
        elif name == "conjugate":
            x = x.conj()
        elif name in supports:
            x = oa(supports[name], rng, trial)
        elif name == "mixture":
            y = oa(supports[("z4", "f4")[trial % 2]], rng, trial)
            if trial % 3 == 1:
                y = roots[0].conj().transpose(group[rng.integers(48)])
            x = unit(x+rng.uniform(.15, 1.6)*np.exp(2j*np.pi*rng.random())*y)
        if name == "mixture" or (name in supports and trial % 4) or trial >= 48:
            x = perturb(x, rng, 10**rng.uniform(-5, -2))
        seed = x = unit(x)
        t = (1., .15, .035, .5)[(trial+j) % 4]
        order = orders(rng) if trial % 2 == 0 else list(range(35))
        initial = evaluate(seed)
        low, endpoint = np.inf, None
        logging.info("trial %d %s t %g initial %.16g", k, name, t, initial)
        for i in range(6 if trial < 48 else 24):
            if time.monotonic()-start >= seconds:
                return
            prev = x
            x = sweep(P, x, order, t)
            e = evaluate(x)
            logging.info("trial %d sweep %d max %.16g", k, i+1, e)
            if e < low:
                low, endpoint, before = e, x, prev
            if np.linalg.norm(prev-x) < 1e-9:
                break
        polished = polish(endpoint, [before, seed, x], low)
        post = evaluate(polished)
        results[name].append([e, low, post])
        summary = {c: {"count": len(rows), "min_median_max_by_column":
                   np.percentile(rows, [0, 50, 100], axis=0).tolist()}
                   for c, rows in results.items() if rows}
        logging.info("trial %d %s last/best_sweep/sqp %s", k, name, results[name][-1])
        (HERE/"summary.new").write_text(json.dumps({"columns": ["last", "best_sweep", "sqp"],
            "classes": summary, "samples": results}, indent=2))
        os.replace(HERE/"summary.new", HERE/"summary.json")
    logging.info("done %.17g", best)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=7190)
    with threadpool_limits(limits=1):
        main(parser.parse_args().seconds)
