"""Nonabelian order-16 officer squares with transversal Hadamard blocks."""
import argparse
import json
import logging
import os
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "teams" / "71d9b8ae-1d21-4575-bcac-069c9cfc493a" / "polar-seeds"))
from polar import P, orders, polish, sweep, unit
import numpy as np
from scipy.optimize import minimize
from scipy.special import softmax, logsumexp
from threadpoolctl import threadpool_limits

MAPS = np.array([
    [0, 9, 15, 13, 10, 5, 1, 7, 12, 14, 6, 4, 11, 8, 3, 2],
    [0, 3, 5, 10, 1, 15, 13, 9, 2, 7, 8, 4, 14, 12, 11, 6],
    [0, 13, 2, 7, 15, 6, 14, 11, 10, 12, 9, 4, 3, 5, 1, 8],
])
FAMILIES = {
    "mixed": ((4, 4, 2, 2, 2, 2), (4, 2, 2, 2, 2, 2, 1, 1)),
    "wide": ((4, 4, 4, 2, 1, 1), (4, 4, 2, 2, 2, 2)),
}


def mul(a, b):
    return ((a + np.where(a & 8, -b, b)) % 8) + ((a ^ b) & 8)


def pairs(labels):
    order = labels.argsort()
    start = np.r_[0, np.flatnonzero(np.diff(labels[order])) + 1]
    offset = np.arange(len(order)) - np.repeat(start, np.diff(np.r_[start, len(order)]))
    right = np.repeat(np.arange(len(order)), offset)
    left = right - offset[right] + np.arange(len(right)) - np.repeat(offset.cumsum()-offset, offset)
    return order[left], order[right]


def officer(rng, family, trial):
    a, b = np.indices((16, 16)).reshape(2, -1)
    c = mul(a, b)
    d = mul(c, MAPS[trial % len(MAPS), b])
    for i, u in enumerate((a, b, c, d)):
        for v in (a, b, c, d)[:i]:
            assert np.unique(16*u+v).size == 256
    labels = [rng.permutation(16)[a], rng.permutation(16)[b]]
    cell = np.arange(256)
    amp = np.full(256, 1/16.)
    # Tie four random officer phases at a time, then add independent
    # deformation angles for every order-four block and split output phases.
    features = [rng.permutation(256)//4]
    n = 64
    for source, sizes in zip((c, d), FAMILIES[family]):
        u, v = rng.permutation(4), rng.permutation(4)
        grid = np.concatenate([rng.permutation(4*u+np.roll(v, j)) for j in range(4)])
        ends = np.cumsum(sizes)
        pos = rng.permutation(16)[source[cell]]
        block = np.searchsorted(ends, pos, side="right")
        width = np.array(sizes)[block]
        base = ends[block]-width
        rep = np.repeat(np.arange(len(cell)), width)
        r = np.arange(len(rep)) - (width.cumsum()-width)[rep]
        col = (pos-base)[rep]
        # Deform the odd rows on columns 2 and 3, a cancelling column pair.
        signs = ((r & col & 1) ^ ((r & col) >> 1))
        amp = amp[rep]*(1-2*signs)/np.sqrt(width[rep])
        cell = cell[rep]
        out = grid[base[rep]+r]
        labels = [x[rep] for x in labels]+[out]
        features = [x[rep] for x in features]
        features.append(np.where((width[rep] == 4) & (r % 2 == 1) & (col >= 2), n+block[rep], -1))
        n += sizes.count(4)
        features.append(n+out)
        n += 16
    words = np.column_stack([y for x in labels for y in (x//4, x%4)])
    assert len(words) & (len(words)-1)  # no subgroup coset in a 2-group
    high = words >> 1
    for cut in P.cuts:
        for side in cut:
            if np.unique(high[:, side] @ [8, 4, 2, 1]).size < 16:
                return None
    return words, amp, np.array(features).T, n


class Model:
    def __init__(self, data):
        self.words, self.amp, self.features, self.n = data
        self.offset = []
        rects = []
        mass = self.amp**2
        for k, cut in enumerate(P.cuts):
            row, col = (self.words[:, side] @ [64, 16, 4, 1] for side in cut)
            # Repeated rows/columns contribute constant terms. Every
            # remaining term occurs four times up to conjugation.
            self.offset.append(256*(sum(np.sum(np.bincount(x, mass)**2)
                                       for x in (row, col)) - mass @ mass)-1)
            i, j = pairs(col)
            i, j = np.where(row[i] < row[j], [i, j], [j, i])
            s, t = pairs(256*row[i]+row[j])
            rects.append(np.column_stack((np.full(len(s), k), i[s], j[t], i[t], j[s])))
        k, a, b, c, d = np.vstack(rects).T
        self.k = k
        self.w = 1024*self.amp[a]*self.amp[b]*self.amp[c]*self.amp[d]
        self.idx = np.column_stack((a, b, c, d))
        self.cache = None

    def state(self, x):
        y = np.zeros(P.shape, complex)
        y[tuple(self.words.T)] = self.amp*np.exp(1j*np.r_[x, 0][self.features].sum(axis=1))
        return unit(y)

    def fg(self, x):
        if self.cache is not None and np.array_equal(x, self.cache[0]):
            return self.cache[1:]
        phase = np.r_[x, 0][self.features].sum(axis=1)
        a, b, c, d = phase[self.idx].T
        angle = a+b-c-d
        f = self.offset + np.bincount(self.k, self.w*np.cos(angle), minlength=35)
        g = -self.w*np.sin(angle)
        length = len(phase)
        jac = sum(sign*np.bincount(self.k*length+idx, g, minlength=35*length)
                  for idx, sign in zip(self.idx.T, (1, 1, -1, -1))).reshape(35, length)
        grad = sum(np.bincount(((self.n+1)*np.arange(35)[:, None]+(idx+1)).ravel(),
                               jac.ravel(), minlength=35*(self.n+1)).reshape(35, -1)[:, 1:]
                   for idx in self.features.T)
        self.cache = x.copy(), f, grad
        return f, grad

    def fit(self, rng, evaluate):
        x = rng.uniform(-np.pi, np.pi, self.n)
        initial = evaluate(self.state(x))
        assert abs(initial**2-self.fg(x)[0].max()) < 1e-10
        assert np.max(np.abs(self.fg(x)[0][[0, 9, 14]])) < 1e-10
        # Local rotations alone leave some split cuts phase-blind. Release
        # the block constraints with a random partition of the support.
        self.features = np.c_[self.features, self.n+rng.integers(0, 96, len(self.amp))]
        self.n += 96
        x = np.r_[x, rng.normal(scale=.08, size=96)]
        self.cache = None
        direction = rng.normal(size=self.n)
        delta = direction*1e-5
        diff = (self.fg(x+delta)[0]-self.fg(x-delta)[0])/2e-5
        assert np.max(np.abs(diff-self.fg(x)[1] @ direction)) < 1e-6
        for beta in (10, 100):
            def objective(z):
                f, g = self.fg(z)
                return logsumexp(beta*f)/beta, softmax(beta*f) @ g
            x = minimize(objective, x, jac=True, method="L-BFGS-B",
                         options={"maxiter": 32}).x
        smooth = evaluate(self.state(x))
        result = minimize(lambda z: z[-1], np.r_[x, self.fg(x)[0].max()],
                          jac=lambda z: np.r_[np.zeros(self.n), 1.], method="SLSQP",
                          constraints={"type": "ineq", "fun": lambda z: z[-1]-self.fg(z[:-1])[0],
                                       "jac": lambda z: np.c_[-self.fg(z[:-1])[1], np.ones(35)]},
                          options={"maxiter": 70, "ftol": 1e-10})
        y = self.state(result.x[:-1])
        sqp = evaluate(y)
        assert abs(sqp**2-self.fg(result.x[:-1])[0].max()) < 1e-10
        logging.info("phase status %s support %d scores %s", result.status, len(self.amp),
                     [initial, smooth, sqp])
        return (y if sqp <= smooth else self.state(x)), [initial, smooth, sqp]


def main(seconds):
    deadline = time.monotonic()+seconds
    logging.basicConfig(filename=HERE/"progress.log", level=logging.INFO,
                        format="%(asctime)s %(message)s")
    rng = np.random.default_rng(840317)
    incumbent = unit(np.load(ROOT/"evo"/"best_state.npy"))
    baseline = P.metrics(incumbent)["max_err"]
    best = np.inf

    def evaluate(x):
        nonlocal best
        err = P.metrics(x)["max_err"]
        if abs(err-baseline) < 1e-10:
            logging.info("tie %.17g overlap %.16g", err, abs(np.vdot(incumbent, x)))
        if err < best:
            with (HERE/"candidate.npy").open("wb") as handle:
                np.save(handle, x)
            os.replace(HERE/"candidate.npy", HERE/"best_state.npy")
            best = err
            logging.info("saved %.17g", best)
        return err

    logging.info("start %s", seconds)
    evaluate(incumbent)
    shared = HERE.parent/"shared_best.npy"
    if shared.exists():
        evaluate(unit(np.load(shared)))
    rows = {k: [] for k in FAMILIES}
    k = 0
    while time.monotonic() < deadline:
        trial, j = divmod(k, len(FAMILIES))
        family = list(FAMILIES)[j]
        data = officer(rng, family, trial)
        if data is None:
            continue
        logging.info("trial %d %s", k, family)
        seed, scores = Model(data).fit(rng, evaluate)
        order = orders(rng)
        x = seed
        low = np.inf
        for i in range(5):
            if time.monotonic() >= deadline:
                return
            prev = x
            x = sweep(P, x, order, (.15, .035, .5, 1.)[trial % 4])
            e = evaluate(x)
            logging.info("sweep %d %.16g", i, e)
            if e < low:
                low, before, endpoint = e, prev, x
        y = polish(endpoint, [before, seed, x], low)
        post = evaluate(y)
        rows[family].append(scores+[low, post])
        summary = {name: {"n": len(vals), "min": np.min(vals, axis=0).tolist(),
                          "median": np.median(vals, axis=0).tolist()} for name, vals in rows.items() if vals}
        logging.info("summary %s", summary)
        (HERE/"summary.new").write_text(json.dumps(dict(columns=["initial", "smooth", "epigraph",
            "best_sweep", "polish"], families=summary, samples=rows, best=best, baseline=baseline), indent=2))
        os.replace(HERE/"summary.new", HERE/"summary.json")
        k += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=7190)
    with threadpool_limits(limits=1):
        main(parser.parse_args().seconds)
