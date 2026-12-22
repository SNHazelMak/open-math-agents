"""Bilinear AME search, numerical only. Run with -B and a mode from main()."""
import os

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import sys
import itertools as it
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix


HERE = Path(__file__).resolve().parent
STAR = HERE.parent / "36426e0b-0034-4477-afa5-8711502fdc9b" / "canonical_state.npy"
PI = (4, 3, 6, 7, 2, 1, 0, 5)
norm = np.linalg.norm


def turn(x):
    a = x.reshape((4,) * 8).transpose(np.argsort(PI)).copy()
    a[2:] *= -1
    a[:, 2:] *= -1
    return a.ravel()


def sector():
    """Isometry U into the literal ket character; bra uses conjugate(U)."""
    ids = np.arange(65536).reshape((4,) * 8)
    pred = ids.transpose(np.argsort(PI)).ravel()
    sign = turn(np.ones(65536))
    x = np.arange(65536)
    phase = np.ones(65536, complex)
    rep = x.copy()
    factor = phase.copy()
    for _ in range(4):
        phase *= 1j * sign[x]
        x = pred[x]
        smaller = x < rep
        rep[smaller] = x[smaller]
        factor[smaller] = phase[smaller]
    ok = (phase == 1) & ((pred != x) | (sign == -1j))
    two = (pred[pred] == x)
    ok &= ~two | (sign * sign[pred] == -1)
    _, col, size = np.unique(rep[ok], return_inverse=True, return_counts=True)
    assert len(size) == 8192 and ok.sum() == 32640
    return csr_matrix((factor[ok] / np.sqrt(size[col]), (np.flatnonzero(ok), col)),
                      shape=(65536, len(size)))


def splits(n, twisted):
    seen = set()
    for c in it.combinations(range(n), n // 2):
        if c in seen:
            continue
        orbit = set()
        a = c
        for _ in range(4 if twisted else 1):
            orbit.add(a)
            if n % 2 == 0:
                orbit.add(tuple(sorted(set(range(n)) - set(a))))
            if twisted:
                a = tuple(sorted(PI[i] for i in a))
        seen.update(orbit)
        yield c, len(orbit) // (1 if n % 2 else 2)


def flatten(x, c, n, d):
    order = c + tuple(i for i in range(n) if i not in c)
    return x.reshape((d,) * n).transpose(order).reshape(d ** len(c), -1)


def tr(a):
    return a.swapaxes(-1, -2)


class Cuts:
    def __init__(self, n, d, twisted):
        self.n, self.d, self.twisted = n, d, twisted
        self.D = d ** (n // 2)
        self.U = sector() if twisted else None
        self.dim = 8192 if twisted else d ** n
        ids = np.arange(d ** n, dtype=np.int32)
        if twisted:
            assert (n, d) == (8, 4)
            self.UH = self.U.conj().T.tocsr()
            parity = np.array([(j & 170).bit_count() % 2 for j in range(256)])
            ix = [np.flatnonzero(parity == p) for p in range(2)]
        matrices, weights = [], []
        for c, count in splits(n, twisted):
            f = flatten(ids, c, n, d)
            if twisted:
                # Odd total high parity vanishes. Keep both square diagonal blocks.
                matrices.extend(f[np.ix_(i, i)] for i in ix)
                weights.extend([count, count])
            else:
                matrices.append(f)
                weights.append(count)
        self.index = np.stack(matrices)
        self.w = np.asarray(weights)[:, None, None] / (self.D * sum(weights) /
                                                       (2 if twisted else 1))
        self.I = np.eye(self.index.shape[1])
        if twisted:
            self.even = np.sort(self.index[0:2].ravel())
            self.back = np.argsort(self.index.reshape(-1, 32768), axis=1)
        else:
            self.back = np.argsort(self.index.reshape(-1, self.dim), axis=1)

    def expand(self, z):
        if not self.twisted:
            return z
        return self.U @ z[0], (self.U @ z[1].conj()).conj()

    def blocks(self, z):
        x, y = self.expand(z)
        return x[self.index], y[self.index]

    def pull(self, g):
        h = g.reshape(self.back.shape)
        if not self.twisted:
            return np.take_along_axis(h, self.back, axis=1).sum(axis=0)
        out = np.zeros(65536, complex)
        out[self.even] = np.take_along_axis(h, self.back, axis=1).sum(axis=0)
        return self.UH @ out

    def linearize(self, z):
        X, Y = self.blocks(z)
        F = self.D * (X @ tr(Y)) - self.I

        def jvp(v):
            A, B = self.blocks(v)
            return self.D * (A @ tr(Y) + X @ tr(B))

        def adj(r):
            a = (self.D * self.w) * r
            return np.stack((self.pull(a @ Y.conj()),
                             self.pull(tr(a).conj() @ X).conj()))

        return F, jvp, adj

    def sq(self, r):
        return np.sum(self.w * np.abs(r) ** 2)

    def score(self, z):
        """Rescore uncompressed arrays over every oriented cut (including complements)."""
        x, y = self.expand(z)
        if self.twisted:
            assert max(norm(turn(x) + 1j * x), norm(turn(y) - 1j * y)) < 1.e-11
        errors, worst = [], 0.
        for c in it.combinations(range(self.n), self.n // 2):
            A, B = [flatten(v, c, self.n, self.d) for v in (x, y)]
            r = self.D * (A @ B.T) - np.eye(self.D)
            errors.append(norm(r) / np.sqrt(self.D))
            worst = max(worst, np.max(abs(r)))
        return abs(x @ y - 1), norm(y - x.conj()), np.mean(np.square(errors))**.5, max(errors), worst


def retract(z):
    x, y = z / np.sqrt(z[0] @ z[1])
    a = np.sqrt(norm(y) / norm(x))
    return np.stack((a * x, y / a))


def solve(cuts, z, steps, cg):
    """Inexact complex LM on X^T Y = 1. Retract and balance each accepted pair."""
    damping = .03
    F, jvp, adj = cuts.linearize(z)
    loss = start = cuts.sq(F)
    accepted = 0
    for _ in range(steps):
        if loss < 1.e-28:
            break
        u = z[::-1].conj() / norm(z)

        def project(v):
            return v - u * np.vdot(u, v)

        g = project(adj(F))
        r = -g
        p = r.copy()
        rr = np.vdot(r, r).real
        if rr < 1.e-28:
            break
        v = np.zeros_like(r)
        for _ in range(cg):
            hp = project(adj(jvp(p))) + damping * p
            alpha = rr / np.vdot(p, hp).real
            v += alpha * p
            r -= alpha * hp
            rr1 = np.vdot(r, r).real
            if rr1 < 1.e-24 * rr:
                break
            p = r + (rr1 / rr) * p
            rr = rr1
        pred = -np.vdot(g, v).real + damping * np.vdot(v, v).real
        proposal = retract(z + v)
        trial = cuts.linearize(proposal)
        new = cuts.sq(trial[0])
        rho = (loss - new) / pred
        if rho > 0:
            z, loss = proposal, new
            F, jvp, adj = trial
            accepted += 1
        if rho < .15:
            damping = min(damping * 4., 1.e5)
        elif rho > .65:
            damping = max(damping * .4, 1.e-10)
    return z, start**.5, loss**.5, accepted


def random_unit(rng, m):
    x = rng.normal(size=m) + 1j * rng.normal(size=m)
    return x / norm(x)


def init(cuts, seed, kind, noise):
    rng = np.random.default_rng(seed)

    def unit():
        return random_unit(rng, cuts.dim)

    if kind == "indep":
        return retract(np.stack((unit(), unit())))
    if kind == "star":
        x = np.load(STAR).ravel()
        if cuts.twisted:
            x = cuts.UH @ x
    elif kind == "mds":
        x = np.zeros((3,) * 4, complex)
        for a, b in it.product(range(3), repeat=2):
            x[a, b, (a+b)%3, (a+2*b)%3] = 1/3
        x = x.ravel()
        # A nonunitary change with the contragredient dual is a genuine off-slice control.
        m = np.array([[1., 1., 0.], [0., 1., 0.], [0., 0., 1.]])
        y = (np.linalg.inv(m).T @ x.reshape(3, -1)).ravel()
        x = (m @ x.reshape(3, -1)).ravel()
        return retract(np.stack((x + noise * unit(), y + noise * unit())))
    else:
        x = unit()
    y = x.conj() + noise * unit()
    if kind == "star":
        x = x + noise * unit()
    return retract(np.stack((x, y)))


def check(cuts):
    z = init(cuts, 9, "random", .8)
    v = init(cuts, 10, "random", .6)
    F, jvp, adj = cuts.linearize(z)
    h = 1.e-4
    fd = (cuts.linearize(z+h*v)[0] - cuts.linearize(z-h*v)[0]) / (2*h)
    a = jvp(v)
    err = norm(fd-a) / norm(a)
    diff = abs(np.vdot(F, cuts.w * a) - np.vdot(adj(F), v))
    print("derivative", err, "adjoint", diff, flush=True)
    assert err < 1.e-9 and diff < 1.e-10
    if cuts.twisted:
        x, y = cuts.expand(z)
        assert norm(turn(x)+1j*x) < 1.e-13 and norm(turn(y)-1j*y) < 1.e-13
        for j, (c, _) in enumerate(splits(8, True)):
            A, B = [flatten(q, c, 8, 4) for q in (x, y)]
            r = 256 * (A @ B.T) - np.eye(256)
            assert abs(norm(r)-norm(F[2*j:2*j+2])) < 1.e-11


def run(cuts, jobs):
    print("n d twist dim blocks:", cuts.n, cuts.d, cuts.twisted, cuts.dim, cuts.index.shape)
    print("seed kind noise steps cg accepted compressed0 compressed1 |b-1| offSlice rms maxCut maxEntry")
    for seed, kind, noise, steps, cg in jobs:
        z = init(cuts, seed, kind, noise)
        z, start, end, accepted = solve(cuts, z, steps, cg)
        stats = cuts.score(z)
        print(seed, kind, noise, steps, cg, accepted,
              *("%.11g" % x for x in (start, end, *stats)), flush=True)
        if cuts.n == 8 and stats[-1] < 1.e-7:
            np.save(HERE / ("candidate%d.npy" % seed), np.stack(cuts.expand(z)))
            break


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "check":
        for setup in [(4, 3, False), (7, 2, False), (8, 4, True)]:
            check(Cuts(*setup))
        run(Cuts(8, 4, True), [(0, "star", 0, 0, 0), (1, "indep", 0, 4, 2)])
    elif mode == "controls":
        run(Cuts(4, 3, False), [(s, "mds", a, 55, 12) for s, a in enumerate([0, .05, .3])]
            + [(s, "indep", 0, 100, 10) for s in range(3, 8)])
        run(Cuts(7, 2, False), [(s, "indep", 0, 100, 6) for s in range(3)])
    elif mode == "twist":
        run(Cuts(8, 4, True), [(s, "indep", 0, 36, 2) for s in range(8)]
            + [(s+8, "random", a, 36, 2) for s, a in enumerate([.01, .1, .5, 1, 3, 10])]
            + [(s+14, "star", a, 52, 3) for s, a in enumerate([.001, .03, .1, .3, .7, 2])])
    elif mode == "free":
        run(Cuts(8, 4, False), [(25, "indep", 0, 22, 1), (26, "random", .25, 20, 1),
                                (27, "star", .1, 20, 1)])
    else:
        raise SystemExit("choose check, controls, twist, or free")
