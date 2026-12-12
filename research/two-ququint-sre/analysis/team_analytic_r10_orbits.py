"""Team analytic r10 -- exact orbit machinery for the invariant (n,n) zero sector (n = 4, 5, 6).

Group G (order 2000): (k,x) -> (c k + e, s x + b k + a), c,s in F5^*, e,b,a in F5; acts on the
25 amplitude indices 5k+x simultaneously on psi and phi.  A (n,n) monomial is a pair (A,B) of
size-n multisets (psi part, phi part).  Zero sector: ch(A) = ch(B) (row counts and the three
characters x, x^2, kx mod 5), the only monomials surviving the diagonal-torus projection.

Canonical form of an orbit: transport A to its part-orbit representative a0 by a recorded group
element, then minimise the code of the transported B over Stab(a0).  This is an exact orbit
invariant (no hashing): key = porb(A) * cnt + min_{h in Stab(a0)} rank(h g^{-1} B).
"""
import numpy as np
from itertools import combinations_with_replacement as cwr, product
from collections import defaultdict

GROUP = [(c, e, s, b, a) for c in range(1, 5) for e in range(5) for s in range(1, 5) for b in range(5) for a in range(5)]
GP = np.array([[5 * ((c * k + e) % 5) + (s * x + b * k + a) % 5 for k in range(5) for x in range(5)]
               for (c, e, s, b, a) in GROUP], dtype=np.int64)
GINV = np.argsort(GP, axis=1)
assert len(set(map(tuple, GP.tolist()))) == 2000


def ch_psi(tup):
    row = [0] * 5; a = b = c = 0
    for v in tup:
        k, x = divmod(int(v), 5); row[k] += 1; a += x; b += x * x; c += k * x
    return (tuple(row), a % 5, b % 5, c % 5)


class Parts:
    def __init__(self, n):
        self.n = n
        self.tup = np.array(list(cwr(range(25), n)), dtype=np.int64).reshape(-1, n)
        self.code = self.encode(self.tup)
        assert np.all(np.diff(self.code) > 0)
        self.cnt = len(self.tup)
        # vectorised characters
        k, x = np.divmod(self.tup, 5)
        rows = np.stack([(k == r).sum(1) for r in range(5)], 1)
        chi = np.stack([x.sum(1) % 5, (x * x).sum(1) % 5, (k * x).sum(1) % 5], 1)
        self.chkey = (((rows @ (7 ** np.arange(5))) * 5 + chi[:, 0]) * 5 + chi[:, 1]) * 5 + chi[:, 2]
        self.cls = defaultdict(list)
        for i, c in enumerate(self.chkey.tolist()):
            self.cls[c].append(i)
        self.cls = {c: np.array(v, dtype=np.int64) for c, v in self.cls.items()}
        self._orbits()

    @staticmethod
    def encode(arr):
        arr = np.sort(arr, axis=1); c = np.zeros(len(arr), dtype=np.int64)
        for j in range(arr.shape[1]):
            c = c * 25 + arr[:, j]
        return c

    def rank(self, arr):
        c = self.encode(arr); r = np.searchsorted(self.code, c)
        assert np.all(self.code[r] == c)
        return r

    def _orbits(self):
        n = self.cnt
        self.porb = -np.ones(n, dtype=np.int64)
        self.trans = np.zeros(n, dtype=np.int64)   # GP[trans[A]] maps rep(A) to A
        self.reps, self.stabs = [], []
        for a0 in range(n):
            if self.porb[a0] >= 0:
                continue
            img = self.rank(GP[:, self.tup[a0]])          # 2000 images
            o = len(self.reps)
            u, first = np.unique(img, return_index=True)
            self.porb[u] = o
            self.trans[u] = first
            self.reps.append(a0)
            self.stabs.append(np.flatnonzero(img == a0))
        self.reps = np.array(self.reps)
        self.stabsize = np.array([len(s) for s in self.stabs])

    def canon(self, psi, phi):
        """exact orbit keys of monomials (psi rows, phi rows)."""
        rA = self.rank(psi)
        o = self.porb[rA]; g = self.trans[rA]
        Bp = GINV[g[:, None], phi]
        best = self.rank(Bp)
        ss = self.stabsize[o]
        for size in np.unique(ss):
            if size == 1:
                continue
            idx = np.flatnonzero(ss == size)
            H = np.stack([self.stabs[j] for j in o[idx]])            # len(idx) x size
            for col in range(size):
                cand = self.rank(GP[H[:, col][:, None], Bp[idx]])
                best[idx] = np.minimum(best[idx], cand)
        return o * self.cnt + best

    def zero_sector_orbits(self):
        """sorted array of all orbit keys of zero-sector (n,n) monomials."""
        keys = []
        for o, a0 in enumerate(self.reps.tolist()):
            B = self.cls[int(self.chkey[a0])]
            psi = np.repeat(self.tup[a0][None, :], len(B), axis=0)
            keys.append(self.canon(psi, self.tup[B]))
        return np.unique(np.concatenate(keys))


def zero_sector_size(P):
    return int(sum(len(v) ** 2 for v in P.cls.values()))
