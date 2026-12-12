"""Team analytic r10 -- N^{n-4} * (4,4)-orbit columns and a reproduction check at n = 4, 5.

B column for a (4,4) orbit O with representative mu0: pi(N^{n-4} mu0) in orbit coordinates.
(For an invariant L4 the value on mu0 is the value on every element of O, so one representative per
orbit is the correct invariant coordinate; same convention as conference r9.)
Reproduction (exact over Q via FLINT fmpz_mat.rank): rank pi(I44)=15, pi(I55)=115, [pi(I55)|N R44]=167.
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
import numpy as np
import scipy.sparse as sp
import flint
from team_analytic_r10_orbits import Parts
from team_analytic_r10_columns import build, generator_representatives, to_csc


def reps44(P4, z4):
    """one representative (psi,phi) per (4,4) zero-sector orbit, in the order of z4."""
    o, b = np.divmod(z4, P4.cnt)
    return P4.tup[P4.reps[o]], P4.tup[b]


def ncols(n, P, z, P4, z4):
    psi4, phi4 = reps44(P4, z4)
    k = n - 4
    B = np.zeros((len(z), len(z4)), dtype=np.int64)
    for cs in product(range(25), repeat=k):
        add = np.repeat(np.array(cs, dtype=np.int64)[None, :], len(z4), axis=0)
        keys = P.canon(np.concatenate([psi4, add], 1), np.concatenate([phi4, add], 1))
        r = np.searchsorted(z, keys); assert np.all(z[r] == keys)
        np.add.at(B, (r, np.arange(len(z4))), 1)
    return B


def fmpz_rank(dense):
    return flint.fmpz_mat(dense.tolist()).rank()


if __name__ == "__main__":
    t0 = time.time()
    P4 = Parts(4); z4 = P4.zero_sector_orbits()
    res = {}
    for n in (4, 5):
        P = P4 if n == 4 else Parts(n); z = z4 if n == 4 else P.zero_sector_orbits()
        Pm = Parts(n - 2)
        allc = []
        for j in range(len(generator_representatives())):
            allc += build(n, j, P=P, Pm=Pm, zkeys=z)[2]
        A = to_csc(allc, len(z)).toarray()
        rA = fmpz_rank(A)
        res[n] = rA
        print(f"n={n}: {len(z)} orbits, {A.shape[1]} columns, exact rank pi(I_{n}{n}) = {rA}", flush=True)
        if n == 5:
            B = ncols(5, P, z, P4, z4)
            rAB = fmpz_rank(np.concatenate([A, B], 1))
            print(f"n=5: rank [pi(I55) | N R44] = {rAB}; colon dim = {len(z4) - (rAB - rA)}", flush=True)
            assert (res[4], rA, rAB) == (15, 115, 167)
    print(f"reproduction OK ({time.time() - t0:.1f}s)")
