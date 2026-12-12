"""Team analytic r10 -- the invariant double colon (I_{6,6} : N^2)_{4,4}.

Loads the projected generator columns pi(I_{6,6}) (jobs team_analytic_r10_columns.py 6 j, j=0..8),
adds B = pi(N^2 R_{4,4}^inv) (one column per (4,4) orbit, 67 of them) and computes
  dim pi((I66:N^2)_{44}) = 67 - (rank[A|B] - rank A).
Stage 1 here: ranks modulo two primes (FLINT nmod_mat), as a screen.
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import scipy.sparse as sp
import flint
from team_analytic_r10_orbits import Parts
from team_analytic_r10_repro import ncols

HERE = os.path.dirname(os.path.abspath(__file__))


def load_A(nrows):
    mats = [sp.load_npz(os.path.join(HERE, "r10_cols", f"cols_n6_g{j}.npz")) for j in range(9)]
    A = sp.hstack(mats).tocsc()
    assert A.shape[0] == nrows
    return A


def nmod_rank(dense, p):
    return flint.nmod_mat((dense % p).tolist(), p).rank()


if __name__ == "__main__":
    t0 = time.time()
    P4 = Parts(4); z4 = P4.zero_sector_orbits()
    P6 = Parts(6); z6 = P6.zero_sector_orbits()
    A = load_A(len(z6)).toarray()
    B = ncols(6, P6, z6, P4, z4)
    np.save(os.path.join(HERE, "r10_cols", "B_n6.npy"), B)
    print(f"rows (6,6) orbits = {len(z6)}, A columns = {A.shape[1]}, B columns = {B.shape[1]} ({time.time()-t0:.1f}s)", flush=True)
    keep = np.flatnonzero(np.any(A != 0, axis=1) | np.any(B != 0, axis=1))
    print(f"nonzero rows: {len(keep)}", flush=True)
    A = A[keep]; B = B[keep]
    for p in (2**31 - 1, 1000000007):
        rA = nmod_rank(A, p); rAB = nmod_rank(np.concatenate([A, B], 1), p)
        print(f"p={p}: rank A = {rA}, rank [A|B] = {rAB}, colon dim = {67 - (rAB - rA)} ({time.time()-t0:.1f}s)", flush=True)
