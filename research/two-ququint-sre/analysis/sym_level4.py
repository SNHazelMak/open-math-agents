"""Level-k symmetric relaxation: P(psi) = <psi^{(x)4}| T |psi^{(x)4}> where T|x1..x4> = |M x>,
M = (1/2)[[1,-1,1,1],[-1,1,1,1],[1,1,1,-1],[1,1,-1,1]] over F_5 (acting on each F_5^2 coordinate), 1/2 = 3 mod 5.
Then for every normalized psi, P(psi) >= lambda_min(Pi_sym T Pi_sym on Sym^4(C^25)).

  py -m analysis.sym_level4
"""
from __future__ import annotations

import itertools
import numpy as np

D, N = 5, 25
H = 3  # inverse of 2 mod 5
M = np.array([[1, -1, 1, 1], [-1, 1, 1, 1], [1, 1, 1, -1], [1, 1, -1, 1]])


def apply_M(t):
    """t: array (..., 4) of indices in 0..24 -> M t."""
    a, b = t // D, t % D
    na = (H * (a @ M.T)) % D
    nb = (H * (b @ M.T)) % D
    return na * D + nb


def check_formula():
    from engine.core import purity, random_state
    rng = np.random.default_rng(0)
    psi = random_state(rng)
    T = np.array(list(itertools.product(range(N), repeat=4)))
    MT = apply_M(T)
    val = (np.prod(np.conj(psi[MT]), axis=1) * np.prod(psi[T], axis=1)).sum()
    print("formula check", purity(psi), val)


def level4():
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import eigsh
    T = np.array(list(itertools.product(range(N), repeat=4)))
    key = lambda arr: np.sort(arr, axis=1) @ np.array([N ** 3, N ** 2, N, 1])
    kT = key(T)
    kM = key(apply_M(T))
    uniq, inv = np.unique(kT, return_inverse=True)
    orbit = np.bincount(inv)
    jM = np.searchsorted(uniq, kM)
    # <m|T|m'> = #{t' in O_m' : M t' in O_m} / sqrt(|O_m||O_m'|)
    data = 1.0 / np.sqrt(orbit[jM] * orbit[inv])
    A = coo_matrix((data, (jM, inv)), shape=(len(uniq), len(uniq))).tocsr()
    print("dim Sym^4 =", len(uniq), "symmetric:", abs(A - A.T).max())
    lo = eigsh(A, k=6, which="SA", return_eigenvectors=False)
    hi = eigsh(A, k=3, which="LA", return_eigenvectors=False)
    print("lowest eigenvalues", np.sort(lo))
    print("highest", np.sort(hi))
    print("trivial 1/13 =", 1 / 13, " target 49/625 =", 49 / 625)


if __name__ == "__main__":
    check_formula()
    level4()
