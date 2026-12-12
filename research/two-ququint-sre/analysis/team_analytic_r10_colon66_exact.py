"""Team analytic r10 -- EXACT (over Q) certificate for the invariant double colon (I66 : N^2)_{44}.

Inputs: A = pi(I66) columns (r10_cols/cols_n6_g*.npz), B = pi(N^2 R44^inv) (r10_cols/B_n6.npy).
Certificate logic:
 (1) lower bounds: rank_Q M >= rank_p M for any integer matrix M (a nonzero p-minor is a nonzero
     integer minor).  We use rank_p A = 1912 and rank_p [A|B] = 1964 (p = 2^31-1).
 (2) upper bound rank_Q A <= 1912: for each of the 2290-1912 = 378 non-pivot columns c we exhibit
     integers den_c != 0 and num_c (supported on the 1912 pivot columns) with
         den_c * A[:,c] = A[:,pivots] @ num_c      checked EXACTLY in Python integers on all rows.
     These are 378 kernel vectors with distinct unit coordinates at non-pivot columns, hence
     independent, so rank_Q A <= 2290 - 378 = 1912.
 Hence rank_Q A = 1912, rank_Q [A|B] >= 1964, so dim pi(colon) = 67 - (rank[A|B]-rank A) <= 15.
 Since pi(I44) (exact rank 15, team_analytic_r10_repro.out) is contained in the colon, equality.
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from math import gcd
import numpy as np
import scipy.sparse as sp
import flint
from team_analytic_r10_colon66_modp import load_A

HERE = os.path.dirname(os.path.abspath(__file__))
P1, P2 = 2**31 - 1, 2**31 - 19


def ratrec(a, m):
    """rational reconstruction of a mod m with |num|,den <= sqrt(m/2)."""
    a %= m
    bound = int((m // 2) ** 0.5)
    r0, r1, s0, s1 = m, a, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        raise ValueError("ratrec failed")
    return Fraction(r1, s1)


def rref_coeffs(Ad, rows, p):
    M = flint.nmod_mat((Ad[rows] % p).tolist(), p)
    R, r = M.rref()
    return R, r


if __name__ == "__main__":
    t0 = time.time()
    A = load_A(10265)
    Ad = A.toarray()
    B = np.load(os.path.join(HERE, "r10_cols", "B_n6.npy"))
    keep = np.flatnonzero(np.any(Ad != 0, axis=1) | np.any(B != 0, axis=1))
    Ad = Ad[keep]; B = B[keep]
    nr, nc = Ad.shape
    # independent rows mod P1 via rref of A^T
    T, rT = flint.nmod_mat((Ad.T % P1).tolist(), P1).rref()
    prow = []
    i = 0
    for j in range(nr):
        if i < rT and int(T[i, j]) == 1:
            # first nonzero entry of row i of an RREF is the pivot (=1)
            if all(int(T[i, jj]) == 0 for jj in prow[-1:] if False):
                pass
            prow.append(j); i += 1
    # robust pivot detection
    prow = []
    for i in range(rT):
        for j in range(nr):
            if int(T[i, j]) != 0:
                prow.append(j); break
    print(f"rank_p A = {rT}; selected {len(prow)} independent rows ({time.time()-t0:.1f}s)", flush=True)
    res = {}
    for p in (P1, P2):
        R, r = rref_coeffs(Ad, prow, p)
        assert r == rT
        piv = []
        for i in range(r):
            for j in range(nc):
                if int(R[i, j]) != 0:
                    piv.append(j); break
        nonpiv = [j for j in range(nc) if j not in set(piv)]
        res[p] = (piv, {c: [int(R[i, c]) for i in range(r)] for c in nonpiv})
        print(f"p={p}: rref done, {len(piv)} pivots ({time.time()-t0:.1f}s)", flush=True)
    piv, c1 = res[P1]; piv2, c2 = res[P2]
    assert piv == piv2
    m = P1 * P2
    Apiv = [[int(v) for v in Ad[:, j]] for j in piv]
    Apiv_sp = sp.csc_matrix(Ad[:, piv])
    ok = 0; maxh = 0
    for c in c1:
        coeffs = []
        for a1, a2 in zip(c1[c], c2[c]):
            x = (a1 + P1 * ((a2 - a1) * pow(P1, -1, P2) % P2)) % m
            coeffs.append(ratrec(x, m))
        den = 1
        for q in coeffs:
            den = den * q.denominator // gcd(den, q.denominator)
        num = [int(q * den) for q in coeffs]
        maxh = max(maxh, den, max(abs(v) for v in num))
        # exact check den*A_c == A_piv @ num  in Python integers
        lhs = [den * int(v) for v in Ad[:, c]]
        rhs = [0] * nr
        for k, w in enumerate(num):
            if w:
                col = Apiv_sp.getcol(k)
                for rr, vv in zip(col.indices.tolist(), col.data.tolist()):
                    rhs[rr] += w * int(vv)
        assert lhs == rhs, f"column {c} failed exact check"
        ok += 1
    print(f"exact kernel relations verified: {ok} (max height {maxh}) ({time.time()-t0:.1f}s)", flush=True)
    rQ_A = nc - ok
    rAB = flint.nmod_mat((np.concatenate([Ad, B], 1) % P1).tolist(), P1).rank()
    print(f"rank_Q A = {rQ_A} (lower bound rank_p = {rT}, upper bound from {ok} exact relations)")
    print(f"rank_Q [A|B] >= rank_p [A|B] = {rAB}")
    colon = 67 - (rAB - rQ_A)
    print(f"dim pi((I66:N^2)_44) <= {colon}; contains pi(I44) of exact dim 15")
    assert rQ_A == rT and colon == 15
    print(f"RESULT (exact over Q): pi((I66:N^2)_44) = pi(I44), excess 0 ({time.time()-t0:.1f}s)")

