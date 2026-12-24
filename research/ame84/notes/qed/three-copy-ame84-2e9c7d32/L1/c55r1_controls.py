"""L1 negative controls for the three-copy method of Pandya arXiv:2612.37243v1.

Part 1 (exact): the explicit AME(4,3), AME(6,4) and AME(8,5) states are AME.
  * AME(4,3), AME(6,4): uniform superposition of the linear code with generator [I|B];
    checked MDS (minimum distance n/2+1) by enumerating all codewords.
  * AME(8,5): qudit graph state psi(x)=5^{-4} w^{sum_{i<j} A_ij x_i x_j}; for every balanced
    cut S|S^c the 4x4 block A[S,S^c] is checked invertible over F_5 by a Leibniz determinant.
    (A NUMERICAL replay of all 35 reduced states is also printed as a sanity check.)
Part 2 (exact): for the two code states, EVERY three-copy permutation moment E(W_g)
  (all 6^n party assignments) is computed exactly as q^{-rank} of a linear system; the orbit
  averages are checked (i) to be invariant under the order-72 relabelling group, (ii) to equal
  Lemma 1 on fixed orbits; and (iii) every ordinary and every transposed test matrix of
  Eq. (5), taken on the FULL real auxiliary space R^{2^m} (which contains the Appendix A
  spaces), is checked positive semidefinite in exact rational arithmetic.
"""

import itertools
from fractions import Fraction
from collections import defaultdict
from math import comb

import numpy as np

from c55r1_operators import LETTERS, PERM
from c55r1_certificate15 import (GROUP, IDX, images, canonical, lemma1_exponent, ordinary_forms,
                                  primed_forms, abcd_mul, abcd_add, A_, B_, C_, D_, apow, pmul, padd,
                                  pscale, ppow, ONE6)


# ---------------------------------------------------------------- finite fields
class GF:
    def __init__(self, q):
        self.q = q
        if q == 4:  # F_4 = F_2[x]/(x^2+x+1), element b1*x+b0 encoded as 2*b1+b0
            def mul(a, b):
                r = 0
                for i in range(2):
                    if (b >> i) & 1:
                        r ^= a << i
                return r ^ 0b111 if r & 4 else r
            self.add = lambda a, b: a ^ b
            self.mul = mul
            self.neg = lambda a: a
        else:
            self.add = lambda a, b: (a + b) % q
            self.mul = lambda a, b: (a * b) % q
            self.neg = lambda a: (-a) % q
        self.inv = {a: next(b for b in range(1, q) if self.mul(a, b) == 1) for a in range(1, q)}

    def rank(self, rows):
        a = [list(r) for r in rows]
        rk = 0
        ncol = len(a[0]) if a else 0
        for j in range(ncol):
            p = next((i for i in range(rk, len(a)) if a[i][j]), None)
            if p is None:
                continue
            a[rk], a[p] = a[p], a[rk]
            iv = self.inv[a[rk][j]]
            for i in range(len(a)):
                if i != rk and a[i][j]:
                    f = self.neg(self.mul(a[i][j], iv))
                    a[i] = [self.add(x, self.mul(f, y)) for x, y in zip(a[i], a[rk])]
            rk += 1
        return rk


def code_control(q, B):
    F = GF(q)
    k = len(B)
    n = 2 * k
    G = [[int(i == j) for j in range(k)] + list(B[i]) for i in range(k)]
    # parity check H = [-B^T | I]
    H = [[F.neg(B[t][r]) for t in range(k)] + [int(r == j) for j in range(k)] for r in range(k)]
    for row in G:
        for h in H:
            s = 0
            for x, y in zip(row, h):
                s = F.add(s, F.mul(x, y))
            assert s == 0
    words = []
    for msg in itertools.product(range(q), repeat=k):
        w = [0] * n
        for t in range(k):
            for i in range(n):
                w[i] = F.add(w[i], F.mul(msg[t], G[t][i]))
        words.append(tuple(w))
    assert len(set(words)) == q ** k
    dmin = min(sum(x != 0 for x in w) for w in words if any(w))
    assert dmin == k + 1
    print(f"AME({n},{q}) code [I|B], B={B}: {len(words)} codewords, minimum distance {dmin} = n/2+1 (MDS) -> AME")
    return F, G, H, n, k


def code_moments(F, G, H, n, k):
    """E(W_g) for every assignment g in S_3^n, exactly, as Fraction."""
    q = F.q
    perms = [PERM[L] for L in LETTERS]
    inv = []
    for g in perms:
        t = [0, 0, 0]
        for a in range(3):
            t[g[a]] = a
        inv.append(tuple(t))
    # coefficient of variable (a, t) in equation (b, rho): sum_{i: g_i^{-1}(b)=a} H[rho][i] G[t][i]
    HG = [[[F.mul(H[rho][i], G[t][i]) for t in range(k)] for i in range(n)] for rho in range(n - k)]
    Lsum = defaultdict(Fraction)
    Lcnt = defaultdict(int)
    for assign in itertools.product(range(6), repeat=n):
        rows = []
        for b in range(3):
            for rho in range(n - k):
                row = [0] * (3 * k)
                for i in range(n):
                    a = inv[assign[i]][b]
                    for t in range(k):
                        row[a * k + t] = F.add(row[a * k + t], HG[rho][i][t])
                rows.append(row)
        val = Fraction(1, q ** F.rank(rows))
        mult = [0] * 6
        for x in assign:
            mult[x] += 1
        Lsum[tuple(mult)] += val
        Lcnt[tuple(mult)] += 1
    return {t: Lsum[t] / Lcnt[t] for t in Lsum}


def psd_exact(mat):
    a = [[Fraction(x) for x in row] for row in mat]
    N = len(a)
    rank = 0
    for i in range(N):
        p = a[i][i]
        if p < 0:
            return False, rank
        if p == 0:
            if any(a[i][j] != 0 for j in range(i + 1, N)):
                return False, rank
            continue
        rank += 1
        for j in range(i + 1, N):
            if a[i][j]:
                f = a[i][j] / p
                for l in range(j, N):
                    a[j][l] -= f * a[i][l]
                for l in range(j + 1, N):
                    a[l][j] = a[j][l]
    return True, rank


def form_value(L, n, a, b, c, counts, forms):
    """Re-part functional of X^a Y^b Delta^c A^n00 B^n01 C^n10 D^n11 (commutative)."""
    X, Y, ent = forms
    U = {tuple(counts): Fraction(1)}
    full = abcd_mul(apow(abcd_add((1, abcd_mul(A_, D_)), (-1, abcd_mul(B_, C_))), c), U)
    cache = {}
    keys = [(0, 0), (0, 1), (1, 0), (1, 1)]
    poly = {}
    for e, coef in full.items():
        mono = ONE6
        for key, kk in zip(keys, e):
            mono = pmul(mono, ppow(ent[key], kk, cache))
        poly = padd(poly, pscale(mono, int(coef)))
    for _ in range(a):
        poly = pmul(poly, X)
    for _ in range(b):
        poly = pmul(poly, Y)
    tot = Fraction(0)
    for t, (x, y) in poly.items():
        tot += (Fraction(x) - Fraction(y, 2)) * L[t]
    return tot


def matrix_tests(L, n, q):
    summary = {}
    for label, forms in [("ordinary", ordinary_forms()), ("transposed", primed_forms(q))]:
        nmat = dims = 0
        rank_tot = 0
        for m in range(n + 1):
            for c in range((n - m) // 2 + 1):
                for b in range(n - m - 2 * c + 1):
                    a = n - m - 2 * c - b
                    cache = {}
                    strings = list(itertools.product((0, 1), repeat=m))
                    mat = []
                    for j in strings:
                        row = []
                        for kk in strings:
                            cnt = [0, 0, 0, 0]
                            for x, y in zip(j, kk):
                                cnt[2 * x + y] += 1
                            cnt = tuple(cnt)
                            if cnt not in cache:
                                cache[cnt] = form_value(L, n, a, b, c, cnt, forms)
                            row.append(cache[cnt])
                        mat.append(row)
                    assert all(mat[i][j] == mat[j][i] for i in range(len(mat)) for j in range(i))
                    ok, rk = psd_exact(mat)
                    assert ok, (label, a, b, c, m)
                    nmat += 1
                    dims += len(mat)
                    rank_tot += rk
        summary[label] = (nmat, dims, rank_tot)
        print(f"  {label}: all {nmat} matrices (a,b,c,m), full real auxiliary space, total dim {dims},"
              f" total rank {rank_tot}: PSD (exact)")
    return summary


def moment_control(q, B):
    F, G, H, n, k = code_control(q, B)
    L = code_moments(F, G, H, n, k)
    # invariance under the relabelling group, and Lemma 1
    nfixed = nfree = 0
    free_vals = {}
    for t in L:
        for img in images(t):
            assert L[img] == L[t]
        e = lemma1_exponent(t, n)
        if e is None:
            nfree += 1
            free_vals[canonical(t)] = L[t]
        else:
            assert L[t] == Fraction(1, q ** e), (t, L[t], e)
    orbits = {canonical(t) for t in L}
    print(f"  exact moments of all 6^{n} = {6**n} assignments; {len(orbits)} orbits; L constant on"
          f" every orbit of the order-{len(GROUP)} group; Lemma 1 verified on all fixed orbits")
    print(f"  free orbits ({len(free_vals)}): " + ", ".join(f"{o}: q^n L = {v * q**n}" for o, v in sorted(free_vals.items())))
    matrix_tests(L, n, q)


def det_mod(M, p):
    n = len(M)
    tot = 0
    for perm in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        prod = 1
        for i in range(n):
            prod *= M[i][perm[i]]
        tot += (-1) ** inv * prod
    return tot % p


def graph_control():
    A = [[0, 4, 0, 0, 4, 1, 4, 4], [4, 0, 1, 4, 1, 3, 3, 0], [0, 1, 0, 1, 2, 4, 1, 4],
         [0, 4, 1, 0, 2, 2, 1, 0], [4, 1, 2, 2, 0, 1, 3, 2], [1, 3, 4, 2, 1, 0, 2, 2],
         [4, 3, 1, 1, 3, 2, 0, 0], [4, 0, 4, 0, 2, 2, 0, 0]]
    n, p = 8, 5
    assert all(A[i][j] == A[j][i] and 0 <= A[i][j] < p for i in range(n) for j in range(n))
    assert all(A[i][i] == 0 for i in range(n))
    cuts = [S for S in itertools.combinations(range(n), 4) if 0 in S]
    dets = []
    for S in cuts:
        Sc = [j for j in range(n) if j not in S]
        dv = det_mod([[A[i][j] for j in Sc] for i in S], p)
        assert dv != 0
        dets.append(dv)
    print(f"AME(8,5) graph state: A symmetric, zero diagonal; all {len(cuts)} balanced-cut blocks A[S,S^c]"
          f" invertible mod 5 (Leibniz determinants {sorted(set(dets))}) -> AME")
    # NUMERICAL sanity replay
    w = np.exp(2j * np.pi / p)
    idx = np.array(list(itertools.product(range(p), repeat=n)))
    Au = np.triu(np.array(A), 1)
    phase = np.einsum("xi,ij,xj->x", idx, Au, idx) % p
    psi = (w ** phase / p ** 4).reshape([p] * n)
    err = 0.0
    for S in cuts:
        Sc = [j for j in range(n) if j not in S]
        Mf = np.transpose(psi, list(S) + Sc).reshape(p ** 4, p ** 4)
        rho = Mf @ Mf.conj().T
        err = max(err, np.abs(rho - np.eye(p ** 4) / p ** 4).max())
    print(f"  NUMERICAL: max |rho_S - I/625| over 35 cuts = {err:.2e}; norm = {np.vdot(psi, psi).real:.15f}")


def main():
    print("Part 1+2: AME(4,3)")
    moment_control(3, [[1, 1], [1, 2]])
    print("Part 1+2: AME(6,4)")
    moment_control(4, [[1, 1, 1], [1, 2, 3], [1, 3, 2]])
    print("Part 1: AME(8,5)")
    graph_control()
    print("ALL CONTROL CHECKS PASSED")


if __name__ == "__main__":
    main()
