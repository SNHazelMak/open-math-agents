"""L1 negative control at n=8: exact three-copy moments of the explicit AME(8,5) graph state
psi(x) = 5^{-4} w^{q(x)}, q(x) = sum_{i<j} A_ij x_i x_j, w = exp(2 pi i/5),
and exact PSD verification of the ordinary and transposed test matrices (Pandya
arXiv:2612.37243v1, Eq. (5) / Appendix A).

Exact method.  For an assignment g = (g_1..g_8) in S_3^8,
  E(W_g) = <psi^{(x)3}| W_g |psi^{(x)3}> = 5^{-24} sum_{X in F_5^24} w^{Q_g(X)},
  Q_g(X) = sum_{i<j} A_ij sum_b x_b(i) [x_{pi_ij(b)}(j) - x_b(j)],   pi_ij = g_j^{-1} g_i
(derived in the proof file).  Writing Q_g = X^T S X with S symmetric over F_5 and
diagonalising S by congruence to diag(a_1..a_r, 0..0), the quadratic Gauss sum
sum_x w^{a x^2} = (a/5) sqrt5 (5 = 1 mod 4) gives E(W_g) = chi * 5^{-r/2},
chi = Legendre(a_1...a_r).  Values are kept exactly as  P + Q sqrt5  with P, Q rational.
E(W_g) = E(W_{g_1^{-1} g}) (left invariance), so only g_1 = e is diagonalised.
"""

import itertools
from fractions import Fraction
from collections import defaultdict

import numpy as np

from c55r1_operators import LETTERS, PERM, compose
from c55r1_certificate15 import (GROUP, images, canonical, lemma1_exponent, ordinary_forms,
                                  primed_forms, abcd_mul, abcd_add, A_, B_, C_, D_, apow, pmul,
                                  padd, pscale, ppow, ONE6)

P5 = 5
A = [[0, 4, 0, 0, 4, 1, 4, 4], [4, 0, 1, 4, 1, 3, 3, 0], [0, 1, 0, 1, 2, 4, 1, 4],
     [0, 4, 1, 0, 2, 2, 1, 0], [4, 1, 2, 2, 0, 1, 3, 2], [1, 3, 4, 2, 1, 0, 2, 2],
     [4, 3, 1, 1, 3, 2, 0, 0], [4, 0, 4, 0, 2, 2, 0, 0]]
N8 = 8
INV2 = 3  # 2^{-1} mod 5


def legendre(a):
    a %= P5
    return 0 if a == 0 else (1 if a in (1, 4) else -1)


def congruence_class(S):
    """Return (r, chi) for symmetric S over F_5 (numpy int array, modified)."""
    S = S.copy() % P5
    n = S.shape[0]
    r = 0
    chi = 1
    active = list(range(n))
    while active:
        sub = S[np.ix_(active, active)]
        diag = [i for i, u in enumerate(active) if S[u, u] % P5]
        if not diag:
            nz = np.argwhere(sub % P5)
            if len(nz) == 0:
                break
            iu, iv = nz[0]
            u, v = active[iu], active[iv]
            # x_u <- x_u + x_v  (congruence by elementary matrix): row u += row v, col u += col v
            S[u, :] = (S[u, :] + S[v, :]) % P5
            S[:, u] = (S[:, u] + S[:, v]) % P5
            assert S[u, u] % P5
            piv = u
        else:
            piv = active[diag[0]]
        a = int(S[piv, piv]) % P5
        ainv = pow(a, P5 - 2, P5)
        rest = [u for u in active if u != piv]
        for u in rest:
            f = (S[u, piv] * ainv) % P5
            if f:
                S[u, :] = (S[u, :] - f * S[piv, :]) % P5
                S[:, u] = (S[:, u] - f * S[:, piv]) % P5
        assert all(S[u, piv] % P5 == 0 for u in rest)
        r += 1
        chi *= legendre(a)
        active = rest
    return r, chi


def quad_matrix(g):
    """Symmetric S with Q_g(X) = X^T S X; variable index 3*i + b."""
    C = np.zeros((3 * N8, 3 * N8), dtype=np.int64)
    inv = {}
    for L, p in PERM.items():
        t = [0, 0, 0]
        for a in range(3):
            t[p[a]] = a
        inv[p] = tuple(t)
    for i in range(N8):
        for j in range(i + 1, N8):
            if A[i][j] == 0:
                continue
            pij = compose(inv[g[j]], g[i])
            for b in range(3):
                u, v1, v2 = 3 * i + b, 3 * j + pij[b], 3 * j + b
                C[u, v1] += A[i][j]
                C[v1, u] += A[i][j]
                C[u, v2] -= A[i][j]
                C[v2, u] -= A[i][j]
    return (C * INV2) % P5


def brute_check():
    """Tiny cross-check of the Gauss-sum formula against direct summation (n=2 sites, 6 vars)."""
    w = np.exp(2j * np.pi / P5)
    rng = np.random.default_rng(1)
    for _ in range(20):
        M = rng.integers(0, P5, (4, 4))
        S = (M + M.T) % P5
        X = np.array(list(itertools.product(range(P5), repeat=4)))
        direct = np.sum(w ** (np.einsum("xi,ij,xj->x", X, S, X) % P5))
        r, chi = congruence_class(S)
        assert abs(direct - chi * P5 ** (4 - r) * np.sqrt(5) ** r) < 1e-8
    print("NUMERICAL cross-check of the Gauss-sum/congruence formula on 20 random 4-variable forms: OK")


def moments():
    letters = [PERM[L] for L in LETTERS]
    index = {p: i for i, p in enumerate(letters)}
    # reduced moments h = (e, h_2..h_8): 5^12 E = R + Q sqrt5 with integers R, Q
    red_R = {}
    red_Q = {}
    cache = {}
    for tail in itertools.product(range(6), repeat=N8 - 1):
        g = (letters[0],) + tuple(letters[t] for t in tail)
        # canonicalise under simultaneous conjugation (preserves g_1 = e and E)
        key = min(tuple(index[compose(inverse(tau), compose(x, tau))] for x in g) for tau in letters)
        if key not in cache:
            r, chi = congruence_class(quad_matrix(tuple(letters[k] for k in key)))
            assert chi != 0
            if r % 2 == 0:
                cache[key] = (chi * 5 ** (12 - r // 2), 0)
            else:
                cache[key] = (0, chi * 5 ** (12 - (r + 1) // 2))
        red_R[(0,) + tail], red_Q[(0,) + tail] = cache[key]
    print(f"diagonalised {len(cache)} conjugation classes of assignments with g_1 = e")
    Rsum = defaultdict(int)
    Qsum = defaultdict(int)
    cnt = defaultdict(int)
    for g0 in range(6):
        for h, R in red_R.items():
            g = tuple(index[compose(letters[g0], letters[x])] for x in h)
            mult = [0] * 6
            for x in g:
                mult[x] += 1
            mult = tuple(mult)
            Rsum[mult] += R
            Qsum[mult] += red_Q[h]
            cnt[mult] += 1
    L = {t: (Fraction(Rsum[t], 5 ** 12 * cnt[t]), Fraction(Qsum[t], 5 ** 12 * cnt[t])) for t in cnt}
    assert sum(cnt.values()) == 6 ** N8
    return L


def inverse(p):
    t = [0, 0, 0]
    for a in range(3):
        t[p[a]] = a
    return tuple(t)


# ------------------------------------------------ exact arithmetic in Q(sqrt5)
def qmul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qsign(x):
    a, b = x
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    # opposite signs: compare a^2 with 5 b^2
    s = (a * a > 5 * b * b) - (a * a < 5 * b * b)
    return s if a > 0 else -s


def qinv(x):
    a, b = x
    nrm = a * a - 5 * b * b
    return (a / nrm, -b / nrm)


def psd_exact_q5(mat):
    a = [list(row) for row in mat]
    n = len(a)
    rank = 0
    zero = (Fraction(0), Fraction(0))
    for i in range(n):
        p = a[i][i]
        sp = qsign(p)
        if sp < 0:
            return False, rank
        if sp == 0:
            if any(a[i][j] != zero for j in range(i + 1, n)):
                return False, rank
            continue
        rank += 1
        pinv = qinv(p)
        for j in range(i + 1, n):
            if a[i][j] != zero:
                f = qmul(a[i][j], pinv)
                for l in range(j, n):
                    t = qmul(f, a[i][l])
                    a[j][l] = (a[j][l][0] - t[0], a[j][l][1] - t[1])
    return True, rank


def form_value(L, a, b, c, counts, forms):
    X, Y, ent = forms
    full = abcd_mul(apow(abcd_add((1, abcd_mul(A_, D_)), (-1, abcd_mul(B_, C_))), c), {tuple(counts): Fraction(1)})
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
    tot = [Fraction(0), Fraction(0)]
    for t, (x, y) in poly.items():
        re = Fraction(x) - Fraction(y, 2)
        tot[0] += re * L[t][0]
        tot[1] += re * L[t][1]
    return tuple(tot)


def main():
    brute_check()
    L = moments()
    n = N8
    nfix = 0
    free = {}
    for t in L:
        for img in images(t):
            assert L[img] == L[t]
        e = lemma1_exponent(t, n)
        if e is None:
            free[canonical(t)] = L[t]
        else:
            assert L[t] == (Fraction(1, 5 ** e), 0), (t, L[t], e)
            nfix += 1
    orbits = {canonical(t) for t in L}
    print(f"AME(8,5): exact moments of all 6^8 assignments; {len(orbits)} orbits; L constant on orbits of the"
          f" order-{len(GROUP)} group; Lemma 1 verified on all fixed orbits")
    for o, (p, q) in sorted(free.items()):
        print(f"  free orbit {o}: 5^8 L = {p * 5**8}" + (f" + {q * 5**8} sqrt5" if q else ""))
    for label, forms in [("ordinary", ordinary_forms()), ("transposed", primed_forms(5))]:
        nmat = dims = rk_tot = 0
        for m in range(n + 1):
            for c in range((n - m) // 2 + 1):
                for b in range(n - m - 2 * c + 1):
                    a = n - m - 2 * c - b
                    strings = list(itertools.product((0, 1), repeat=m))
                    cache = {}
                    mat = []
                    for j in strings:
                        row = []
                        for k in strings:
                            cnt = [0, 0, 0, 0]
                            for x, y in zip(j, k):
                                cnt[2 * x + y] += 1
                            cnt = tuple(cnt)
                            if cnt not in cache:
                                cache[cnt] = form_value(L, a, b, c, cnt, forms)
                            row.append(cache[cnt])
                        mat.append(row)
                    assert all(mat[i][j] == mat[j][i] for i in range(len(mat)) for j in range(i))
                    ok, rk = psd_exact_q5(mat)
                    assert ok, (label, a, b, c, m)
                    nmat += 1
                    dims += len(mat)
                    rk_tot += rk
        print(f"  {label}: all {nmat} matrices, full real auxiliary space, total dim {dims}, total rank {rk_tot}: PSD (exact)")
    print("AME(8,5) MOMENT-LEVEL CONTROL PASSED")


if __name__ == "__main__":
    main()
