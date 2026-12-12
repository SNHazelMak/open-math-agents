"""Exact core for the "index-2 equality" support branch of AME(2m, d).

Setting (n = 2m sites, local dimension d, support size 2*d^m, the 512-word branch for (8,4)).
Words are integers in base d; digit i (least significant first) is the symbol at site i.

(S) support conditions on C (|C| = 2 d^m):
    for every m-set T and every pattern on T^c exactly two words of C carry it, and
    for every cut {S, S^c} the bipartite graph rows = S-patterns, cols = S^c-patterns, edges = C
    is a disjoint union of K_{2,2}.
(P) phase system: for every cut and every K22 block (x, y, z, w) with
    y = row partner of x (same S-pattern), z = column partner (same S^c-pattern), w = 4th corner,
        phi(x) + phi(w) - phi(y) - phi(z) = 1/2  (mod 1).

Everything here is exact (Python ints / Fractions). No floating point is used for any decision.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd


def digits(w, n, d):
    out = []
    for _ in range(n):
        out.append(w % d)
        w //= d
    return out


def undigits(ds, d):
    w = 0
    for s in reversed(ds):
        w = w * d + s
    return w


def msets(n, m):
    return list(combinations(range(n), m))


def cuts(n):
    """One representative S (containing site 0) per complementary pair of m-sets."""
    m = n // 2
    return [S for S in msets(n, m) if 0 in S]


def pattern(dg, sites):
    return tuple(dg[i] for i in sites)


def check_support(C, n, d, want_blocks=True):
    """Exact check of (S). Returns (ok, reason, blocks). blocks = list of (cut_index, x, y, z, w)."""
    m = n // 2
    C = sorted(set(C))
    if len(C) != 2 * d ** m:
        return False, "size %d != %d" % (len(C), 2 * d ** m), None
    D = {w: digits(w, n, d) for w in C}
    # strength / index-2: every pattern on every m-set appears exactly twice
    for T in msets(n, m):
        cnt = {}
        for w in C:
            k = pattern(D[w], T)
            cnt[k] = cnt.get(k, 0) + 1
        if len(cnt) != d ** m or any(v != 2 for v in cnt.values()):
            return False, "fiber count fails on m-set %s" % (T,), None
    blocks = []
    for ci, S in enumerate(cuts(n)):
        Sc = tuple(i for i in range(n) if i not in S)
        rows, cols = {}, {}
        for w in C:
            rows.setdefault(pattern(D[w], S), []).append(w)
            cols.setdefault(pattern(D[w], Sc), []).append(w)
        seen = set()
        for x in C:
            if x in seen:
                continue
            r = rows[pattern(D[x], S)]
            y = r[0] if r[1] == x else r[1]          # row partner (differs only on S^c)
            c = cols[pattern(D[x], Sc)]
            z = c[0] if c[1] == x else c[1]          # column partner (differs only on S)
            wd = [D[z][i] if i in S else D[y][i] for i in range(n)]
            w = undigits(wd, d)
            if w not in D:
                return False, "K22 fails on cut %s at word %d" % (S, x), None
            # the 4 words must close up: w is the row partner of z and the column partner of y
            rz = rows[pattern(D[z], S)]
            cy = cols[pattern(D[y], Sc)]
            if set(rz) != {z, w} or set(cy) != {y, w}:
                return False, "K22 not closed on cut %s at word %d" % (S, x), None
            for u in (x, y, z, w):
                if u in seen:
                    return False, "overlapping blocks on cut %s" % (S,), None
                seen.add(u)
            blocks.append((ci, x, y, z, w))
    return True, "ok", (blocks if want_blocks else None)


def phase_matrix(C, blocks):
    idx = {w: i for i, w in enumerate(sorted(set(C)))}
    rows = []
    for (_, x, y, z, w) in blocks:
        r = {idx[x]: 1, idx[w]: 1}
        r[idx[y]] = r.get(idx[y], 0) - 1
        r[idx[z]] = r.get(idx[z], 0) - 1
        rows.append({k: v for k, v in r.items() if v})
    return rows, len(idx), idx


def integer_echelon(rows, N):
    """Row-reduce A (list of sparse dict rows, M x N) over Z by unimodular row operations,
    tracking U (sparse dict rows, M x M).  Returns (R, U, rank) with U A = R, R in echelon form and
    rows rank..M-1 of R zero; those rows of U form a Z-basis of the integer left kernel of A."""
    M = len(rows)
    R = [dict(r) for r in rows]
    U = [{i: 1} for i in range(M)]
    piv_row = 0
    pivots = []

    def axpy(dst, src, a):  # dst += a*src (sparse)
        for k, v in src.items():
            nv = dst.get(k, 0) + a * v
            if nv:
                dst[k] = nv
            else:
                dst.pop(k, None)

    for j in range(N):
        cand = [r for r in range(piv_row, M) if R[r].get(j, 0)]
        if not cand:
            continue
        while True:
            cand = [r for r in cand if R[r].get(j, 0)]
            best = min(cand, key=lambda r: abs(R[r][j]))
            done = True
            for r in cand:
                if r == best:
                    continue
                q = R[r][j] // R[best][j]
                axpy(R[r], R[best], -q)
                axpy(U[r], U[best], -q)
                if R[r].get(j, 0):
                    done = False
            if done:
                break
        R[piv_row], R[best] = R[best], R[piv_row]
        U[piv_row], U[best] = U[best], U[piv_row]
        pivots.append(j)
        piv_row += 1
        if piv_row == M:
            break
    return R, U, piv_row, pivots


def matvec_left(y, rows, N):
    """y^T A for sparse y (dict row->coef)."""
    out = {}
    for r, c in y.items():
        for k, v in rows[r].items():
            nv = out.get(k, 0) + c * v
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def decide_phases(rows, N):
    """Exact decision of A phi = 1/2 (mod 1).
    Returns ('SOLVABLE', phi as list of Fractions) or ('INFEASIBLE', y) with y an integer vector
    (dict) satisfying y^T A = 0 exactly and sum(y) odd (an independently checkable certificate)."""
    M = len(rows)
    R, U, rank, pivots = integer_echelon(rows, N)
    for i in range(rank, M):
        if sum(U[i].values()) % 2:
            y = U[i]
            assert not matvec_left(y, rows, N), "certificate is not in the left kernel"
            return "INFEASIBLE", y
    # solvable: back-substitute R phi = U b exactly (b = 1/2 * ones)
    half = Fraction(1, 2)
    Ub = [half * sum(U[i].values()) for i in range(M)]
    phi = [Fraction(0)] * N
    for i in reversed(range(rank)):
        j = pivots[i]
        s = Ub[i] - sum(v * phi[k] for k, v in R[i].items() if k != j)
        phi[j] = s / R[i][j]
    ok, _ = verify_phase_solution(rows, phi)
    assert ok
    return "SOLVABLE", phi


def verify_phase_solution(rows, phi):
    """Exact: every equation sum_k a_k phi_k - 1/2 must be an integer."""
    for i, r in enumerate(rows):
        v = sum(c * phi[k] for k, c in r.items()) - Fraction(1, 2)
        if v.denominator != 1:
            return False, i
    return True, None


def verify_infeasibility_certificate(rows, N, y):
    return (not matvec_left(y, rows, N)) and sum(y.values()) % 2 == 1


def build_state(C, phi, n, d):
    """Equal-modulus state psi(x) = exp(2 pi i phi(x)) / sqrt(|C|) as a dense complex numpy vector."""
    import numpy as np
    Cs = sorted(set(C))
    psi = np.zeros(d ** n, dtype=complex)
    for w, p in zip(Cs, phi):
        psi[w] = np.exp(2j * np.pi * float(p))
    return psi / np.sqrt(len(Cs))


def numeric_max_cut_error(psi, n, d):
    """Float sanity check only (never used for a decision): max over cuts of ||d^m M M^dag - I||_max."""
    import numpy as np
    m = n // 2
    T = psi.reshape([d] * n)  # axis 0 = most significant digit = site n-1
    worst = 0.0
    for S in cuts(n):
        axes = [n - 1 - i for i in S]
        rest = [a for a in range(n) if a not in axes]
        Mx = np.transpose(T, axes + rest).reshape(d ** m, d ** m)
        E = d ** m * Mx @ Mx.conj().T - np.eye(d ** m)
        worst = max(worst, float(np.abs(E).max()))
    return worst


def partner_maps(C, n, d):
    """sigma_T for every m-set T: dict T -> {x: partner}. Requires the index-2 fiber property."""
    m = n // 2
    D = {w: digits(w, n, d) for w in C}
    out = {}
    for T in msets(n, m):
        Tc = tuple(i for i in range(n) if i not in T)
        fib = {}
        for w in C:
            fib.setdefault(pattern(D[w], Tc), []).append(w)
        sig = {}
        for f in fib.values():
            assert len(f) == 2
            sig[f[0]], sig[f[1]] = f[1], f[0]
        out[T] = sig
    return out


def hamming(a, b, n, d):
    return sum(1 for i in range(n) if (a // d ** i) % d != (b // d ** i) % d)


def diffset(a, b, n, d):
    return tuple(i for i in range(n) if (a // d ** i) % d != (b // d ** i) % d)
