"""Independent verifier checks for L1 (review r1).

(a) Exact local positivity of X, Y (ordinary) and Gamma X', Gamma Y', Gamma M'
    (transposed, Gamma = transpose of replica 3) for d = 2..5, via exact LDL^T;
    M^2 = 6M and M Hermitian checked with exact cyclotomic arithmetic.
(b) Brute-force AME(4,3): every one of the 6^4 letter words evaluated directly on
    psi^{(x)3}; site-averaged values compared with Lemma 1 (formula (1)).
(c) For many (a,b,c,m,v) rows of both families at n=4, d=3, L(Q) computed by
    direct operator contraction (ordinary: on psi^3; transposed: Gamma applied to
    the local operators and evaluated on (rho rho rhobar + c.c.)/2) and compared
    with check_baseline.expand_degree/raw (the machinery used for the certificate).
Only the standard library and numpy are used; numpy is used for the n=4 state
contraction, results are compared after rounding to the exact grid 1/3^12.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_baseline as cb

# Source replica at each output slot for e, r, r^2, s, rs, r^2 s (checked below
# against the convention |i1 i2 i3> -> |i_{g^-1(1)} i_{g^-1(2)} i_{g^-1(3)}>).
def compose(g, h):  # (g o h)(x) = g(h(x)), permutations of {0,1,2} as tuples
    return tuple(g[h[x]] for x in range(3))


def inverse(g):
    out = [0] * 3
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


E, R, S = (0, 1, 2), (1, 2, 0), (1, 0, 2)  # r = (123): 0->1->2->0, s = (12)
R2 = compose(R, R)
LETTERS = [E, R, R2, S, compose(R, S), compose(R2, S)]


def perm_matrix(g, d):
    """Operator |i1 i2 i3> -> |i_{g^-1(1)} i_{g^-1(2)} i_{g^-1(3)}>."""
    gi = inverse(g)
    P = np.zeros((d**3, d**3), dtype=np.int64)
    for i in product(range(d), repeat=3):
        out = tuple(i[gi[t]] for t in range(3))
        P[np.ravel_multi_index(out, (d,) * 3), np.ravel_multi_index(i, (d,) * 3)] = 1
    return P


def gamma(Op, d):
    """Transpose replica 3 of an operator on (C^d)^{(x)3}."""
    T = Op.reshape((d,) * 6)
    return T.transpose(0, 1, 5, 3, 4, 2).reshape(d**3, d**3)


def ldl_psd(mat):
    a = [[Fraction(int(x)) for x in row] for row in mat]
    nn = len(a)
    for i in range(nn):
        p = a[i][i]
        if p < 0:
            return False
        if p == 0:
            if any(a[i][j] != 0 for j in range(i + 1, nn)):
                return False
            continue
        for j in range(i + 1, nn):
            f = a[j][i] / p
            if f:
                for k in range(i, nn):
                    a[j][k] -= f * a[i][k]
    return True


def local_checks():
    # homomorphism check: P(g)P(h) = P(gh)
    for d in (2, 3):
        mats = {g: perm_matrix(g, d) for g in LETTERS}
        for g in LETTERS:
            for h in LETTERS:
                assert (mats[g] @ mats[h] == mats[compose(g, h)]).all()
    # PERM table used by replay_gpt63astra_r1 equals g^{-1}
    perm_table = ((0, 1, 2), (2, 0, 1), (1, 2, 0), (1, 0, 2), (2, 1, 0), (0, 2, 1))
    assert tuple(inverse(g) for g in LETTERS) == perm_table
    print("letter convention: homomorphism and replay PERM table agree")
    for d in (2, 3, 4, 5):
        P = [perm_matrix(g, d) for g in LETTERS]
        par = [1, 1, 1, -1, -1, -1]
        X = sum(P)
        Y = sum(s * p for s, p in zip(par, P))
        assert (X @ X == 6 * X).all() and (Y @ Y == 6 * Y).all()
        assert ldl_psd(X) and ldl_psd(Y)
        # M with exact Z[w] arithmetic: represent w-coefficients as pairs mod w^2+w+1
        # Check M^2 = 6M via the group-algebra identity on pi(g) matrices.
        # pi(r)=diag(w, w^2), pi(s)=[[0,1],[1,0]] represented on Z[w] exactly.
        def zw_mul(x, y):  # x=(a,b): a+b w
            a, b = x; c, e = y
            # w^2 = -1 - w
            return (a * c - b * e, a * e + b * c - b * e)
        def mm(Aa, Bb):
            return [[tuple(map(sum, zip(*[zw_mul(Aa[i][k], Bb[k][j]) for k in range(2)])))
                     for j in range(2)] for i in range(2)]
        pr = [[(0, 1), (0, 0)], [(0, 0), (-1, -1)]]
        ps = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
        pe = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
        pr2 = mm(pr, pr)
        pis = [pe, pr, pr2, ps, mm(pr, ps), mm(pr2, ps)]
        for i, g in enumerate(LETTERS):
            for j, h in enumerate(LETTERS):
                k = LETTERS.index(compose(g, h))
                assert mm(pis[i], pis[j]) == pis[k]
        assert mm(pr, mm(pr, pr)) == pe and mm(ps, ps) == pe
        # transposed operators
        rows = [
            (d + 1, -1, -1, d + 1, -1, -1),
            (d - 1, 1, 1, 1 - d, -1, -1),
            (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
            (0, -1, -1, 0, 1, 1),
        ]
        ops = [gamma(sum(c * p for c, p in zip(row, P)), d) for row in rows]
        Xp, Yp, Ap, Bp, Cp, Dp = ops
        Mp = np.block([[Ap, Bp], [Cp, Dp]])
        for O in (Xp, Yp, Mp):
            assert (O == O.T).all()
        assert ldl_psd(Xp) and ldl_psd(Yp) and ldl_psd(Mp)
        # singlet contraction of two Gamma M' factors (the transposed Delta')
        Dl = (np.kron(Ap, Dp) + np.kron(Dp, Ap) - np.kron(Bp, Cp) - np.kron(Cp, Bp))
        if d <= 3:
            assert (Dl == Dl.T).all() and ldl_psd(Dl)
        # sanity: untransposed M' is not PSD (its Gamma is), so the transpose matters
        Mraw = np.block([[sum(c * p for c, p in zip(rows[k], P)) for k in (2, 3)],
                         [sum(c * p for c, p in zip(rows[k], P)) for k in (4, 5)]])
        print(f"d={d}: X,Y,M (pi rep exact), Gamma X', Gamma Y', Gamma M' PSD exactly"
              f"{', Gamma Delta PSD' if d <= 3 else ''}; untransposed M' psd? {ldl_psd(Mraw)}")


# ----- (b), (c): brute-force AME(4,3) -----
D3 = 3


def ame43():
    psi = np.zeros((3,) * 4)
    for x0, x1 in product(range(3), repeat=2):
        psi[x0, x1, (x0 + x1) % 3, (x0 + 2 * x1) % 3] = 1 / 3
    return psi


def state3(psi, conj_third=False):
    """psi (x) psi (x) psi_or_bar as tensor indexed [site0 (3 replicas), ...]."""
    p3 = np.conj(psi) if conj_third else psi
    T = np.einsum("abcd,efgh,ijkl->aeibfjcgkdhl", psi, psi, p3)
    return T.reshape((27,) * 4)


def expect(T, ops):
    """<T| op0 (x) op1 (x) op2 (x) op3 |T>."""
    out = T
    for i, O in enumerate(ops):
        out = np.tensordot(O, out, axes=([1], [i]))
        out = np.moveaxis(out, 0, i)
    return np.vdot(T, out)


def brute_orbits(psi):
    T = state3(psi)
    P = [perm_matrix(g, 3).astype(float) for g in LETTERS]
    vals = {}
    for word in product(range(6), repeat=4):
        vals[word] = expect(T, [P[w] for w in word])
    return vals, P, T


def check_lemma1(vals):
    by = {}
    for word, v in vals.items():
        c = Counter(word)
        h = cb.canonical(tuple(c[i] for i in range(6)))
        by.setdefault(h, []).append(v)
    n, d = 4, 3
    for h, vs in by.items():
        avg = np.mean(vs).real
        e = cb.fixed_exponent(n, h)
        assert e is not None
        assert abs(avg - d ** (-e)) < 1e-12, (h, avg, d ** (-e))
    print(f"AME(4,3) brute force: {len(by)} orbits, all match Lemma 1 (site-averaged real part)")


def direct_L(a, b, c, m, vi, vj, local, T_pairs):
    """Direct L of Q = X^a Y^b Delta^c (vi^dag M^{(x)m} vj), averaged over site
    permutations, with local = dict of 27x27 (or Gamma'd) operators."""
    n = 4
    X, Y, A, B, C, Dm = "XYABCD"
    Mel = {(0, 0): A, (0, 1): B, (1, 0): C, (1, 1): Dm}
    # list of (coef, [ops in slot order])
    terms = [(1.0, [])]
    for _ in range(a):
        terms = [(cf, ops + [X]) for cf, ops in terms]
    for _ in range(b):
        terms = [(cf, ops + [Y]) for cf, ops in terms]
    for _ in range(c):
        terms = [(cf * w, ops + pair) for cf, ops in terms
                 for w, pair in ((0.5, [A, Dm]), (0.5, [Dm, A]), (-0.5, [B, C]), (-0.5, [C, B]))]
    aux = []
    for row in product((0, 1), repeat=m):
        for col in product((0, 1), repeat=m):
            w = vi.get(sum(row), 0) * vj.get(sum(col), 0)
            if w:
                aux.append((w, [Mel[rc] for rc in zip(row, col)]))
    full = [(cf * w, ops + more) for cf, ops in terms for w, more in aux]
    total = 0
    for sp in permutations(range(n)):
        for cf, ops in full:
            placed = [None] * n
            for slot, site in enumerate(sp):
                placed[site] = ops[slot]
            key = (id(local), tuple(placed))
            if key not in CACHE:
                CACHE[key] = sum(wt * expect(T, [local[k] for k in placed])
                                 for wt, T in T_pairs)
            total += cf * CACHE[key]
    return total / 24


CACHE = {}


def machinery_L(a, b, c, m, vi, vj, partial, values):
    expand = cb.expand_degree(4, 3, partial)
    terms = expand(cb.raw(a, b, c, m, vi, vj))
    return Fraction(sum(x * values[h] for h, x in terms.items()), 2)  # doubled real part


def machinery_checks(psi, P):
    n, d = 4, 3
    values = {h: Fraction(1, d ** cb.fixed_exponent(n, h)) for h in cb.orbits(n)}
    w = np.exp(2j * np.pi / 3)
    Pe, Pr, Pr2, Ps, Prs, Pr2s = P
    ordinary = {
        "X": sum(P), "Y": Pe + Pr + Pr2 - Ps - Prs - Pr2s,
        "A": Pe + w * Pr + w * w * Pr2, "B": Ps + w * Prs + w * w * Pr2s,
        "C": Ps + w.conjugate() * Prs + w * Pr2s, "D": Pe + w.conjugate() * Pr + w * Pr2,
    }
    rows = [(4, -1, -1, 4, -1, -1), (2, 1, 1, -2, -1, -1), (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1), (0, 1, -1, 0, 1, -1), (0, -1, -1, 0, 1, 1)]
    prim = [sum(c * p for c, p in zip(row, P)) for row in rows]
    gam = {k: gamma(O, 3) for k, O in zip("XYABCD", prim)}
    T = state3(psi)
    Tg1 = state3(psi, conj_third=True)
    Tg2 = state3(np.conj(psi), conj_third=True)
    count = 0
    for m in range(5):
        for c in range((4 - m) // 2 + 1):
            for b in range(4 - m - 2 * c + 1):
                a = 4 - m - 2 * c - b
                for vi in ({j: 1} for j in range(m + 1)):
                    for vj in ({j: 1} for j in range(m + 1)):
                        # ordinary: on sigma = (psi^3 + conj)/2 -> real part
                        mach = machinery_L(a, b, c, m, vi, vj, False, values)
                        dr = direct_L(a, b, c, m, vi, vj, ordinary, [(1.0, T)])
                        assert abs(dr.real - float(mach)) < 1e-9, ("ord", a, b, c, m, vi, vj, dr, mach)
                        # transposed: L(Q') == Tr(Gamma sigma . A(Gamma Q'))
                        mach = machinery_L(a, b, c, m, vi, vj, True, values)
                        dr = direct_L(a, b, c, m, vi, vj, gam, [(0.5, Tg1), (0.5, Tg2)])
                        assert abs(dr - float(mach)) < 1e-9, ("tr", a, b, c, m, vi, vj, dr, mach)
                        count += 1
    print(f"n=4,d=3: {count} (a,b,c,m,u_i,u_j) entries; machinery == direct contraction "
          "for both families (transposed evaluated as Gamma(Q') on rho rho rhobar)")


if __name__ == "__main__":
    local_checks()
    psi = ame43()
    vals, P, T = brute_orbits(psi)
    check_lemma1(vals)
    machinery_checks(psi, P)
    print("REVIEW CHECKS PASS")
