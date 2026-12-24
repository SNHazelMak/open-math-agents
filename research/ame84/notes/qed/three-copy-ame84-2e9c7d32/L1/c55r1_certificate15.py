"""L1: independent exact replay of Pandya's AME(15,3) certificate (arXiv:2612.37243v1,
Appendix B), built from the printed formulas only (the supplement's witness/programs
are NOT used).  All arithmetic is exact (Python integers / Fractions, Z[w]).

Pipeline
  1. Letter conventions and the 2x2 entries A,B,C,D of M are imported from
     c55r1_operators.py, where they are verified at operator level.
  2. Each summand of O and T is formed as (positive scalar) * X^a Y^b Delta^c * U, where
     U is the printed polynomial in A,B,C,D; we check U * (positive scale) equals the
     auxiliary contraction v^T M^{(x)m} v for the stated real vector v.
  3. Every operator product is expanded to a commutative polynomial in the six letters
     (coefficient of a monomial = sum of coefficients of all party assignments with those
     letter multiplicities); we keep Re of the Z[w] coefficients (see proof, Sec. 2.3).
  4. Monomials are collected into orbits of the order-72 relabelling group, generated
     from left/right multiplication and inversion; Lemma 1 values are applied with a
     consistency check over every admissible relabelling.
"""

import itertools
from fractions import Fraction
from collections import defaultdict

from c55r1_operators import LETTERS, PERM, compose, pi_matrix

IDX = {L: i for i, L in enumerate(LETTERS)}


# ---------------------------------------------------------------- Z[w] scalars
def zm(x, y):
    a1, b1 = x
    a2, b2 = y
    return (a1 * a2 - b1 * b2, a1 * b2 + b1 * a2 - b1 * b2)


def za(x, y):
    return (x[0] + y[0], x[1] + y[1])


# ---------------------------------------------------------------- polynomials
def pmul(P, Q):
    out = defaultdict(lambda: (0, 0))
    for e1, c1 in P.items():
        for e2, c2 in Q.items():
            e = tuple(i + j for i, j in zip(e1, e2))
            out[e] = za(out[e], zm(c1, c2))
    return {e: c for e, c in out.items() if c != (0, 0)}


def padd(P, Q, s=1):
    out = dict(P)
    for e, c in Q.items():
        out[e] = za(out.get(e, (0, 0)), (s * c[0], s * c[1]))
    return {e: c for e, c in out.items() if c != (0, 0)}


def pscale(P, k):
    return {e: (k * c[0], k * c[1]) for e, c in P.items()}


ONE6 = {(0,) * 6: (1, 0)}


def linear(coeffs):
    """coeffs: dict letter -> Z[w] pair."""
    out = {}
    for L, c in coeffs.items():
        if c != (0, 0):
            e = [0] * 6
            e[IDX[L]] = 1
            out[tuple(e)] = c
    return out


def ppow(P, k, cache):
    key = (id(P), k)
    if key not in cache:
        cache[key] = ONE6 if k == 0 else pmul(ppow(P, k - 1, cache), P)
    return cache[key]


# ---------------------------------------------------------------- local forms
def ordinary_forms():
    ent = {}
    for j, k in itertools.product(range(2), repeat=2):
        ent[j, k] = linear({L: (int(pi_matrix(L)[0][j, k]), int(pi_matrix(L)[1][j, k])) for L in LETTERS})
    X = linear({L: (1, 0) for L in LETTERS})
    Y = linear({L: ((1 if PERM[L] in [(0, 1, 2), (1, 2, 0), (2, 0, 1)] else -1), 0) for L in LETTERS})
    return X, Y, ent


def primed_forms(d):
    rows = {
        "X": (d + 1, -1, -1, d + 1, -1, -1),
        "Y": (d - 1, 1, 1, 1 - d, -1, -1),
        "A": (0, 1, 1, 0, 1, 1),
        "B": (0, -1, 1, 0, 1, -1),
        "C": (0, 1, -1, 0, 1, -1),
        "D": (0, -1, -1, 0, 1, 1),
    }
    f = {k: linear({L: (c, 0) for L, c in zip(LETTERS, row)}) for k, row in rows.items()}
    return f["X"], f["Y"], {(0, 0): f["A"], (0, 1): f["B"], (1, 0): f["C"], (1, 1): f["D"]}


# ---------------------------------------------------------------- ABCD polys
# an ABCD polynomial: dict (n00, n01, n10, n11) -> Fraction  (A=M00, B=M01, C=M10, D=M11)
def abcd_mul(P, Q):
    out = defaultdict(Fraction)
    for e1, c1 in P.items():
        for e2, c2 in Q.items():
            out[tuple(i + j for i, j in zip(e1, e2))] += c1 * c2
    return {e: c for e, c in out.items() if c}


def abcd_add(*terms):
    out = defaultdict(Fraction)
    for s, P in terms:
        for e, c in P.items():
            out[e] += s * c
    return {e: c for e, c in out.items() if c}


def var(i, k=1):
    e = [0, 0, 0, 0]
    e[i] = k
    return {tuple(e): Fraction(1)}


A_, B_, C_, D_ = (var(i) for i in range(4))


def apow(P, k):
    out = {(0, 0, 0, 0): Fraction(1)}
    for _ in range(k):
        out = abcd_mul(out, P)
    return out


def contraction(m, v):
    """v: dict bitstring(tuple) -> int.  Commutative image of sum_{j,k} v_j v_k prod_i M_{j_i k_i}."""
    out = defaultdict(Fraction)
    for j, vj in v.items():
        for k, vk in v.items():
            e = [0, 0, 0, 0]
            for ji, ki in zip(j, k):
                e[2 * ji + ki] += 1
            out[tuple(e)] += vj * vk
    return {e: c for e, c in out.items() if c}


def u(m, j):
    return {b: 1 for b in itertools.product((0, 1), repeat=m) if sum(b) == j}


def vcomb(*pairs):
    out = defaultdict(int)
    for s, v in pairs:
        for b, c in v.items():
            out[b] += s * c
    return {b: c for b, c in out.items() if c}


# ---------------------------------------------------------------- relabelling group
def inverse(g):
    out = [0, 0, 0]
    for a in range(3):
        out[g[a]] = a
    return tuple(out)


def relabel_group():
    perms = list(PERM.values())
    name = {v: k for k, v in PERM.items()}
    maps = set()
    for sg in perms:
        for tg in perms:
            for inv in (False, True):
                f = []
                for L in LETTERS:
                    g = compose(sg, compose(PERM[L], tg))
                    if inv:
                        g = inverse(g)
                    f.append(IDX[name[g]])
                maps.add(tuple(f))
    return sorted(maps)


GROUP = relabel_group()


def images(t):
    out = []
    for f in GROUP:
        img = [0] * 6
        for i, c in enumerate(t):
            img[f[i]] += c
        out.append(tuple(img))
    return out


def canonical(t):
    return min(images(t))


def lemma1_exponent(t, n):
    """Return e with L = d^{-e} if some relabelling has k <= n//2 (checking all agree), else None."""
    vals = set()
    for img in images(t):
        k = n - img[IDX["e"]] - img[IDX["s"]]
        if k <= n // 2:
            h = img[IDX["r"]] + img[IDX["r2"]] + img[IDX["s"]]
            vals.add(k + min(h, n - h))
    assert len(vals) <= 1, (t, vals)
    return vals.pop() if vals else None


def all_orbits(n):
    seen = set()
    for t in itertools.product(range(n + 1), repeat=5):
        if sum(t) <= n:
            seen.add(canonical(t + (n - sum(t),)))
    return sorted(seen)


# ---------------------------------------------------------------- expansion
def expand_term(scalar, a, b, c, U, forms):
    """Return dict canonical-orbit -> Fraction coefficient of Re(...) for
    scalar * X^a Y^b Delta^c * U (U an ABCD polynomial), commutative letter expansion."""
    X, Y, ent = forms
    full = abcd_mul(apow(abcd_add((1, abcd_mul(A_, D_)), (-1, abcd_mul(B_, C_))), c), U)
    cache = {}
    keys = [(0, 0), (0, 1), (1, 0), (1, 1)]
    letters_poly = {}
    for e, coef in full.items():
        mono = ONE6
        for key, k in zip(keys, e):
            mono = pmul(mono, ppow(ent[key], k, cache))
        assert coef.denominator == 1
        letters_poly = padd(letters_poly, pscale(mono, int(coef.numerator)))
    pre = ONE6
    for _ in range(a):
        pre = pmul(pre, X)
    for _ in range(b):
        pre = pmul(pre, Y)
    total = pmul(pre, letters_poly)
    re = defaultdict(Fraction)
    im_by_orbit = defaultdict(int)
    for t, (x, y) in total.items():
        o = canonical(t)
        re[o] += scalar * (Fraction(x) - Fraction(y, 2))  # Re(x + y w) = x - y/2
        im_by_orbit[o] += y
    return re, im_by_orbit


def check_symmetric_function_identities(ent):
    """Pandya App. B: a=AD=f1^2-3f2, p=A^3+D^3=2f1^3-9f1f2+27f3, L=A^6+D^6=p^2-2a^3,
    and the same for the odd triple with B, C."""
    cache = {}
    for (P, Qf), trip in [((ent[0, 0], ent[1, 1]), ("e", "r", "r2")), ((ent[0, 1], ent[1, 0]), ("s", "rs", "r2s"))]:
        x, y, z = (linear({L: (1, 0)}) for L in trip)
        f1 = padd(padd(x, y), z)
        f2 = padd(padd(pmul(x, y), pmul(x, z)), pmul(y, z))
        f3 = pmul(pmul(x, y), z)
        a = pmul(P, Qf)
        assert a == padd(pmul(f1, f1), pscale(f2, 3), -1)
        p = padd(ppow(P, 3, cache), ppow(Qf, 3, cache))
        p2 = padd(padd(pscale(ppow(f1, 3, cache), 2), pscale(pmul(f1, f2), 9), -1), pscale(f3, 27))
        assert p == p2
        L6 = padd(ppow(P, 6, cache), ppow(Qf, 6, cache))
        assert L6 == padd(pmul(p, p), pscale(pmul(pmul(a, a), a), 2), -1)
    print("App. B symmetric-function identities (a, p, L and b, q, H) verified")


def main():
    n, d = 15, 3
    assert len(GROUP) == 72
    orbits = all_orbits(n)
    expo = {o: lemma1_exponent(o, n) for o in orbits}
    free = [o for o in orbits if expo[o] is None]
    print(f"n={n}: relabelling group order {len(GROUP)}; orbits {len(orbits)}; Lemma-1 fixed {len(orbits)-len(free)}; free {len(free)}")
    assert (len(orbits), len(free)) == (448, 71)

    ford = ordinary_forms()
    check_symmetric_function_identities(ford[2])
    a_ = abcd_mul(A_, D_)
    b_ = abcd_mul(B_, C_)
    p_ = abcd_add((1, apow(A_, 3)), (1, apow(D_, 3)))
    q_ = abcd_add((1, apow(B_, 3)), (1, apow(C_, 3)))
    L_ = abcd_add((1, apow(A_, 6)), (1, apow(D_, 6)))
    H_ = abcd_add((1, apow(B_, 6)), (1, apow(C_, 6)))
    U = {
        0: {(0, 0, 0, 0): Fraction(1)},
        2: abcd_add((1, a_), (1, b_)),
        4: abcd_add((1, abcd_mul(a_, a_)), (4, abcd_mul(a_, b_)), (1, abcd_mul(b_, b_))),
        5: abcd_add((1, abcd_mul(p_, abcd_add((1, a_), (4, b_)))), (-1, abcd_mul(q_, abcd_add((1, b_), (4, a_))))),
    }
    # (polynomial, m, vector, positive scale):  scale * polynomial == contraction(m, vector)
    vec = {
        "U0": (U[0], 0, u(0, 0), 1),
        "U2": (U[2], 2, u(2, 1), 2),
        "U4": (U[4], 4, u(4, 2), 6),
        "U5": (U[5], 5, vcomb((1, u(5, 1)), (-1, u(5, 4))), 5),
        "p+q": (abcd_add((1, p_), (1, q_)), 3, vcomb((1, u(3, 0)), (1, u(3, 3))), 1),
        "p-q": (abcd_add((1, p_), (-1, q_)), 3, vcomb((1, u(3, 0)), (-1, u(3, 3))), 1),
        "L-H": (abcd_add((1, L_), (-1, H_)), 6, vcomb((1, u(6, 0)), (-1, u(6, 6))), 1),
        "L8": (abcd_add((1, abcd_mul(L_, abcd_add((1, a_), (7, b_)))), (-1, abcd_mul(H_, abcd_add((1, b_), (7, a_))))),
               8, vcomb((1, u(8, 1)), (-1, u(8, 7))), 8),
    }
    for key, (poly, m, v, sc) in vec.items():
        assert abcd_add((sc, poly)) == contraction(m, v), key
    print("App. B: every auxiliary polynomial equals (contraction of M^m with stated real vector)/(1,2,6,5,1,1,1,8)")
    alpha = {0: 46320, 2: 556192, 4: 4132128, 5: 6506500}
    beta = {0: 1022336, 2: 14728896, 4: 62462400, 5: 76636560}
    O_terms = []
    for m in (0, 2, 4, 5):
        O_terms.append((alpha[m], 1, 14 - m, 0, f"U{m}"))
        O_terms.append((beta[m], 0, 13 - m, 1, f"U{m}"))
    O_terms += [(755664, 0, 12, 0, "p+q"), (26970944, 0, 10, 1, "p-q"),
                (25309284, 0, 9, 0, "L-H"), (40401504, 0, 7, 0, "L8")]
    assert len(O_terms) == 12
    for sc, a, b, c, key in O_terms:
        assert sc > 0 and a + b + 2 * c + vec[key][1] == n

    fprim = primed_forms(d)
    T_vec = {
        "A10(AD+11BC)": (abcd_mul(apow(A_, 10), abcd_add((1, a_), (11, b_))), 12, u(12, 1), 12),
        "A12": (apow(A_, 12), 12, u(12, 0), 1),
        "A13": (apow(A_, 13), 13, u(13, 0), 1),
        "A14": (apow(A_, 14), 14, u(14, 0), 1),
    }
    for key, (poly, m, v, sc) in T_vec.items():
        assert abcd_add((sc, poly)) == contraction(m, v), key
    T_terms = [(243 * 49868, 0, 3, 0, "A10(AD+11BC)"), (243 * 36361, 0, 1, 1, "A12"),
               (243 * 5509, 0, 2, 0, "A13"), (243 * 2010, 1, 0, 0, "A14")]
    for sc, a, b, c, key in T_terms:
        assert sc > 0 and a + b + 2 * c + T_vec[key][1] == n
    print("App. B: T = 243 A'^10[...] is a positive combination of 4 transposed contractions")

    results = {}
    for label, terms, forms, vecs in [("O", O_terms, ford, vec), ("T", T_terms, fprim, T_vec)]:
        coef = defaultdict(Fraction)
        im_total = defaultdict(int)
        for sc, a, b, c, key in terms:
            re, im = expand_term(Fraction(sc), a, b, c, vecs[key][0], forms)
            for o, x in re.items():
                coef[o] += x
            for o, y in im.items():
                im_total[o] += sc * y
        assert all(v == 0 for v in im_total.values()), "imaginary parts do not cancel on orbits"
        const = sum(coef[o] * Fraction(d) ** (n - expo[o]) for o in orbits if expo[o] is not None)
        freec = {o: coef[o] for o in free if coef[o] != 0}
        results[label] = (const, freec)
        print(f"{label}: 3^15 * constant part C_{label} = {const}; nonzero free coefficients: {len(freec)}")
    CO, fO = results["O"]
    CT, fT = results["T"]
    assert CO == -162437100831360 and CT == 162421843199616
    assert set(fO) == set(fT) and all(fO[o] == -fT[o] for o in fO) and len(fO) == 34
    used_k = sorted({n - max(img[IDX['e']] + img[IDX['s']] for img in images(o)) for o in fO})
    total = Fraction(CO + CT, d ** n)
    print(f"free coefficients of O and T are exact negatives (34 orbits, all with min k = {used_k})")
    print(f"L(O+T) = (C_O + C_T)/3^15 = {total}")
    assert total == Fraction(-775168, 729)
    print("free orbit -> coefficient in 3^15 L(O):")
    for o in sorted(fO):
        print("  ", o, fO[o])
    print("AME(15,3) CERTIFICATE REPRODUCED EXACTLY: L(O+T) = -775168/729 < 0")


if __name__ == "__main__":
    main()
