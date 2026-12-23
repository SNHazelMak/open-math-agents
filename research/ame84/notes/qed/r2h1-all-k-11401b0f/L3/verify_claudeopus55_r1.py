"""Independent exact controls for the graph and three-class LP certificates."""
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from operator import xor

import sympy as sp


G = (
    (0, 3, 2, 2, 2, 1, 0, 0),
    (3, 0, 3, 0, 3, 2, 3, 2),
    (2, 3, 0, 2, 3, 2, 2, 2),
    (2, 0, 2, 0, 2, 3, 1, 3),
    (2, 3, 3, 2, 0, 2, 3, 1),
    (1, 2, 2, 3, 2, 0, 3, 2),
    (0, 3, 2, 1, 3, 3, 0, 0),
    (0, 2, 2, 3, 1, 2, 0, 0),
)

POINT = {
    (8, 0, 0): 1, (0, 0, 8): 6561, (0, 1, 7): 13104, (0, 2, 6): 11394,
    (0, 3, 5): 5664, (0, 4, 4): 2238, (0, 6, 2): 114, (1, 0, 7): 4392,
    (1, 1, 6): 7932, (1, 2, 5): 5920, (1, 3, 4): 1464, (1, 4, 3): 1248,
    (1, 5, 2): 20, (1, 6, 1): 24, (2, 0, 6): 1086, (2, 1, 5): 1552,
    (2, 2, 4): 1968, (2, 4, 2): 14, (3, 0, 5): 472, (3, 2, 3): 264,
    (3, 3, 2): 104,
}


def gf4_product(factors):
    if 0 in factors:
        return 0
    log = {1: 0, 2: 1, 3: 2}
    return (1, 2, 3)[sum(log[f] for f in factors) % 3]


def check_graph():
    sites = set(range(8))
    failures = []
    for rows in combinations(sorted(sites), 4):
        cols = tuple(sorted(sites.difference(rows)))
        # Leibniz determinant: the sign is always +1 in characteristic two.
        det = reduce(xor, (gf4_product([G[i][j] for i, j in zip(rows, p)])
                           for p in permutations(cols)))
        if det == 0:
            failures.append(rows)
    assert failures == [(0, 1, 3, 5), (2, 4, 6, 7)]
    print("Fixed graph, independent F4 determinants: 68/70 pass; failures:", failures)


def commute(e, f):
    return (-1) ** sum(a != b and a != "I" and b != "I" for a, b in zip(e, f))


def check_point():
    paulis = list(product("IZXY", repeat=2))
    diag = set(product("IZ", repeat=2))
    coarse = [{"II"}, {"IZ", "ZI", "ZZ"}, {"".join(p) for p in paulis if p not in diag}]
    e_groups = [sorted(group) for group in coarse]
    x, y, w = sp.symbols("x y w")
    linear = [
        sum(t * sum(commute(e, f) for e in e_group) for t, e_group in zip((x, y, w), e_groups))
        for f_group in e_groups for f in f_group
    ]
    assert linear == [x + 3*y + 12*w] + [x + 3*y - 4*w]*3 + [x - y]*12
    assert POINT[(8, 0, 0)] == 1
    for (i, j, k), value in POINT.items():
        assert i + j + k == 8 and (i == 8 or (i <= 3 and k > 0))
        assert 0 < value <= comb(8, i) * comb(8-i, j) * 3**j * 12**k

    def poly(a, b, c):
        return sum(v * a**i * b**j * c**k for (i, j, k), v in POINT.items())

    assert sp.Poly(poly(linear[0], linear[1], linear[-1]) - 4**8 * poly(x, y, w), x, y, w).is_zero
    assert sp.Poly(sum(v * w**k for (_, _, k), v in POINT.items()) - (1+3*w)**8, w).is_zero
    print("Printed rational point: exact purity, bounds, uniformity, flatness, and Parseval pass.")

    def site_class(p):
        a, b = sorted(("IZN".index(c if c in "IZ" else "N") for c in p))
        return a, b

    six = sorted({site_class(p) for p in paulis})
    variables = sp.symbols("s:6")

    def average(per_f):
        return [sum(per_f[tuple(f)] for f in group) / len(group) for group in e_groups]

    coord = {f: variables[six.index(site_class(f))] for f in paulis}
    fourier = {f: sum(coord[e] * commute(e, f) for e in paulis) for f in paulis}
    signed = {f: (-1) ** (2-f.count("I")) * v for f, v in fourier.items()}
    refined = sp.Poly(poly(*average(coord)), *variables)
    transformed = sp.Poly(poly(*average(fourier)), *variables)
    shadow = sp.Poly(poly(*average(signed)), *variables)
    assert transformed == 4**8 * refined
    for polynomial in (refined, transformed, shadow):
        assert all(v.is_Rational for v in polynomial.coeffs())
    assert all(v >= 0 for v in shadow.coeffs())
    print("Exact lift to six classes: purity holds and all shadow coefficients are nonnegative.")
    print("Shadow nonzero coefficients:", len(shadow.terms()), "; minimum:", min(shadow.coeffs()))


if __name__ == "__main__":
    check_graph()
    check_point()
