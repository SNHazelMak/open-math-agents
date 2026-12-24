"""Exact affine-dimension check for the two eight-ququart positivity families."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from zipfile import ZipFile


def orbit(h):
    return tuple(sorted((tuple(sorted(h[:3])), tuple(sorted(h[3:]))),
                        key=lambda a: (sum(a), a)))


def fixed(pair):
    a, b = pair
    if a[-1] + b[-1] < 4:
        return None
    return 4 ** max(2 * a[-1] - sum(a), 2 * b[-1] - sum(b))


orbits = sorted({orbit(tuple(word.count(i) for i in range(6)))
                 for word in combinations_with_replacement(range(6), 8)},
                key=lambda pair: (sum(pair[0]), pair))
free = [p for p in orbits if fixed(p) is None]
assert len(orbits) == 57 and len(free) == 3
print("Orbits:", len(orbits), "free:", free)
archive = Path(__file__).resolve().parents[1] / "ame15-3-v2-verification.zip"
with ZipFile(archive) as z:
    scale, *nums = map(int, z.read("scan/c8_4.trial").split())
assert scale > 0 and len(nums) == 3
points = [tuple(x + (i == j) for i, x in enumerate(nums)) for j in (-1, 0, 1, 2)]
for p in points:
    print("Point (scaled F):", *(Fraction(x, scale) for x in p))


# Polynomials keyed by six letter counts and an exponent of omega modulo 3.
def add(*terms):
    out = Counter()
    for term in terms:
        out.update(term)
    return {k: v for k, v in out.items() if v}


def mul(form, poly, sign=1):
    out = Counter()
    for i, (coeff, phase) in enumerate(form):
        if coeff:
            for h, value in poly.items():
                key = h[:i] + (h[i] + 1,) + h[i + 1:6] + ((h[6] + phase) % 3,)
                out[key] += sign * coeff * value
    return out


def family(pt):
    if pt:
        forms = [[(x, 0) for x in row] for row in (
            (5, -1, -1, 5, -1, -1), (3, 1, 1, -3, -1, -1),
            (0, 1, 1, 0, 1, 1), (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1), (0, -1, -1, 0, 1, 1))]
    else:
        forms = [[(1, 0)] * 6, [(1, 0)] * 3 + [(-1, 0)] * 3]
        for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
            forms.append([(int(i ^ j == k // 3), (1 - 2 * i) * (k % 3))
                          for k in range(6)])
    X, Y, A, B, C, D = forms

    @cache
    def matrix(a, b, c, m, i, j):
        if not (0 <= i <= m and 0 <= j <= m):
            return {}
        if a:
            return add(mul(X, matrix(a - 1, b, c, m, i, j)))
        if b:
            return add(mul(Y, matrix(0, b - 1, c, m, i, j)))
        if c:
            p = matrix(0, 0, c - 1, m, i, j)
            return add(mul(A, mul(D, p)), mul(B, mul(C, p), -1))
        if m:
            return add(*(mul(form, matrix(0, 0, 0, m - 1, i - k // 2, j - k % 2))
                         for k, form in enumerate((A, B, C, D))))
        return {(0,) * 7: 1}

    def entry(a, b, c, m, v, w):
        totals = [[0] * 3 for _ in range(4)]
        for i, s in v.items():
            for j, t in w.items():
                for h, coeff in matrix(a, b, c, m, i, j).items():
                    p = orbit(h[:6])
                    x = fixed(p)
                    for acc, point in zip(totals, points):
                        value = scale * x if x is not None else point[free.index(p)]
                        acc[h[-1]] += coeff * s * t * value
        assert all(y == z for _, y, z in totals)
        return [x - y for x, y, _ in totals]

    blocks, dims = 0, 0
    ranks = [0] * 4
    for c in range(5):
        for b in range(9 - 2 * c):
            for m in range(9 - 2 * c - b):
                a = 8 - b - 2 * c - m
                sign = (-1) ** (b + c)
                if pt:
                    basis = [{j: 1} for j in range(m + 1) if (j + b + c) % 2 == 0]
                else:
                    basis = [{j: 1, m - j: sign} for j in range(m // 2 + 1)
                             if (m - 2 * j) % 3 == 0 and (2 * j != m or sign == 1)]
                if not basis:
                    continue
                blocks += 1
                dims += len(basis)
                table = [[entry(a, b, c, m, v, w) for w in basis] for v in basis]
                idx = range(len(basis))
                assert all(table[i][j] == table[j][i] for i in idx for j in idx)
                for k in range(4):
                    rank = 0
                    for size in range(1, len(basis) + 1):
                        for subset in combinations(idx, size):
                            det = determinant([[table[i][j][k] for j in subset] for i in subset])
                            assert det >= 0, (pt, a, b, c, m, k, subset, det)
                            if det:
                                rank = size
                    ranks[k] += rank
    print("Transposed" if pt else "Ordinary", "blocks:", blocks,
          "sum of orders:", dims, "sum of ranks:", ranks)
    matrix.cache_clear()


def determinant(rows):
    if not rows:
        return 1
    return sum((-1) ** j * x * determinant([r[:j] + r[j + 1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


family(False)
family(True)
print("All principal minors nonnegative at four affinely independent points.")
