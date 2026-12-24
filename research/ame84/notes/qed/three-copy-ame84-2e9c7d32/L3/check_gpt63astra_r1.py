"""Exact Appendix A audit for n=8, d=4. Standard library only; no solver."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
from zipfile import ZipFile

FREE = ((0, 0, 0, 2, 3, 3), (0, 1, 1, 2, 2, 2), (1, 1, 1, 1, 2, 2))
ZERO = (0,) * 6


@cache
def moment(h):
    """Coefficients of 4^8 L in (1,F1,F2,F3) for the literal histogram h."""
    left, right = sorted((sorted(h[:3]), sorted(h[3:])), key=lambda t: (sum(t), t))
    key = tuple(left + right)
    possible = set()
    for even, odd in product(left, right):
        if even + odd >= 4:
            swaps = sum(left) - even + odd
            possible.add(4 ** (even + odd - min(swaps, 8 - swaps)))
    if possible:
        assert len(possible) == 1 and key not in FREE
        return (possible.pop(), 0, 0, 0)
    return (0,) + tuple(int(j == FREE.index(key)) for j in range(3))


def local(partial):
    """Sparse coefficients (letter, signed integer, omega exponent)."""
    if partial:
        rows = (
            (5, -1, -1, 5, -1, -1),
            (3, 1, 1, -3, -1, -1),
            (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
            (0, -1, -1, 0, 1, 1),
        )
        return [[(g, x, 0) for g, x in enumerate(row) if x] for row in rows]
    rows = [[] for _ in range(6)]
    for g in range(6):
        flip, k = divmod(g, 3)
        rows[0].append((g, 1, 0))
        rows[1].append((g, (-1) ** flip, 0))
        for bit in (0, 1):
            rows[2 + 2 * bit + (bit ^ flip)].append((g, 1, (-1) ** bit * k % 3))
    return rows


def contractions(partial):
    rows = local(partial)

    @cache
    def evaluate(forms, h):
        # Each affine component uses the integer basis 1, omega; omega^2 = -1-omega.
        if not forms:
            assert sum(h) == 8
            return tuple((x, 0) for x in moment(h))
        out = [[0, 0] for _ in range(4)]
        for g, coeff, power in rows[forms[0]]:
            more = h[:g] + (h[g] + 1,) + h[g + 1:]
            for target, (u, v) in zip(out, evaluate(forms[1:], more)):
                if power == 1:
                    u, v = -v, u - v
                elif power == 2:
                    u, v = v - u, -u
                target[0] += coeff * u
                target[1] += coeff * v
        return tuple(map(tuple, out))

    @cache
    def singlets(c, forms):
        if not c:
            return evaluate(forms, ZERO)
        ad = singlets(c - 1, tuple(sorted(forms + (2, 5))))
        bc = singlets(c - 1, tuple(sorted(forms + (3, 4))))
        return tuple((x - u, y - v) for (x, y), (u, v) in zip(ad, bc))

    def entry(a, b, c, m, vi, vj):
        out = [[0, 0] for _ in range(4)]
        for x, y in product(vi, vj):
            forms = [0] * a + [1] * b
            for k in range(m):
                forms.append(2 + 2 * ((x >> k) & 1) + ((y >> k) & 1))
            for target, (u, v) in zip(out, singlets(c, tuple(sorted(forms)))):
                target[0] += vi[x] * vj[y] * u
                target[1] += vi[x] * vj[y] * v
        assert all(v == 0 for u, v in out)
        return tuple(u for u, v in out)

    return entry


def matrices(partial):
    entry = contractions(partial)
    for a in range(9):
        for b in range(9 - a):
            for c in range((8 - a - b) // 2 + 1):
                m = 8 - a - b - 2 * c
                vectors = []
                for j in range(m + 1):
                    if partial:
                        if (j + b + c) % 2:
                            continue
                    elif 2 * j > m or (m - 2 * j) % 3 or (2 * j == m and (b + c) % 2):
                        continue
                    v = {x: 1 for x in range(1 << m) if x.bit_count() == j}
                    if not partial and 2 * j < m:
                        v.update({x ^ ((1 << m) - 1): (-1) ** (b + c) for x in v})
                    vectors.append(v)
                if vectors:
                    mat = [[entry(a, b, c, m, u, v) for v in vectors] for u in vectors]
                    assert mat == list(map(list, zip(*mat)))
                    yield (a, b, c, m), mat


def specialize(matrix, point):
    return [[sum(x * y for x, y in zip(entry, point)) for entry in row] for row in matrix]


def minor(matrix, indices):
    total = 0
    for perm in permutations(indices):
        inversions = sum(i > j for i, j in combinations(perm, 2))
        total += (-1) ** inversions * prod(matrix[i][j] for i, j in zip(indices, perm))
    return total


def minors(matrix):
    for k in range(1, len(matrix) + 1):
        for indices in combinations(range(len(matrix)), k):
            yield k, minor(matrix, indices)


def square_type(matrix):
    """Verify an explicit sum of squares for the smaller-denominator point."""
    n = len(matrix)
    if not any(any(row) for row in matrix):
        return "zero"
    if n <= 2 and all(row[i] > sum(abs(x) for j, x in enumerate(row) if j != i)
                      for i, row in enumerate(matrix)):
        return "positive scalar" if n == 1 else "strict diagonal dominance"
    if n == 3 and all(sum(row) == 0 and all(x < 0 for j, x in enumerate(row) if j != i)
                      for i, row in enumerate(matrix)):
        return "triangle Laplacian"
    v = {2: (1, -1), 3: (1, -2, 1), 4: (1, -3, 3, -1),
         5: (1475, 15540, 13650, 2100, 3)}[n]
    scale = matrix[0][0] // v[0] ** 2
    assert scale > 0 and matrix == [[scale * x * y for y in v] for x in v]
    return f"outer product {n}"


def check(families, point, verbose):
    assert point[0] > 0
    print("F =", ", ".join(str(Fraction(n, point[0])) for n in point[1:]))
    for partial, blocks in enumerate(families):
        profile = Counter()
        signs = Counter()
        squares = Counter()
        print("TRANSPOSED" if partial else "ORDINARY")
        if verbose:
            print("(a,b,c,m) order rank factor upper_triangle_in_row_order")
        for label, block in blocks:
            mat = specialize(block, point)
            rank = 0
            for size, det in minors(mat):
                assert det >= 0, (label, size, det)
                signs[det > 0] += 1
                if det:
                    rank = size
            profile[len(mat), rank] += 1
            if verbose:
                squares[square_type(mat)] += 1
                upper = [x for i, row in enumerate(mat) for x in row[i:]]
                divisor = gcd(*upper) or 1
                print(label, len(mat), rank, divisor, [x // divisor for x in upper])
        totals = (len(blocks), sum(k * n for (k, r), n in profile.items()),
                  sum(r * n for (k, r), n in profile.items()))
        print("blocks, dimension, rank:", totals, "profile (order,rank):", dict(sorted(profile.items())))
        print("nonempty principal minors:", signs.total(), "positive:", signs[True], "zero:", signs[False])
        if verbose:
            print("explicit square types:", dict(sorted(squares.items())))
        assert totals == ((51, 54, 54), (83, 149, 82))[partial]


def nearby(families, trial):
    """Look at the grid cell containing the trial, starting at mesh one."""
    blocks = sorted((mat for family in families for label, mat in family), key=len)
    for denominator in range(1, 101):
        lower = [x * denominator // trial[0] for x in trial[1:]]
        for nums in product(*(range(x, x + 2) for x in lower)):
            point = (denominator, *nums)
            if all(det >= 0 for mat in blocks for _, det in minors(specialize(mat, point))):
                return point
    raise ValueError("No nearby feasible grid point found")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required; do not use -O")
    with ZipFile(Path(__file__).resolve().parents[1] / "ame15-3-v2-verification.zip") as z:
        trial = tuple(map(int, z.read("scan/c8_4.trial").split()))
    assert len(trial) == 4
    families = [list(matrices(p)) for p in (False, True)]
    print("Pandya scan/c8_4.trial:", trial)
    check(families, trial, False)
    simple = nearby(families, trial)
    assert simple == (5, 19, 13, 1)
    print("Nearby rational point (denominator then numerators):", simple)
    check(families, simple, True)
