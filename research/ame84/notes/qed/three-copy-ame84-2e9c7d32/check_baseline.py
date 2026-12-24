"""Independent exact Appendix A/B check; the arXiv ZIP is read only as data."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "ame15-3-v2-verification.zip"


def halves(n):
    for a, b, c in combinations_with_replacement(range(n + 1), 3):
        if a + b + c == n:
            yield (a, b, c)


def canonical(h):
    blocks = [tuple(sorted(h[:3])), tuple(sorted(h[3:]))]
    blocks.sort(key=lambda t: (sum(t), t))
    return blocks[0] + blocks[1]


def orbits(n):
    return [
        x + y
        for k in range(n // 2 + 1)
        for x in halves(k)
        for y in halves(n - k)
        if x + y == canonical(x + y)
    ]


def fixed_exponent(n, h):
    x, y, z, u, v, w = h
    k = n - z - w
    swaps = x + y + w
    return k + min(swaps, n - swaps) if k <= n // 2 else None


def check_deletions(n, h):
    for even in h[:3]:
        for odd in h[3:]:
            k = n - even - odd
            if k <= n // 2:
                swaps = sum(h[:3]) - even + odd
                assert k + min(swaps, n - swaps) == fixed_exponent(n, h)


def forms(d, partial):
    if partial:
        rows = [
            (d + 1, -1, -1, d + 1, -1, -1),
            (d - 1, 1, 1, 1 - d, -1, -1),
            (0, 1, 1, 0, 1, 1),
            (0, -1, 1, 0, 1, -1),
            (0, 1, -1, 0, 1, -1),
            (0, -1, -1, 0, 1, 1),
        ]
        return [tuple((j, c, 0) for j, c in enumerate(row) if c) for row in rows]
    return [
        tuple((j, 1, 0) for j in range(6)),
        tuple((j, 1 if j < 3 else -1, 0) for j in range(6)),
        *((tuple((j, 1, j % 3) for j in js) if positive else
           tuple((j, 1, -j % 3) for j in js))
          for js, positive in [(range(3), True), (range(3, 6), True),
                               (range(3, 6), False), (range(3), False)]),
    ]


def raw(a, b, c, m, vi, vj):
    """Count pairs of binary strings by row weight, column weight and overlap."""
    out = Counter()
    for i, wi in vi.items():
        for j, wj in vj.items():
            for h in range(max(0, i + j - m), min(i, j) + 1):
                count = wi * wj * comb(m, j) * comb(j, h) * comb(m - j, i - h)
                for l in range(c + 1):
                    out[a, b, m - i - j + h + c - l, j - h + l, i - h + l, h + c - l] += (
                        (-1) ** l * comb(c, l) * count
                    )
    return out


def expand_degree(n, d, partial):
    linear = forms(d, partial)
    base = n + 1
    units = [base**j for j in range(6)]

    @lru_cache(maxsize=None)
    def orbit(packed):
        return canonical(tuple(packed // u % base for u in units))

    @lru_cache(maxsize=None)
    def doubled(mon):
        poly = {(0, 0): 1}
        # Track the power of the cubic root and finally take twice the real part.
        for exp, terms in zip(mon, linear):
            for _ in range(exp):
                nxt = Counter()
                for (packed, phase), x in poly.items():
                    if x:
                        for j, c, q in terms:
                            nxt[packed + units[j], (phase + q) % 3] += x * c
                poly = nxt
        out = Counter()
        for (packed, phase), x in poly.items():
            if x:
                out[orbit(packed)] += x * (2 if phase == 0 else -1)
        return {key: x for key, x in out.items() if x}

    def expand(terms):
        out = Counter()
        for mon, value in terms.items():
            if value:
                for key, x in doubled(mon).items():
                    out[key] += x * value
        return {key: x for key, x in out.items() if x}

    return expand


def control15(data):
    n, d = 15, 3
    grouped = [Counter(), Counter()]
    counts = [0, 0]
    families = [expand_degree(n, d, pt) for pt in [False, True]]
    for pt, a, b, c, m, js, ws, w in json.loads(data):
        assert type(pt) is bool and min(a, b, c, m) >= 0 and w > 0
        counts[pt] += 1
        assert a + b + 2 * c + m == n
        assert len(js) == len(ws) == len(set(js))
        v = dict(zip(js, ws))
        for j in js:
            assert 0 <= j <= m
            if not pt:
                assert 2 * j <= m and (m - 2 * j) % 3 == 0
                if 2 * j < m:
                    v[m - j] = (-1) ** (b + c) * v[j]
                else:
                    assert (b + c) % 2 == 0
            else:
                assert (j - b - c) % 2 == 0
        assert any(v.values())
        for h, x in families[pt](raw(a, b, c, m, v, v)).items():
            grouped[pt][h] += w * x
    indices = orbits(n)
    for h in indices:
        check_deletions(n, h)
    exps = {h: fixed_exponent(n, h) for h in indices}
    free = [h for h in indices if exps[h] is None]
    assert len(indices) == 448 and len(free) == 71
    assert all(grouped[0][h] == -grouped[1][h] for h in free)
    assert sum(bool(grouped[0][h]) for h in free) == 34
    doubled_constants = [
        sum(g[h] * d ** (n - e) for h, e in exps.items() if e is not None)
        for g in grouped
    ]
    assert all(x % 2 == 0 for x in doubled_constants)
    constants = [x // 2 for x in doubled_constants]
    assert constants == [-162437100831360, 162421843199616]
    value = Fraction(sum(constants), d**n)
    assert value == Fraction(-775168, 729)
    assert counts == [12, 4]
    print("(15,3) positivity rows: 12 ordinary + 4 transposed, 34 free coefficients cancel")
    print("scaled constants:", constants, "exact sum:", value)


def psd_rank(matrix):
    """Successive exact Schur complements, treating zero pivots separately."""
    a = [[Fraction(x) for x in row] for row in matrix]
    rank = 0
    for i in range(len(a)):
        pivot = a[i][i]
        assert pivot >= 0
        if pivot == 0:
            assert all(a[i][j] == 0 for j in range(i + 1, len(a)))
            continue
        rank += 1
        for j in range(i + 1, len(a)):
            for k in range(j, len(a)):
                a[j][k] -= a[i][j] * a[i][k] / pivot
    return rank


def check_trial(n, d, data):
    scale, *assigned = map(int, data.split())
    assert scale > 0
    values = {}
    free = []
    for h in orbits(n):
        check_deletions(n, h)
        e = fixed_exponent(n, h)
        if e is None:
            free.append(h)
        else:
            values[h] = scale * d ** (n - e)
    assert len(free) == len(assigned)
    values.update(zip(free, assigned))
    print(f"({n},{d}) orbits {len(values)}, fixed {len(values) - len(free)}, free {len(free)}")
    for h in free:
        print(f"  {h}: d^n L = {Fraction(values[h], scale)}")
    for partial in [False, True]:
        expand = expand_degree(n, d, partial)
        counts, dimensions, ranks = 0, 0, 0
        for m in range(n + 1):
            for c in range((n - m) // 2 + 1):
                for b in range(n - m - 2 * c + 1):
                    a = n - m - 2 * c - b
                    sign = (-1) ** (b + c)
                    if partial:
                        vs = [{j: 1} for j in range((b + c) % 2, m + 1, 2)]
                    else:
                        vs = []
                        for j in range(m // 2 + 1):
                            if (m - 2 * j) % 3 == 0 and (2 * j < m or sign == 1):
                                vs.append({j: 1, m - j: sign})
                    if not vs:
                        continue
                    mat = []
                    for vi in vs:
                        row = []
                        for vj in vs:
                            terms = expand(raw(a, b, c, m, vi, vj))
                            row.append(sum(x * values[h] for h, x in terms.items()))
                        mat.append(row)
                    assert all(mat[i][j] == mat[j][i] for i in range(len(vs)) for j in range(i))
                    ranks += psd_rank(mat)
                    counts += 1
                    dimensions += len(vs)
        print("  transposed" if partial else "  ordinary", counts, "blocks;",
              dimensions, "total dimension;", ranks, "total rank")


if __name__ == "__main__":
    n, d = 8, 4
    weights = [
        comb(n, k) * sum((-1) ** (k - j) * comb(k, j) * d ** max(0, 2 * j - n)
                           for j in range(k + 1))
        for k in range(n + 1)
    ]
    assert weights == [1, 0, 0, 0, 0, 840, 4620, 21000, 39075]
    print("(8,4) Pauli weight vector:", weights)
    with ZipFile(ARCHIVE) as z:
        control15(z.read("witness15.json"))
        for n in [6, 8]:
            check_trial(n, 4, z.read(f"scan/c{n}_4.trial"))
