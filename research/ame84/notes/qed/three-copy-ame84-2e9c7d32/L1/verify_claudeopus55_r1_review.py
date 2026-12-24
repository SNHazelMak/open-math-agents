"""Independent exact audit: expand only the archived data and check cut bijections."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from zipfile import ZipFile


# Encode a monomial by six base-16 digits, little-endian, and use coefficient
# triples for 1, omega, omega^2. Degree <=15 ensures no carries between digits.
ONE = {(0, 0): 1}
LETTERS = tuple(1 << (4 * i) for i in range(6))


def lin(row, phases=(0,) * 6):
    return {(t, j): x for t, x, j in zip(LETTERS, row, phases) if x}


def add(*summands):
    out = defaultdict(int)
    for s, poly in summands:
        for key, value in poly.items():
            out[key] += s * value
    return {key: value for key, value in out.items() if value}


def mul(p, q):
    out = defaultdict(int)
    for (x, u), a in p.items():
        for (y, v), b in q.items():
            out[x + y, (u + v) % 3] += a * b
    return {key: value for key, value in out.items() if value}


ORD = (
    lin((1,) * 6), lin((1, 1, 1, -1, -1, -1)),
    (lin((1, 1, 1, 0, 0, 0), (0, 1, 2, 0, 0, 0)),
     lin((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 2)),
     lin((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 2, 1)),
     lin((1, 1, 1, 0, 0, 0), (0, 2, 1, 0, 0, 0))),
)
PRIMED = (
    lin((4, -1, -1, 4, -1, -1)), lin((2, 1, 1, -2, -1, -1)),
    tuple(map(lin, [(0, 1, 1, 0, 1, 1), (0, -1, 1, 0, 1, -1),
                    (0, 1, -1, 0, 1, -1), (0, -1, -1, 0, 1, 1)])),
)


@cache
def contraction(primed, m, l, r):
    if not (0 <= l <= m and 0 <= r <= m):
        return {}
    if m == 0:
        return ONE
    local = (PRIMED if primed else ORD)[2]
    return add(*((1, mul(local[2*i+j], contraction(primed, m-1, l-i, r-j)))
                 for i, j in product(range(2), repeat=2)))


def witness_row(primed, a, b, c, m, weights, coords):
    assert a + b + 2*c + m == 15
    assert len(weights) == len(coords)
    if primed:
        assert weights == list(range((b+c) % 2, m+1, 2))
    else:
        assert all(0 <= j <= m//2 and (m-2*j) % 3 == 0 for j in weights)
    v = defaultdict(int)
    for j, w in zip(weights, coords):
        assert type(w) is int
        if not primed and 2*j == m:
            assert (b+c) % 2 == 0
        v[j] += w
        if not primed and 2*j != m:
            v[m-j] += (-1)**(b+c) * w
    v = {j: w for j, w in v.items() if w}
    assert v
    poly = add(*((u*w, contraction(primed, m, l, r))
                 for l, u in v.items() for r, w in v.items()))
    X, Y, (A, B, C, D) = PRIMED if primed else ORD
    determinant = add((1, mul(A, D)), (-1, mul(B, C)))
    for factor in [X]*a + [Y]*b + [determinant]*c:
        poly = mul(poly, factor)
    return poly


def orbit(t):
    return tuple(sorted((tuple(sorted(t[:3])), tuple(sorted(t[3:])))))


@cache
def fixed_exponent(o):
    n = 15
    exps = set()
    for left, right in (o, o[::-1]):
        for z, w in product(left, right):
            k = n-z-w
            if k <= 7:
                h = sum(left)-z+w
                exps.add(k + min(h, n-h))
    assert len(exps) <= 1
    return next(iter(exps), None)


def certificate():
    path = Path(__file__).resolve().parent.parent / "ame15-3-v2-verification.zip"
    with ZipFile(path) as archive:
        witness = json.loads(archive.read("witness15.json"))
    orbits = set()
    for bars in combinations(range(20), 5):
        split = (-1, *bars, 20)
        orbits.add(orbit(tuple(b-a-1 for a, b in zip(split, split[1:]))))
    assert len(orbits) == 448
    free = {o for o in orbits if fixed_exponent(o) is None}
    assert len(free) == 71
    parts = []
    for primed in (False, True):
        selected = [row for row in witness if row[0] is primed]
        assert len(selected) == (4 if primed else 12)
        coeff = defaultdict(int)
        for _, *row, wt in selected:
            assert type(wt) is int and wt > 0
            for (t, phase), x in witness_row(primed, *row).items():
                counts = tuple((t >> (4*i)) & 15 for i in range(6))
                assert sum(counts) == 15
                coeff[orbit(counts)] += wt*x*(2 if phase == 0 else -1)
        assert coeff.keys() <= orbits
        parts.append(coeff)
    O, T = parts
    assert sum(bool(O[o]) for o in free) == 34
    assert all(O[o]+T[o] == 0 for o in free)
    assert {15-o[0][-1]-o[1][-1] for o in free if O[o]} == {8}
    totals = [Fraction(sum(P[o]*3**(15-fixed_exponent(o))
                           for o in orbits-free), 2) for P in parts]
    assert totals == [-162437100831360, 162421843199616]
    contradiction = sum(totals)/3**15
    assert contradiction == Fraction(-775168, 729)
    print(f"Archival vectors expanded directly: {len(orbits)} orbits, {len(free)} free, 34 cancel")
    print("3^15 fixed parts:", *(str(x) for x in totals), "; exact sum:", contradiction)


def controls():
    gf4_table = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    code3 = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
    code4 = [(a, b, c, a^b^c, a^gf4_table[2][b]^gf4_table[3][c],
              a^gf4_table[3][b]^gf4_table[2][c]) for a, b, c in product(range(4), repeat=3)]
    for q, k, words in ((3, 2, code3), (4, 3, code4)):
        cuts = list(combinations(range(2*k), k))
        for cut in cuts:
            assert len({tuple(word[j] for j in cut) for word in words}) == q**k
        print(f"AME({2*k},{q}): direct bijectivity on all {len(cuts)} balanced projections")
    graph = [
        [0, 4, 0, 0, 4, 1, 4, 4], [4, 0, 1, 4, 1, 3, 3, 0], [0, 1, 0, 1, 2, 4, 1, 4],
        [0, 4, 1, 0, 2, 2, 1, 0], [4, 1, 2, 2, 0, 1, 3, 2], [1, 3, 4, 2, 1, 0, 2, 2],
        [4, 3, 1, 1, 3, 2, 0, 0], [4, 0, 4, 0, 2, 2, 0, 0],
    ]
    assert all(graph[i][j] == graph[j][i] for i, j in product(range(8), repeat=2))
    assert all(graph[i][i] == 0 for i in range(8))
    for S in combinations(range(8), 4):
        Sc = [j for j in range(8) if j not in S]
        outputs = {tuple(sum(graph[i][j]*a for i, a in zip(S, x)) % 5 for j in Sc)
                   for x in product(range(5), repeat=4)}
        assert len(outputs) == 5**4
    print("AME(8,5): direct bijectivity of all 70 cut character maps over F_5")


if __name__ == "__main__":
    assert __debug__
    certificate()
    controls()
