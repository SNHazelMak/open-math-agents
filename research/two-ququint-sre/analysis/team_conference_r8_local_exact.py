"""Verify the frozen local 2|2 PPT witness without NumPy, SDP data, or a solver."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path

P = range(25)
B = 25**4
COORD = list(product(range(5), repeat=2))
G = [tuple(5 * ((c*k+e) % 5) + (s*x+b*k+a) % 5 for k, x in COORD)
     for c, s in product(range(1, 5), repeat=2)
     for b, e, a in product(range(5), repeat=3)]
assert len(set(G)) == 2000


def encode(i):
    n = 0
    for x in i:
        n = 25*n+x
    return n


def decode(n):
    return tuple(n // 25**k % 25 for k in (3, 2, 1, 0))


def move(g, i):
    return tuple(sorted(g[x] for x in i))


def character(i):
    pairs = [COORD[x] for x in i]
    return (*(sum(k == j for k, x in pairs) for j in range(5)),
            sum(x for k, x in pairs) % 5,
            sum(x*x for k, x in pairs) % 5,
            sum(k*x for k, x in pairs) % 5)


def difference(a, b):
    return (*(a[i]-b[i] for i in range(5)), *((a[i]-b[i]) % 5 for i in range(5, 8)))


def group_rows(rows, label):
    out = defaultdict(list)
    for row in rows:
        out[label(row)].append(row)
    return out


def make_moments(yblocks):
    path = Path(__file__).with_name("team_analytic_r8_zeroface_witness.txt")
    witness = [(int(k), Fraction(v)) for k, v in (s.split() for s in path.read_text().splitlines())]
    den = lcm(*(v.denominator for _, v in witness))
    moments = {}
    indices = {}
    for v, (key, value) in enumerate(witness):
        i, j = map(decode, divmod(key, B))
        orbit = set()
        for g in G:
            a, b = move(g, i), move(g, j)
            assert character(a) == character(b)
            orbit.update(((a, b), (b, a)))
        assert key == min(B*encode(a)+encode(b) for a, b in orbit)
        assert not moments.keys() & orbit
        numerator = value * den
        assert numerator.denominator == 1
        moments.update(dict.fromkeys(orbit, numerator.numerator))
        indices.update(dict.fromkeys(orbit, v))
    assert len(moments) == sum(len(rows)**2 for rows in yblocks.values()) == 67625
    assert len(witness) == 55
    return moments, den, indices


def add_shift(i, u):
    k, x = COORD[i]
    return 5*k + (x+u) % 5


def objective(moments, den):
    n4 = sum(moments[a, a] for a in map(tuple, map(sorted, product(P, repeat=4))))
    n2f2 = 0
    f4 = 0
    for i, j, k, u in product(P, P, P, range(5)):
        a = tuple(sorted((i, j, k, add_shift(k, u))))
        n2f2 += 25*moments[a, a]
        r, s = ((COORD[i][z]+COORD[j][z]-COORD[k][z]) % 5 for z in range(2))
        l = 5*r+s
        a = tuple(sorted((i, j, add_shift(k, u), add_shift(l, u))))
        b = tuple(sorted((add_shift(i, u), add_shift(j, u), k, l)))
        f4 += 25*moments.get((a, b), 0)
    value = Fraction(676*f4 - 52*n2f2 - 500*n4, 676*den)
    assert n4 == den and value == 0
    print(f"normalization={Fraction(n4, den)}, objective={value}, exact integer character sums")


def psd_rank(A):
    """Check PSD by fraction-free Schur complements, returning the rank."""
    assert A == list(map(list, zip(*A)))
    last = 1
    rank = 0
    n = len(A)
    for k in range(n):
        p = A[k][k]
        assert p >= 0
        if not p:
            assert not any(A[k][k+1:])
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                value, remainder = divmod(p*A[i][j] - A[k][i]*A[k][j], last)
                assert remainder == 0
                A[i][j] = value
        rank += 1
        last = p
    return rank


def verify_blocks(blocks, image_labels, entry, representatives=None):
    remaining = set(blocks)
    tested = 0
    kernels = []
    while remaining:
        label = min(remaining)
        rows = blocks[label]
        orbit = set(image_labels(rows[0]))
        assert label in orbit and orbit <= remaining
        assert all(len(rows) == len(blocks[k]) for k in orbit)
        remaining.difference_update(orbit)
        if representatives is not None:
            representatives[label] = rows
        rank = psd_rank([[entry(i, j) for j in rows] for i in rows])
        if rank != len(rows):
            kernels.append((len(rows), len(rows)-rank))
        tested += 1
    print(f"full blocks={len(blocks)}, checked orbits={tested}, kernels={sorted(kernels)}")
    return tested, sorted(kernels)


def kernel_equations(indices, representatives, label, moment_key):
    def pairs(i, j):
        return (i, j) if i <= j else (j, i)

    rows = set()
    for u, v, w in product(range(5), repeat=3):
        if not (u or v or w):
            continue
        coeff = defaultdict(lambda: [0]*5)
        for i, j in product(P, repeat=2):
            a, b = pairs(i, add_shift(j, u)), pairs(add_shift(i, u), j)
            k, x = COORD[i]
            l, y = COORD[j]
            coeff[a, b][(v*(k-l)+w*(x-y)) % 5] += 26
            c = pairs(i, j)
            coeff[c, c][0] -= 1
        grouped = defaultdict(list)
        for pair, c in coeff.items():
            powers = tuple(x-c[4] for x in c[:4])
            if any(powers):
                grouped[label(pair)].append((pair, powers))
        for ch in grouped.keys() & representatives.keys():
            for ab in representatives[ch]:
                equations = [[0]*55 for _ in range(4)]
                for cd, powers in grouped[ch]:
                    index = indices[moment_key(ab, cd)]
                    for e, a in zip(equations, powers):
                        e[index] += a
                for e in equations:
                    if any(e):
                        d = gcd(*e)
                        if next(x for x in e if x) < 0:
                            d = -d
                        rows.add(tuple(x//d for x in e))

    pivots = {}
    for row in sorted(rows):
        v = list(map(Fraction, row))
        for i, p in pivots.items():
            if v[i]:
                v = [a-v[i]*b for a, b in zip(v, p)]
        if any(v):
            j = next(i for i, a in enumerate(v) if a)
            pivots[j] = [a/v[j] for a in v]
    print(f"exact zero-face equations={len(rows)}, rank={len(pivots)}")
    assert len(rows) == 22 and len(pivots) == 14


def run():
    yblocks = group_rows(combinations_with_replacement(P, 4), character)
    moments, den, indices = make_moments(yblocks)
    objective(moments, den)
    assert verify_blocks(yblocks, lambda i: (character(move(g, i)) for g in G),
                         lambda i, j: moments[i, j]) == (18, [])
    m2 = list(combinations_with_replacement(P, 2))
    ch2 = {i: character(i) for i in m2}
    def label(ab):
        return difference(*(ch2[i] for i in ab))

    gblocks = group_rows(product(m2, repeat=2), label)

    def image_labels(ab):
        a, b = ab
        for g in G:
            x, y = ch2[move(g, a)], ch2[move(g, b)]
            yield difference(x, y)
            yield difference(y, x)

    def moment_key(ab, cd):
        a, b = ab
        c, d = cd
        return tuple(sorted(a+d)), tuple(sorted(b+c))

    reps = {}
    assert verify_blocks(gblocks, image_labels, lambda a, b: moments[moment_key(a, b)], reps) == (
        23, [(25, 1), (50, 2), (50, 2), (325, 12)])
    kernel_equations(indices, reps, label, moment_key)
    print("Frozen witness is feasible for the full 2|2 PPT relaxation at value zero.")


if __name__ == "__main__":
    run()
