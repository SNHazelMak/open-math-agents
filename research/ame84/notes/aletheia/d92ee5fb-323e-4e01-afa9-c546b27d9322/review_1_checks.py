"""Independent exact checks for the signed Pauli quotient and Cayley gauge."""

from collections import Counter
from itertools import combinations, product

import sympy as sp


ORDER = (0, 4, 2, 6, 1, 3, 7, 5)
NEXT = dict(zip(ORDER, (4, 2, 6, 0, 3, 7, 5, 1)))
FULL = frozenset(ORDER)
G = 0xAAAA


def cycles(cut):
    for _ in range(4):
        yield cut
        cut = frozenset(NEXT[i] for i in cut)


def orbit(cut):
    return min("".join(map(str, sorted(c))) for d in cycles(cut) for c in (d, FULL - d))


def rows_for(cut, rot):
    shifts = [2 * ORDER.index(i) for i in sorted(cut)]
    site = [[((j & 3) << s, (j >> 2) << s) for j in range(16)] for s in shifts]
    rows = set()
    stats = [0, 0, 0]
    for a, b, c, d in product(*site):
        x, z = a[0] | b[0] | c[0] | d[0], a[1] | b[1] | c[1] | d[1]
        if not (x | z) & 255 or not (x | z) >> 8:
            continue
        stats[0] += 1
        if (x & G).bit_count() & 1:
            continue
        stats[1] += 1
        signed = {}
        phase = 0
        vanish = False
        for _ in range(4):
            for zz in (z, z ^ G):
                if not (x | zz) & 255 or not (x | zz) >> 8:
                    vanish = True
                    break
                # Right multiplication of each local Pauli by Z: XZ=-iY, YZ=iX.
                k = phase + (2 * (x & z & G).bit_count() - (x & G).bit_count()) * (zz != z)
                label = zz << 16 | x
                if signed.setdefault(label, k % 4) != k % 4:
                    vanish = True
                    break
            if vanish:
                break
            phase += 2 * ((x & 0x8080).bit_count() % 2)
            x, z = rot[x], rot[z]
        if not vanish:
            stats[2] += 1
            rows.add(min(signed))
    return rows, stats


def census():
    table = sorted({orbit(frozenset(c)) for c in combinations(ORDER, 4)} - {"0246"})
    assert table == ["0123", "0124", "0126", "0127", "0134", "0135",
                     "0136", "0145", "0147", "0235", "0236", "0367"]
    permuted_bits = [2 * ORDER.index(NEXT[ORDER[j // 2]]) + j % 2 for j in range(16)]
    rot = [0]
    for j in permuted_bits:
        rot += [w | 1 << j for w in rot]
    sides = [frozenset(map(int, s)) for s in table]
    membership = {}
    totals = [0, 0, 0]
    for i, cut in enumerate(sides):
        for complement, side in enumerate((cut, FULL - cut)):
            rows, counts = rows_for(side, rot)
            for w in rows:
                membership[w] = membership.get(w, 0) | 1 << (2*i + complement)
            if not complement:
                totals = [a + b for a, b in zip(totals, counts)]
    counts = Counter(membership.values())
    sizes = set()
    for orientation in product(range(2), repeat=12):
        mask = sum(1 << (2*k + bit) for k, bit in enumerate(orientation))
        sizes.add(sum(n for hits, n in counts.items() if hits & mask))
    assert totals == [765900, 382956, 382732]
    assert len(membership) == 451012 and len(counts) == 40 and sizes == {299140}
    first = {"0134", "0367"}
    second = {"0136", "0145"}
    common = set(table) - first - second

    def relative(s):
        return orbit(frozenset(NEXT[i] if i % 2 == 0 else i for i in map(int, s)))

    assert {relative(s) for s in first} == second
    assert {relative(s) for s in common} == common
    print("Signed Pauli census: 299140 for every orientation; relative shift verified.")


def permutation(w):
    a, b, c, d = [(w >> (2*j)) & 3 for j in range(4)]
    return (d ^ 2) | a << 2 | b << 4 | c << 6


def partition(size, move):
    remaining = set(range(size))
    out = []
    while remaining:
        w = min(remaining)
        cycle = []
        while w in remaining:
            remaining.remove(w)
            cycle.append(w)
            w = move(w)
        assert w == cycle[0]
        out.append(cycle)
    return out


def gauge():
    rho = [permutation(w) for w in range(256)]
    orbits = partition(256, permutation)
    assert len(orbits) == 32 and {len(o) for o in orbits} == {8}
    for w in range(256):
        a, b, c, d = [(w >> (2*j)) & 3 for j in range(4)]
        # Reversal conjugates R to its inverse, checked directly on every word.
        image = rho[w]
        rev_image = sum(((image >> (2*j)) & 3) << (2*(3-j)) for j in range(4))
        assert rho[rev_image] == (d | c << 2 | b << 4 | a << 6)
    pair_orbits = partition(16, lambda w: ((w >> 2) ^ 2) | ((w & 3) << 2))
    assert pair_orbits[0][0] == 0 and pair_orbits[1][0] == 1
    pair_map = dict(zip(pair_orbits[0], pair_orbits[1])) | dict(zip(pair_orbits[1], pair_orbits[0]))
    exponent = {w: t for o in pair_orbits for t, w in enumerate(o)}

    def pair(w, start):
        return ((w >> (2*start)) & 3) | (((w >> (2*start + 4)) & 3) << 2)

    def monomial(w):
        u, v = pair(w, 0), pair(w, 1)
        a, b = pair_map.get(u, u), pair_map.get(v, v)
        word = (a & 3) | ((b & 3) << 2) | ((a >> 2) << 4) | ((b >> 2) << 6)
        return word, (exponent[u] + exponent[v]) % 4

    ref = list(map(monomial, range(256)))
    assert sorted(a for a, _ in ref) == list(range(256))
    for w, (a, k) in enumerate(ref):
        assert ref[rho[w]] == (rho[a], (k + 1) % 4)
    tile = {(pair(a, 0), pair(w, 0), pair(a, 1), pair(w, 1)): k for w, (a, k) in enumerate(ref)}
    rows = {(a, b) for a, b, _, _ in tile}
    cols = {(c, d) for _, _, c, d in tile}
    assert len(rows) == len(cols) == 16 and len(tile) == 256
    r0, c0 = min(rows), min(cols)
    assert all((tile[r + c] - tile[r + c0] - tile[r0 + c] + tile[r0 + c0]) % 4 == 0
               for r, c in product(rows, cols))

    def generator(i, j, x, z, shift):
        if i ^ j != x << shift:
            return 0, 0
        phase = ((x & z).bit_count() + 2 * (j & (z << shift)).bit_count()) % 4
        return ((1, 0), (0, 1), (-1, 0), (0, -1))[phase]

    def entry(i, j, x, z, left):
        if not x and not z:
            return int(i == j), 0
        ai, pi = ref[i] if left else (i, 0)
        aj, pj = ref[j] if left else (j, 0)
        vals = [generator(ai, aj, x, z, s) for s in (0, 2, 4, 6)]
        a, b = map(sum, zip(*vals))
        return ((a, b), (-b, a), (-a, -b), (b, -a))[(pj - pi) % 4]

    coords = []
    for a, b, d in product(range(32), range(32), range(8)):
        triple, dual = (a, b, d), (b, a, -d % 8)
        if triple <= dual:
            coords.extend((orbits[a][0], orbits[b][d], int(im), 1 if triple == dual else 2)
                          for im in range(1 if triple == dual else 2))
    assert len(coords) == 8192 and sum(m == 1 for _, _, _, m in coords) == 64
    gens = [(0, 0, False)] + [(x, z, left) for x, z in product(range(4), range(2))
                               if x or z for left in (False, True)]
    mat = [[m*entry(i, j, x, z, left)[im] for i, j, im, m in coords] for x, z, left in gens]
    pivots = [0, 1, 8, 9, 22, 23, 24, 38, 39, 42, 43, 130, 504, 512, 992]
    assert sum(bool(a) for row in mat for a in row) == 840
    assert sp.Matrix([[row[p] for p in pivots] for row in mat]).det() == 65536
    print("Reference covariance, reflection, rank-one cut and 15 independent gauge rows verified.")


def control():
    h = sp.Symbol("h", real=True)
    # Use a Gray-code orbit basis; R is a four-cycle, and the three
    # generators span I, R+R^-1, i(R^-1-R). The fourth Hermitian mode is R².
    r = (1, 3, 0, 2)
    t = (0, 1, 3, 2)
    U0 = sp.zeros(4)
    R = sp.zeros(4)
    for j in range(4):
        U0[r[j], j] = sp.I**t[j]
        R[r[j], j] = 1
    assert R * U0 == -sp.I * U0 * R
    W = U0 * ((1 - h*h)*sp.eye(4) + 2*sp.I*h*R**2)
    # Here the four sites are already in A0,A1,B0,B1 order.
    def flat(C):
        D = sorted(set(range(4)) - set(C))
        M = sp.zeros(4)
        for u, v in product(range(4), repeat=2):
            w = u | v << 2
            row = sum(((w >> bit) & 1) << j for j, bit in enumerate(C))
            col = sum(((w >> bit) & 1) << j for j, bit in enumerate(D))
            M[row, col] = W[u, v]
        op = (M*M.H - (1+h*h)**2*sp.eye(4)).applyfunc(sp.expand)
        return {sp.Poly(t, h, domain=sp.QQ).monic().as_expr()
                for a in op for t in a.as_real_imag() if t != 0}

    p, q = h**3-h, h**4-6*h*h+1
    assert flat((0, 2)) == {p} and flat((0, 3)) == {q}
    assert sp.expand((5*h**3-29*h)*p + (4-5*h*h)*q) == 4
    assert sp.Rational(256)*((1-sp.Rational(15, 17))/(1+sp.Rational(15, 17)))**2 == 1
    print("Independent four-qubit residuals and Bezout identity verified over QQ.")


if __name__ == "__main__":
    census()
    gauge()
    control()
