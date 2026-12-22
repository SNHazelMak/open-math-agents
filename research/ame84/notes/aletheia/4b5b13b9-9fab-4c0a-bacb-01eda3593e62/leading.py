"""Exact obstructions at the top pair degree, not to unbounded sewing."""
from collections import defaultdict
from itertools import permutations, product
from random import Random

P = 65537
I = 256
assert I * I % P == P - 1
PI = (4, 3, 6, 7, 2, 1, 0, 5)
A = frozenset((0, 4, 2, 6))
B = frozenset((1, 3, 7, 5))
# Entry k is the source of bra port k, with ports numbered 8*vertex+site.
W = (13, 0, 8, 12, 3, 20, 21, 5, 1, 11, 19, 4, 7, 10, 23, 22, 9, 17, 15, 16, 18, 14, 2, 6)


def word(s):
    return tuple(int(j in s) for j in range(8))


def turn(s):
    return frozenset(PI[j] for j in s)


def orbit(s, w):
    out = {}
    for r in range(4):
        assert word(s) not in out
        out[word(s)] = w ** r
        s = turn(s)
    return out


def triples(y):
    return [(a+b+c, (y[a], y[b], y[c])) for a, b, c in product(y, repeat=3)]


def rewires(p):
    assert sorted(p) == list(range(24))
    dest = tuple(p.index(j) for j in range(24))
    for sigma, sign in zip(permutations(range(3)), (1, -1, -1, 1, 1, -1)):
        yield tuple(dest[(8*sigma[j//8]+j%8) if j%8 < 2 else j] for j in range(24)), sign


def verify_one():
    x = orbit(A-{0}, 1j) | orbit(A ^ {0, 3}, 1j)
    y = orbit(B-{1}, -1j) | orbit(B | {0}, -1j)
    # Integer real/imaginary components, absolute values always <= 512.
    assert min(sum(i != j for i, j in zip(a, b)) for a in x for b in y) == 5
    values = []
    for p, _ in rewires(W):
        total = 0
        for a, (u, v, w) in triples(y):
            b = tuple(a[j] for j in p)
            total += u*v*w*x.get(b[:8], 0)*x.get(b[8:16], 0)*x.get(b[16:], 0)
        values.append(total)
    alt = sum(sign*v for (_, sign), v in zip(rewires(W), values))
    assert alt == 1
    swap = (1, 0, 7, 4, 3, 6, 5, 2)
    pair = sum(v*x.get(tuple(a[i] for i in swap), 0) for a, v in y.items())
    assert pair == 4
    print("exact six entries:", values, "alternating sum:", alt, "extra pair:", pair)


def cycle_preserving():
    # High-bit Hadamard frame; cycle order as in fiber_chart.py.
    def shift(a):
        return ((a & 119) << 1) | ((a & 136) >> 3)

    def words(h, low):
        out = []
        for _ in range(8):
            out.append((h, low))
            h, low = shift(h) ^ 17, shift(low)
        assert out[0] == (h, low)
        return out

    x = words(0, 53)
    y = words(37, 101)
    distance = [[((h ^ g) | (u ^ v)).bit_count() for g, v in y] for h, u in x]
    assert min(map(min, distance)) == 5
    for (_, u), (_, v) in zip(x, y):
        assert v == ((u & 15) | (shift(u) & 240))
    assert len({u & 17 for _, u in x}) == len({u & 238 for _, u in x}) == 4
    print("cycle-preserving tester: distances", distance[0], "row+column ranks 4")


def ball(center, radius, w, first):
    """Record orbit variable and fourth-root factor of each retained word."""
    out = {}
    for bits in product((0, 1), repeat=8):
        s = frozenset(i for i, b in enumerate(bits) if b)
        if len(center ^ s) > radius or bits in out or turn(turn(s)) == s:
            continue
        for b, v in orbit(s, w).items():
            out[b] = (first, v % P)
        first += 1
    return out, first


def row(x, yt, p):
    r = defaultdict(int)
    for q, sign in rewires(p):
        for a, ((i, u), (j, v), (k, w)) in yt:
            b0 = x.get(tuple(a[t] for t in q[:8]))
            if b0 is None:
                continue
            b1 = x.get(tuple(a[t] for t in q[8:16]))
            if b1 is None:
                continue
            b2 = x.get(tuple(a[t] for t in q[16:]))
            if b2 is None:
                continue
            mon = tuple(sorted((i, j, k, b0[0], b1[0], b2[0])))
            r[mon] += sign*u*v*w*b0[1]*b1[1]*b2[1]
    return {m: a % P for m, a in r.items() if a % P}


def pair_row(x, y, p):
    r = defaultdict(int)
    for a, (i, u) in y.items():
        b = x.get(tuple(a[j] for j in p))
        if b is not None:
            r[b[0], i] += b[1]*u
    return {m: a % P for m, a in r.items() if a % P}


def multiply(r, s):
    out = defaultdict(int)
    for m, a in r.items():
        for n, b in s.items():
            out[tuple(sorted(m+n))] += a*b
    return {m: a % P for m, a in out.items() if a % P}


def rank(rows):
    """Sparse row reduction; accepted raw rows generate the same modular subspace."""
    basis, raw, columns = {}, [], set()
    tested = 0
    for r in rows:
        tested += 1
        columns.update(r)
        s = r.copy()
        while s:
            lead = min(s)
            a = s[lead]
            if lead not in basis:
                inv = pow(a, -1, P)
                basis[lead] = {m: v*inv % P for m, v in s.items()}
                raw.append(r)
                break
            for m, v in basis[lead].items():
                c = (s.get(m, 0) - a*v) % P
                if c:
                    s[m] = c
                else:
                    s.pop(m, None)
    print("tested, columns, obstruction rank:", tested, len(columns), len(raw), flush=True)
    return raw


def search():
    x, n = ball(A, 2, I, 0)
    y, m = ball(B, 1, -I, n)
    assert (n, m) == (8, 10)
    assert min(sum(i != j for i, j in zip(a, b)) for a in x for b in y) == 5
    yt = triples(y)
    print("one-pair auxiliary space")
    pairs = rank(pair_row(x, y, p) for p in permutations(range(8)))
    rng = Random(3841)
    print("size 3")
    group = rank(row(x, yt, p) for p in [W] + [rng.sample(range(24), 24) for _ in range(1535)])
    for size in range(4, 9):
        print("size", size)
        group = rank(multiply(a, b) for a in group for b in pairs)


if __name__ == "__main__":
    verify_one()
    cycle_preserving()
    search()
