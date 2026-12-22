"""Enumerate marked class-two possibilities in the equality obstruction."""

from collections import Counter
from itertools import product


def row_spaces():
    spaces = {frozenset([0])}
    for row in range(1, 32):
        spaces.update([s | {x ^ row for x in s} for s in spaces if row not in s])
    for s in spaces:
        rows = []
        span = {0}
        for row in sorted(s - span):
            if row not in span:
                rows.append(row)
                span |= {row ^ t for t in span}
        assert span == s
        yield rows


def linear(images, v):
    out = 0
    for i, image in enumerate(images):
        if v & (1 << i):
            out ^= image
    return out


def check(rows, quaternion):
    # bits 0,1,2 = a,b,x; bit 3 = z=[a,b]; bits 4..9 span L.
    rank = len(rows)
    v = [sum(((row >> i) & 1) << (j + 4) for j, row in enumerate(rows))
         for i in range(5)]
    sq = [v[0] ^ (8 * quaternion), v[1] ^ (8 * quaternion), v[2]]

    def mul(g, h):
        r = g ^ h
        for i in range(3):
            if g & h & (1 << i):
                r ^= sq[i]
        if (g & 2) and (h & 1):
            r ^= 8
        if (g & 4) and (h & 1):
            r ^= v[3]
        if (g & 4) and (h & 2):
            r ^= v[4]
        return r

    images = [1 << i for i in range(10)]
    if rank < 5:
        images[8:10] = [512, 768]
    else:
        images[:2] = [2, 1]
        for e in range(4, 9):
            mask = next(j for j in range(32) if linear(v, j) == 1 << e)
            images[e] = linear([v[1], v[0], v[2], v[4], v[3]], mask)

    def f(g):
        return linear(images, g) ^ (8 if rank == 5 and (g & 3) == 3 else 0)

    # All products reduce to these 8 by 8 checks by linearity on the centre.
    for g, h in product(range(8), repeat=2):
        assert f(mul(g, h)) == mul(f(g), f(h))
    for g in [1 << i for i in range(10)]:
        if rank < 5:
            assert f(f(f(g))) == g and (f(g) & 11) == (g & 11)
        else:
            assert f(f(g)) == g
            assert (f(g) & 11) == ((g & 1) << 1) ^ ((g & 2) >> 1) ^ (g & 8)
    assert f(256) == 512 if rank < 5 else f(1) == 2


for quaternion in [0, 1]:
    counts = Counter()
    for rows in row_spaces():
        check(rows, quaternion)
        counts[len(rows)] += 1
    assert counts == {0: 1, 1: 31, 2: 155, 3: 155, 4: 31, 5: 1}
    print("Q8" if quaternion else "D8", "counts by rank", dict(sorted(counts.items())))
print("EQUALITY CHECK PASS")
