"""Exhaust the mixed profile by joining pairs of physical site kernels. Stdlib only."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def bits(flags):
    return sum(1 << i for i, flag in enumerate(flags) if flag)


def union_at(table, indices):
    v = 0
    while indices:
        bit = indices & -indices
        v |= table[bit.bit_length() - 1]
        indices ^= bit
    return v


def invert(mask_list, n):
    # table[i] indexes all list entries containing physical message i.
    table = [0] * n
    for j, mask in enumerate(mask_list):
        jbit = 1 << j
        while mask:
            bit = mask & -mask
            table[bit.bit_length() - 1] |= jbit
            mask ^= bit
    return table


def join_counts(initial_zeros, kernels):
    """Count legal nondecreasing multisets of 1,2,3,4 new sites, repeats included."""
    assert max(initial_zeros) <= 3
    one, two, three = (bits(n >= t for n in initial_zeros) for t in (1, 2, 3))
    single = [k for k in sorted(kernels) if not k & three]
    pairs = []
    start = []
    for i, a in enumerate(single):
        start.append(len(pairs))
        for j in range(i, len(single)):
            b = single[j]
            if not (a & b & two):
                pairs.append((j, a | b, a & b))

    n = len(initial_zeros)
    single_hit = invert(single, n)
    any_hit = invert((a for _, a, _ in pairs), n)
    both_hit = invert((b for _, _, b in pairs), n)
    all_singles = (1 << len(single)) - 1
    all_pairs = (1 << len(pairs)) - 1
    triples = quads = 0
    for j, either, both in pairs:
        # After the left pair: rows already zero on >=3 / >=2 sites respectively.
        full = three | (two & either) | (one & both)
        nearly = two | (one & either) | both
        can_single = all_singles & ~union_at(single_hit, full)
        triples += (can_single >> j).bit_count()
        can_pair = all_pairs & ~union_at(any_hit, full) & ~union_at(both_hit, nearly)
        quads += (can_pair >> start[j]).bit_count()
    return len(single), len(pairs), triples, quads


def control():
    # A positive eight-site test. GF(4) = F2[w]/(w^2+w+1), symbols 0,1,w,w+1.
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    msg = list(product(range(4), repeat=3))[1:]
    initial = [sum(t == 0 for t in (x, y, z, x ^ y ^ z)) for x, y, z in msg]
    forms = [c for c in msg if next(i for i in c if i) == 1]
    values = [[mul[a][x] ^ mul[b][y] ^ mul[c][z] for x, y, z in msg] for a, b, c in forms]
    kernels = {bits(x == 0 for x in v) for v in values}
    assert len(forms) == len(kernels) == 21
    result = join_counts(initial, kernels)
    brute = []
    for size in range(1, 5):
        legal = 0
        for added in combinations_with_replacement(values, size):
            if all(p + sum(v[i] == 0 for v in added) <= 3 for i, p in enumerate(initial)):
                legal += 1
        brute.append(legal)
    assert result == tuple(brute) and result[-1] > 0
    print("All-Klein positive control (21 maps), join = scalar brute force:", result)


def structural():
    for r in range(1, 4):
        orders = (4,)*r + (2,)*(6-2*r)
        words = list(product(*(range(o) for o in orders)))
        def double(w):
            return tuple(2*x % o for x, o in zip(w, orders))
        doubled = {double(w) for w in words}
        torsion = [w for w in words if not any(double(w))]
        assert len(words) == 64 and len(doubled) == 1 << r and len(torsion) == 1 << (6-r)
        assert all(not any(x % 2 for x in w) for w in doubled)  # all Klein projections kill 2B
        # All character maps to a cyclic site: choose the allowed generator images.
        maps = list(product(*(range(0, 4, 4//o) for o in orders)))
        assert len(maps) == 64
        def incidences(subset):
            return {sum(sum(a*x for a, x in zip(f, w)) % 4 != 0 for w in subset) for f in maps}
        double_hits, torsion_hits = incidences(doubled), incidences(torsion)
        assert double_hits == {0, 1 << (r-1)} and torsion_hits == {0, 1 << (5-r)}
        print(f"r={r}: occupied words per cyclic map on 2B / B[2]:",
              sorted(double_hits), sorted(torsion_hits))
        zmin = (5 * ((1 << r) - 1) + (1 << (r-1)) - 1) // (1 << (r-1))
        after_double = list(range(zmin, 9))
        torsion_size = 1 << (6-r)
        after_injection = [z for z in after_double if torsion_size <= 1 << (8-min(4, z))]
        after_torsion = [z for z in after_injection
                         if z < 8 or 5*(torsion_size-1) <= 8*(torsion_size//2)]
        print(f"r={r}: minimum z from 2B={zmin}, |B[2]|={torsion_size}; surviving z:",
              after_double, after_injection, after_torsion)
        assert not after_torsion
    for m in (16, 32, 64):
        assert 5*(m-1) > 6*(3*m//4)
        print(f"shortened size {m}: lower {5*(m-1)} > upper {6*(3*m//4)}")


def no_frame():
    # Integer coefficients of the complete one-variable weight transforms.
    polynomials = []
    for w in range(9):
        a = [1]
        for t in [-1]*w + [3]*(8-w):
            a = [x + t*y for x, y in zip([*a, 0], [0, *a])]
        polynomials.append(a)
    fail = Counter()
    for b, c, d in product(range(8), repeat=3):
        a = 63-b-c-d
        if a < 56:
            continue
        coefficients = (1, 0, 0, 0, 0, a, b, c, d)
        nums = [sum(n*t for n, t in zip(coefficients, col)) for col in zip(*polynomials)]
        first = next(i for i, value in enumerate(nums) if value < 0 or value % 64)
        fail[first] += 1
    assert sum(fail.values()) == 120
    print("120 frame-free spectra, first invalid dual coefficient:", dict(sorted(fail.items())))


def mixed():
    by_shape = Counter()
    rejected = 0
    for normal in range(1, 128):
        msg = [u for u in range(1, 128) if (u & normal).bit_count() % 2 == 0]
        assert len(msg) == 63
        masks = (1, 6, 24, 96)  # 1+2+2+2 bits on the first four physical sites.
        if any(len({0} | {u & t for u in msg}) != 1 << t.bit_count() for t in masks):
            rejected += 1
            continue
        initial = [sum((u & t) == 0 for t in masks) for u in msg]
        # Every functional of the six-dimensional prefix image extends to F2^7.
        # Nonzero message masks for its 63 distinct nontrivial characters.
        full = (1 << len(msg)) - 1
        chars = {bits((u & f).bit_count() % 2 for u in msg) for f in range(128)} - {0}
        kernels = {full ^ (a | b) for a, b in combinations(chars, 2)}
        assert len(chars) == 63 and len(kernels) == 651 and all(k.bit_count() == 15 for k in kernels)
        shape = (normal & 1, sum(bool(normal & t) for t in masks[1:]))
        by_shape[shape, join_counts(initial, kernels)] += 1
    assert rejected == 10 and sum(by_shape.values()) == 117
    print(f"127 distinct first-four-site hyperplanes: {rejected} fail the site ranks.")
    for (shape, counts), size in sorted(by_shape.items()):
        print(f"(b,k)={shape}: {size} hyperplanes; prefixes of lengths 5,6,7,8: {counts}")
    assert all(counts[-1] == 0 for _, counts in by_shape)
    print("Complete count at length eight: zero.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    structural()
    no_frame()
    control()
    mixed()
