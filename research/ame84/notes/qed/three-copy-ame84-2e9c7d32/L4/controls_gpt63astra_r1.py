"""Sparse direct contraction and rank-two diagnostics, using integers only."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

from sector_gpt63astra_r1 import (den, diagram, evaluate, free, phase, portfolio,
                                 sites, vector)


def shift(x, r):
    s = 0
    for _ in range(r):
        s ^= ((x[3] ^ x[7]) >> 1)
        x = (x[3], *x[:3], x[7], *x[4:7])
    return x, 2 * s


orbit = {}
for r in range(4):
    y, sign = shift((2, 0, 0, 0, 0, 2, 0, 0), r)
    orbit[y] = (sign - r) % 4  # amplitude (-i)^(sign-r)
for x, p in orbit.items():
    y, sign = shift(x, 1)
    assert (p + sign - orbit[y]) % 4 == 1


def tensor(seed, mixed, r, t):
    A, B = seed
    result = Counter()
    for x, y, z in product(orbit, repeat=3):
        p = orbit[x] + orbit[y] + (-orbit[z] if mixed else orbit[z])
        if mixed and any(y[i] != z[i] for i in B):
            continue
        for bits in product(range(4), repeat=len(B) if mixed else 0):
            a, b, c = map(list, (x, y, z))
            for k, i in enumerate(B):
                if mixed:
                    b[i] = c[i] = bits[k]
                else:
                    b[i], c[i] = c[i], b[i]
            for i in A:
                a[i], b[i] = b[i], a[i]
            u, s = shift(tuple(b), r)
            v, q = shift(tuple(c), t)
            result[tuple(a) + u + v, (p + s + q) % 4] += 1
    return result


def direct(left, right):
    a = b = 0
    for (word, k), v in left.items():
        for j in range(4):
            u, w = phase((v * right[word, j], 0), j - k)
            a += u
            b += w
    return a, b


def paths(w, c):
    a = b = 0
    if not c:
        return 0, 0
    for x, y, z in product(orbit, repeat=3):
        p = orbit[x] + orbit[y] + orbit[z]
        image = [0] * 24
        for d, (j, q) in zip(x + y + z, w):
            image[j] = d
            p += 2 * q * (d >> 1)
        for i in range(0, 24, 8):
            key = tuple(image[i:i + 8])
            if key not in orbit:
                break
            p -= orbit[key]
        else:
            u, v = phase((c, 0), p)
            a += u
            b += v
    return a, b


def controls(seeds):
    sample = [((), ()), *[seeds[i] for i in (0, 4, 8, 91, 137, 240, 244, 248, 252)]]
    print('cycle order', sites, 'T=-i control coefficients (powers of -i):', orbit)
    for mixed in (False, True):
        counts = Counter()
        fixed = [tensor(seed, mixed, 0, 0) for seed in sample]
        for seed in sample:
            for r, t in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 7), (4, 4), (5, 3)]:
                right = tensor(seed, mixed, r, t)
                for left, L in zip(fixed, sample):
                    w, c = diagram(vector(*L, mixed), vector(*seed, mixed), r, t)
                    a, b = paths(w, c)
                    assert direct(left, right) == (a, b)
                    counts['total'] += 1
                    counts['nonzero'] += bool(a or b)
                    counts['imaginary'] += bool(b)
                    counts['loop > 1'] += c > 1
                    counts['D loop'] += c == 0
        print('sparse direct test mixed =', mixed, counts)


def rank_two(w, I, sign):
    a = b = 0
    nr = 0
    for p in permutations(range(3)):
        parity = 1 if (p[1] - p[0]) % 3 == 1 else -1
        for bits in product((0, 1), repeat=3):
            x = list(w)
            for i, j, q in zip(I, p, bits):
                x[i] = w[I[j]][0], q
            u, v = evaluate(tuple(x))
            nr += bool(u or v)
            s = parity * sign ** sum(bits)
            a += u * s
            b += v * s
    return Fraction(a, 8 * den), Fraction(b, 8 * den), nr


def diagnostic(seeds):
    """S2 at one ket and a separate, stronger two-ket test."""
    for mixed in (False, True):
        counts = Counter()
        examples = {}
        for i in range(0, len(seeds), 4):
            for j in range(len(seeds)):
                w, c = diagram(vector(*seeds[i], mixed), vector(*seeds[j], mixed), 0, 0)
                if c != 1 or evaluate(w)[0] not in free.values():
                    continue
                a, b, n = rank_two(w, (0, 1, 10), -1)
                key = 'two-ket fails' if a or b else 'two-ket passes'
                counts[key] += 1
                examples.setdefault(key, (i, j, (0, 1, 10), -1, a, b, n))
                for offset in (0, 4):
                    for I in combinations(range(offset, offset + 4), 3):
                        for sign in (-1, 1):
                            a, b, n = rank_two(w, I, sign)
                            assert not a and not b
                            key = 'one-ket passes'
                            counts[key] += 1
                            examples.setdefault(key, (i, j, I, sign, a, b, n))
        print('S2 finite screen mixed =', mixed, counts, examples)


if __name__ == '__main__':
    seeds = portfolio()
    controls(seeds)
    diagnostic(seeds)
