"""Three-replica signed wire contractions. Run with assertions enabled."""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations, product
from pathlib import Path
from zipfile import ZipFile

import numpy as np

HERE = Path(__file__).resolve().parent
with ZipFile(HERE.parent / 'ame15-3-v2-verification.zip') as z:
    scale, *entries = map(int, z.read('scan/c8_4.trial').split())
den = scale * 4**8
free = dict(zip([(0, 0, 0, 2, 3, 3), (0, 1, 1, 2, 2, 2),
                 (1, 1, 1, 1, 2, 2)], entries, strict=True))
sites = (0, 4, 2, 6, 1, 3, 7, 5)
turns = [(x // 4 * 4 + (x + r) % 4, (x % 4 + r) // 4 % 2)
         for r in range(8) for x in range(24)]
stats = Counter()


def one_copy_oracle():
    """Realize every one-vertex moment with the checked rank-four mixture."""
    spec = spec_from_file_location('survey', HERE.parents[1] /
                                   'twisted-44-nogo-96644ba6' / 'survey_checks.py')
    data = module_from_spec(spec)
    spec.loader.exec_module(data)
    data.mixed_witness()
    cols = []
    for seed in data.SEEDS:
        col = {seed: 0}
        for a, b, k in data.GENERATORS:
            if a:
                col.update({x ^ a: (p + 2 * data.parity(x & b) - k) % 4
                            for x, p in col.items()})
        cols.append(col)
    palette = np.full(65536, -1, dtype=np.int32)
    for c, pairs in enumerate(data.LOGICAL_PAIRS):
        for j, k in pairs:
            for x, p in cols[j].items():
                assert palette[x] < 0
                palette[x] = 4 * c + (p + k) % 4
    words = np.nonzero(palette >= 0)[0].astype(np.int32)
    assert words.size == 16384
    labels = palette[words]
    digits = [(words >> (14 - 2 * s)) & 3 for s in sites]
    signs = [np.zeros(words.size, dtype=np.int8)]
    for d in digits:
        signs += [s ^ (d.astype(np.int8) & 2) for s in signs]

    @lru_cache(maxsize=576)
    def dest(mapping):
        return palette[sum(d << (14 - sites[j] * 2) for d, j in zip(digits, mapping))]

    @lru_cache(maxsize=65536)
    def trace(w):
        y = dest(tuple(j for j, q in w))
        k = sum(q << i for i, (j, q) in enumerate(w))
        powers = (labels - y + signs[k]) % 4
        counts = np.bincount(powers[labels // 4 == y // 4], minlength=4)
        a, b, c, d = map(int, counts)
        return (a - c) * (den // words.size), (b - d) * (den // words.size)
    return trace


one_copy = one_copy_oracle()


def phase(z, k):
    a, b = z
    return ((a, b), (b, -a), (-a, -b), (-b, a))[k % 4]


def closed(graph, x):
    """Follow a closed component and return its twist."""
    y, s = graph[x]
    while y != x:
        y, q = graph.pop(y)
        s ^= q
    del graph[x]
    return s


def splice(w, a, b, r):
    old = {}
    new = []
    for x, (y, q) in enumerate(w):
        if y // 8 == b:
            y, t = turns[24 * (-r % 8) + y]
            y += (a - b) * 8
            q ^= t
        else:
            y += 24
        old[x] = y, q
    for x in range(len(w)):
        if x // 8 != a:
            y, s = old.pop(x)
            while y < 24:
                y, q = old.pop(y)
                s ^= q
            y -= 24
            new.append((y - 8 * (y // 8 > b), s))
    loops = 0
    while old:
        if closed(old, next(iter(old))):
            return (), -1
        loops += 1
    return tuple(new), loops


def potential(gains, skip):
    links = [(a, b + 3, r) for a, b, r in gains if skip not in (a, b + 3)]
    if len(links) != (9 if skip is None else 6):
        return None
    p = {links[0][0]: 0}
    for _ in range(3):
        for i, j, r in links:
            if i in p:
                t = (p[i] + r) % 8
                if p.setdefault(j, t) != t:
                    return None
            elif j in p:
                p[i] = (p[j] - r) % 8
    if skip is not None:
        p[skip] = 0
    assert len(p) == 6
    return p


def defect(w, p, skip):
    words = [[None] * 3 for _ in range(8)]
    local = [None] * 8
    for x, (y, q) in enumerate(w):
        a, b = x // 8, y // 8
        u, s = turns[24 * (-p[a] % 8) + x]
        v, t = turns[24 * (-p[b + 3] % 8) + y]
        if skip in (a, b + 3):
            assert local[u % 8] is None
            local[u % 8] = v % 8, q ^ s ^ t
        else:
            assert u % 8 == v % 8 and q ^ s ^ t == 0
        words[(v if skip == a else u) % 8][a] = b
    assert all(sorted(word) == [0, 1, 2] for word in words)
    hist = Counter(map(tuple, words))
    halves = [[], []]
    for perm in permutations(range(3)):
        halves[(perm[1] - perm[0]) % 3 - 1].append(hist[perm])
    k = tuple(sum(sorted(map(sorted, halves), key=lambda t: (sum(t), t)), []))
    if skip is None:
        stats['free', k] += 1
        z = (den, 0)
    else:
        assert sorted(j for j, q in local) == list(range(8))
        z = one_copy(tuple(local))
    assert all(x * free[k] % den == 0 for x in z)
    return phase(tuple(x * free[k] // den for x in z),
                 sum(p[i + 3] - p[i] for i in range(3)))


def align(w, gains):
    if len(w) != 24:
        return None
    mult = Counter((x // 8, y // 8) for x, (y, q) in enumerate(w))
    if max(mult.values()) > 3:
        return None
    p = potential(gains, None)
    if p is not None:
        return defect(w, p, None)
    out = {defect(w, p, skip) for skip in range(6)
           if (p := potential(gains, skip)) is not None}
    if not out:
        return None
    assert len(out) == 1
    z = out.pop()
    stats['one defect', bool(z[0] or z[1])] += 1
    return z


@lru_cache(maxsize=65536)
def evaluate(w):
    if not w:
        return den, 0
    gains = Counter((x // 8, y // 8, (y % 4 - x % 4 + 4 * s) % 8)
                    for x, (y, s) in enumerate(w))
    answers = set()
    for (a, b, r), n in gains.items():
        if n >= 4:
            u, loops = splice(w, a, b, r)
            if loops < 0:
                answers.add((0, 0))
                continue
            d = 4 ** (8 - loops)
            z = phase(evaluate(u), r)
            assert all(x % d == 0 for x in z)
            answers.add(tuple(x // d for x in z))
    if answers:
        stats['sewn', len(w)] += 1
        assert len(answers) == 1, (answers, w)
        if len(w) == 8:
            assert one_copy(w) in answers
        return answers.pop()
    if len(w) == 8:
        z = one_copy(w)
        stats['chart', bool(z[0] or z[1])] += 1
        return z
    value = align(w, gains)
    if value is None:
        stats['unassigned', len(w)] += 1
        return 0, 0
    return value


def vector(A, B, mixed):
    out = list(range(24))
    caps = {}
    for j in B:
        if mixed:
            caps[j + 8] = j + 16
            caps[j + 16] = j + 8
        else:
            out[j + 8], out[j + 16] = out[j + 16], out[j + 8]
    for j in A:
        out[j], out[j + 8] = out[j + 8], out[j]
    inv = {x: i for i, x in enumerate(out)}
    for x, y in caps.items():
        out[inv[x]] = -1 - inv[y]
    return out, B if mixed else (), mixed


def diagram(left, right, r, t):
    """Represent the cup by negative output addresses and the cap separately."""
    a, A, mixed = left
    b, B, kind = right
    assert kind == mixed
    w = [None] * 24
    for j in A:
        w[j + 16] = j + 8, 0
    for j in B:
        w[j + 8] = j + 16, 0
    nxt = {}
    for i in range(24):
        if mixed and i >= 16:
            j, s = turns[-t % 8 * 24 + i]
            x, y = a[i], b[j]
        else:
            j, s = turns[(0, r, t)[i // 8] * 24 + i]
            x, y = b[i], a[j]
        if x < 0:
            x = -1 - x + 24
        if y < 0:
            y = 24 + j
        nxt[x] = y, s
    assert len(nxt) == 24
    for x in range(24):
        if w[x] is None:
            y, s = nxt.pop(x)
            while y >= 24:
                y, q = nxt.pop(y)
                s ^= q
            w[x] = y, s
    loops = 0
    while nxt:
        if closed(nxt, next(iter(nxt))):
            return (), 0
        loops += 1
    assert sorted(y for y, q in w) == list(range(24))
    assert all(x // 4 % 2 == y // 4 % 2 for x, (y, q) in enumerate(w))
    return tuple(w), 4**loops


def entry(left, right, r, t):
    w, c = diagram(left, right, r, t)
    return tuple(c * x for x in evaluate(w))


def rotate(A, r):
    return tuple(sorted(turns[r * 24 + j][0] for j in A))


def portfolio():
    seeds = []
    for A in combinations(range(8), 4):
        if min(rotate(A, r) for r in range(4)) != A:
            continue
        for k in (0, 1, 2):
            B = min((B for B in combinations(range(8), 3) if len(set(A) & set(B)) == k),
                    key=lambda B: sha256(bytes(A + B)).digest())
            seeds.extend((rotate(A, r), rotate(B, r)) for r in range(4))
    for cut in [(0, 2, 4, 6), (0, 1, 2, 7), (0, 2, 3, 5)]:
        A = tuple(sorted(sites.index(i) for i in cut))
        B = (0, 5)
        seeds.extend((rotate(A, r), rotate(B, r)) for r in range(4))
    assert len(set(seeds)) == len(seeds)
    assert len(set(A for A, B in seeds)) == 70
    for A in combinations(range(8), 3):
        if set(A).issubset(range(4)) or set(A).issubset(range(4, 8)):
            continue
        for B in combinations(range(8), 3):
            if len(set(A) & set(B)) != 1:
                continue
            z = vector(A, B, False)
            if any(entry(z, vector(a, b, False), 0, 0) == (entries[2], 0)
                   for a, b in seeds[:60]):
                print('supplemental seed', A, B)
                seeds.extend((rotate(A, r), rotate(B, r)) for r in range(4))
                return seeds
    raise AssertionError('missing free moment')


def check():
    seeds = portfolio()
    print('seeds', len(seeds))
    for mixed in (False, True):
        stats.clear()
        evaluate.cache_clear()
        vectors = [vector(A, B, mixed) for A, B in seeds]
        anchor = vector((), (), mixed)
        print('mixed', mixed, flush=True)
        overlap = []
        for v in vectors[::4]:
            h, b = entry(anchor, v, 0, 0)
            assert b == 0
            overlap.append(h)
            for r, t in product(range(8), repeat=2):
                assert entry(anchor, v, r, t) == phase((h, 0), r + (-t if mixed else t))
        print('anchor overlaps', Counter(overlap))
        n = len(overlap)
        rows = [[0] * n for _ in range(n)]
        counts = Counter()
        for i, left in enumerate(vectors[::4]):
            for j0, right in enumerate(vectors):
                j = j0 // 4
                for r, t in product(range(8), repeat=2):
                    x, y = entry(left, right, r, t)
                    if left == right and r == t == 0:
                        assert (x, y) == (den, 0)
                    else:
                        rows[i][j] += abs(x) + abs(y)
                        counts[bool(r), bool(t), bool(x or y)] += 1
                    rows[i][j] += (abs(overlap[i] * overlap[j]) + den - 1) // den
        assert rows == list(map(list, zip(*rows)))
        print('max row', max(map(sum, rows)), 'den', den)
        print('entries by nonzero shifts and nonzero value', sorted(counts.items()))
        print(stats)
        if not mixed:
            assert all(stats['free', key] for key in free)
        w = [1] * n
        for k in range(50):
            h = [sum(x * y for x, y in zip(row, w)) for row in rows]
            margin = min(den * x - y for x, y in zip(w, h))
            if margin > 0:
                print('scaled dominance at iteration', k, 'min slack', margin, 'weights', w)
                break
            w = [1 + 1000000 * x // max(h) for x in h]
        else:
            raise AssertionError(('no dominance', margin))


if __name__ == '__main__':
    check()
