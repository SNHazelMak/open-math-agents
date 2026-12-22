"""Independent checks of the literal sector, bundled tester and chart inputs."""

import os
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np

import complex_lm as lm
from fiber_chart import tv


CYCLES = ((0, 4, 2, 6), (1, 3, 7, 5))


def sector_check():
    def advance(word):
        new = [0] * 8
        for cycle in CYCLES:
            for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                new[b] = word[a]
        return tuple(new)

    u = lm.sector().tocsr()
    seen = set()
    lengths = Counter()
    cols = set()
    for word in product(range(4), repeat=8):
        if word in seen:
            continue
        nxt, phase, words, factors = word, 1, [], []
        while nxt not in seen:
            seen.add(nxt)
            words.append(nxt)
            factors.append(phase)
            nxt = advance(nxt)
            phase *= 1j * (-1) ** ((nxt[0] // 2) + (nxt[1] // 2))
        assert nxt == word
        rows = np.ravel_multi_index(np.array(words).T, (4,) * 8)
        block = u[rows]
        if phase != 1:
            assert block.nnz == 0
            continue
        lengths[len(words)] += 1
        assert block.nnz == len(words)
        assert len(set(block.indices)) == 1
        col = block.indices[0]
        assert col not in cols
        cols.add(col)
        assert np.array_equal(block.data, np.array(factors) / np.sqrt(len(words)))
    assert lengths == {2: 64, 4: 8128} and len(cols) == u.shape[1] == 8192

    cuts = {tuple(sorted(c)) for c in combinations(range(8), 4)}
    covered = set()
    for c, weight in lm.splits(8, True):
        cur, orbit = tuple(int(j in c) for j in range(8)), set()
        for _ in range(4):
            orbit.update(tuple(j for j in range(8) if cur[j] == v) for v in (0, 1))
            cur = advance(cur)
        assert not orbit & covered and len(orbit) == 2 * weight
        covered.update(orbit)
    assert covered == cuts and sum(1 for _ in lm.splits(8, True)) == 13
    print("Sector: 64 length-2 and 8128 length-4 columns; 13 cut orbits cover all 70 orientations")


def bundled_check():
    def advance(h, l):
        def shift(w):
            return sum(((w >> (off + i)) & 1) << (off + ((i + 1) % 4))
                       for off in (0, 4) for i in range(4))
        return shift(h) ^ 17, shift(l)

    def orbit(word, phase):
        ans = {}
        for r in range(8):
            assert word not in ans
            ans[word] = phase ** r
            word = advance(*word)
        assert word == next(iter(ans))
        return ans

    x, y = orbit((0, 53), 1j), orbit((37, 101), -1j)
    assert all(((h ^ k) | (l ^ m)).bit_count() >= 5 for h, l in x for k, m in y)
    # Coefficients after projection have common denominator 16.
    a, b = defaultdict(complex), defaultdict(complex)
    for (_, l), v in x.items():
        a[l] += v
    for (_, l), v in y.items():
        b[l] += v
    shifted_b = {}
    for l in range(256):
        match = (l & 15) | ((l & 112) << 1) | ((l & 128) >> 3)
        if match in b:
            shifted_b[l] = b[match]
    assert set(a) == set(shifted_b)
    terms = []
    for perm in permutations(range(3)):
        value = 0
        for words in product(a, repeat=3):
            dual_words = [(words[j] & 238) | (words[perm[j]] & 17) for j in range(3)]
            value += np.prod([a[w] for w in words]) * np.prod([shifted_b.get(w, 0) for w in dual_words])
        assert value.imag == 0 and value.real == int(value.real)
        parity = sum(perm[i] > perm[j] for i, j in combinations(range(3), 2))
        terms.append((-1) ** parity * int(value.real))
    result = Fraction(sum(terms), 16 ** 6)
    assert result == Fraction(24, 64 ** 3)
    assert sum(a[w] * shifted_b[w] for w in a) == 16
    print(f"Cycle-preserving bundle: signed numerators {terms} / 16^6, sum {result}; padding 1/16")


def chart_data(code):
    rows = tv.matrix(code)
    ga, gb, ha, hb, _, _ = tv.twist(rows, tv.graph_phases(rows), 3)
    v = np.arange(65536, dtype=np.int32)
    pc = np.array([int(i).bit_count() for i in v], dtype=np.int32)
    wt, shift, ident, diagonals = [np.zeros_like(v) for _ in range(4)]
    for j in range(8):
        g, h = (ga, ha) if j < 4 else (gb, hb)
        a = (v >> (2*j)) & 3
        z0, z1 = ((pc[v & rows[2*j+i]] & 1) for i in (0, 1))
        b = z0 | (z1 << 1)
        wt += (a | b) != 0
        shift |= ((pc[a & h] + pc[b & g]) & 1) << j
        ident |= ((a | b) == 0).astype(np.int32) << j
        diagonals |= ((a == g) & (b == h)).astype(np.int32) << j
    assert not np.any(pc[shift] & 1)
    image = set(np.unique(shift))
    low = (wt > 0) & (wt <= 4)
    hist = sorted(Counter(pc[shift[low]].tolist()).items())
    if len(image) != 128:
        return len(image), hist, None
    f = {int(j): set() for j in image}
    assert np.count_nonzero((shift == 0) & ((ident | diagonals | 17) == 255)) == 2
    assert np.count_nonzero((shift == 0) & ((ident | diagonals) == 255)) == 2
    for s in range(128):
        w = wt + pc[ident & s] - pc[diagonals & s]
        for t in np.unique(shift[(w > 0) & (w <= 4)]):
            f[t].add(s)
    return len(image), hist, f


def chart_checks():
    cases = {(c,): v for c, v in tv.SINGLES.items()} | tv.PAIRS
    expected = {"0124": (-1, -1, -1), "0135": (1, -1, 1),
                "0134+0145": (-1, 1, 1), "0145+0367": (1, 1, -1),
                "0134+0136": (-1, 1, 1), "0136+0367": (1, -1, 1)}
    for tags, code in cases.items():
        name = "+".join(tags)
        image, hist, f = chart_data(code)
        if f is None:
            assert name in {"0127", "0235"}
            print(name, "high shifts", image, "missing fibers")
            continue
        assert set(range(1, 128)) <= f[0]
        if 0 in f[0]:
            assert name in {"0123", "0126", "0147", "0236"}
            print(name, "high shifts", image, "diagonal obstruction")
            continue
        assert sum(map(len, f.values())) == 3935
        ts = (3, 20, 96) if name in {"0134+0145", "0136+0367"} else (6, 48, 65)
        signs = expected[name]
        assert ts[0] ^ ts[1] ^ ts[2] == 119 and np.prod(signs) == -1
        for t, eps in zip(ts, signs):
            survivors = set(range(128)) - f[t]
            assert {(-1)**((s & (119 ^ t)).bit_count()) for s in survivors} == {eps}
        if len(tags) == 2:
            assert hist == [(2, 24)]
        witness = signed_certificate(f)
        print(name, "chart signs", signs, "low-weight histogram", hist)
        print("  degree-two certificate:", witness)


def signed_certificate(f):
    """Find a negative signed walk at the target using only valid binomials."""
    edges = defaultdict(list)

    def link(q, k, h, eps):
        # m(k,q) is labelled by the unordered pair {q,q+k}.
        a = tuple(sorted((q, q ^ k)))
        b = tuple(sorted((q, q ^ k ^ h)))
        edges[a].append((b, eps))
        edges[b].append((a, eps))

    for q in f:
        link(0, q, q, 1)
        if q == 0:
            continue
        ok = set(range(128)) - f[q]
        for h in f:
            signs = {(-1)**((h & s).bit_count()) for s in ok}
            if h and len(signs) == 1:
                eps = signs.pop()
                for k in f:
                    link(q, k, h, eps)

    origin, target = ((0, 0), 1), ((0, 0), -1)
    queue = deque([origin])
    prev = {origin: None}
    while queue:
        state = queue.popleft()
        if state == target:
            path = []
            while state is not None:
                path.append(state)
                state = prev[state]
            return path[::-1]
        vertex, charge = state
        for other, eps in sorted(edges[vertex]):
            nxt = other, charge * eps
            if nxt not in prev:
                prev[nxt] = state
                queue.append(nxt)
    raise AssertionError("no signed binomial certificate")


if __name__ == "__main__":
    sector_check()
    bundled_check()
    chart_checks()
