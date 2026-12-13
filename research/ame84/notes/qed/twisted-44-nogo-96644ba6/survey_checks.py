"""Exact integer checks for the twisted (4,4) decomposition notes."""

from collections import Counter
from itertools import combinations


PI = (4, 3, 6, 7, 2, 1, 0, 5)
SITES = frozenset(range(8))
GENERATORS = [
    (0x0000, 0x319B, 2), (0x0000, 0x9B31, 2), (0x1001, 0x097E, 2),
    (0x0044, 0x4730, 2), (0x000A, 0x1C31, 2), (0xC003, 0x00D9, 3),
    (0xA802, 0x19F7, 2), (0x8403, 0x0105, 3), (0xA202, 0x1824, 2),
    (0xA104, 0x5625, 1), (0x2080, 0x4830, 0), (0x8020, 0x0087, 2),
    (0xA014, 0x08A6, 3),
]
SEEDS = (1, 5, 16, 20, 34, 38, 51, 55)
LOGICAL_PAIRS = (
    ((0, 0), (2, 1)), ((1, 0), (6, 2)),
    ((3, 0), (4, 2)), ((5, 0), (7, 1)),
)


def parity(n):
    return n.bit_count() & 1


def cut(sites):
    sites = frozenset(sites)
    return tuple(sorted(sites if 0 in sites else SITES - sites))


def cut_orbits():
    unseen = {cut(c) for c in combinations(SITES, 4)}
    size_counts = Counter()
    while unseen:
        rep = min(unseen)
        c = rep
        size = 0
        while c in unseen:
            unseen.remove(c)
            size += 1
            c = cut(PI[j] for j in c)
        assert c == rep
        size_counts[size] += 1
        print(f"{''.join(map(str, rep))} orbit size {size}")
    assert size_counts == {1: 3, 2: 4, 4: 6}


def twist(word):
    y = sum(((word >> (2 * (7 - j))) & 3) << (2 * (7 - PI[j]))
            for j in SITES)
    return y, 2 * parity(y & 0xA000)


def mixed_witness():
    columns = []
    all_words = set()
    for seed in SEEDS:
        col = {seed: 0}
        for a, b, k in GENERATORS:
            if a:
                extra = {x ^ a: (p + 2 * parity(x & b) - k) % 4
                         for x, p in col.items()}
                assert col.keys().isdisjoint(extra)
                col.update(extra)
        assert len(col) == 2048 and all_words.isdisjoint(col)
        for x, p in col.items():
            for a, b, k in GENERATORS:
                assert col[x ^ a] == (p + 2 * parity(x & b) - k) % 4
        columns.append(col)
        all_words.update(col)

    chart = []
    for pairs in LOGICAL_PAIRS:
        terms = {x: (p + q) % 4 for j, q in pairs for x, p in columns[j].items()}
        assert len(terms) == 4096
        for x, p in terms.items():
            y, sign = twist(x)
            assert terms[y] == (p + sign + 1) % 4
        chart.append(terms)

    tested = set()
    for c in combinations(SITES, 4):
        mask = sum(3 << (2 * (7 - j)) for j in c)
        subs = [0]
        for j in range(16):
            if (mask >> j) & 1:
                subs.extend(x | (1 << j) for x in subs[:])
        commuting_count = 0
        for a in subs:
            fa = [(a & gb).bit_count() for _, gb, _ in GENERATORS]
            for b in subs:
                if any((xa + (b & ga).bit_count()) & 1
                       for xa, (ga, _, _) in zip(fa, GENERATORS)):
                    continue
                commuting_count += 1
                if not (a or b) or (a, b) in tested:
                    continue
                tested.add((a, b))
                counts = [0] * 4
                for terms in chart:
                    for x, p in terms.items():
                        y = x ^ a
                        if y in terms:
                            counts[(p + 2 * parity(x & b) - terms[y]) % 4] += 1
                assert counts[0] == counts[2] and counts[1] == counts[3], (a, b)
        assert commuting_count == 8
    print(f"Trace zero for all {len(tested)} distinct nonidentity weight<=4 commuting Pauli labels.")
    print("Other such labels anticommute with a generator.")
    print("Verified: normalized rank-four projector in T=-i has flat four-site marginals.")


if __name__ == "__main__":
    cut_orbits()
    mixed_witness()
