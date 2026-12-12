"""Verify the ten-word exclusion directly from the eighteen physical words."""

from collections import Counter, defaultdict
from itertools import combinations


WORDS = """
10111001 03210031 02322130 23220120 12302203 20101223
23121000 13212003 10210121 00301120 02300231 22122233
03201023 02121031 12222123 10312100 23300200 20110231
""".split()
ROWS = [
    (13, 16, 8, 10), (17, 14, 7, 11), (10, 12, 3, 6),
    (9, 7, 1, 4), (11, 8, 2, 5), (1, 3, 14, 16),
    (2, 6, 18, 13), (4, 5, 17, 15), (15, 18, 9, 12),
]
SEED = {6, 10, 11, 12, 13, 14, 15, 16, 17, 18}


def main():
    w = dict(enumerate(WORDS, start=1))
    assert len(set(WORDS)) == 18 and all(len(x) == 8 and set(x) <= set("0123") for x in WORDS)
    distance = Counter(sum(a != b for a, b in zip(x, y)) for x, y in combinations(WORDS, 2))
    assert min(distance) == 4
    expected = {frozenset(r) for r in ROWS}
    complete, diag_degree, transport_degree = set(), Counter(), Counter()
    for t in combinations(range(8), 4):
        if 0 not in t:
            continue
        rows, cols, loc = defaultdict(set), defaultdict(set), {}
        for i, x in w.items():
            r = tuple(x[j] for j in t)
            c = tuple(x[j] for j in range(8) if j not in t)
            rows[r].add(c)
            cols[c].add(r)
            loc[r, c] = i
        assert all(len(s) <= 2 for s in (*rows.values(), *cols.values()))
        for (r, c), i in loc.items():
            for rr in cols[c] - {r}:
                for cc in rows[r] - {c}:
                    assert (rr, cc) in loc, "a three-corner implication leaves the patch"
                    if r > rr or c > cc:
                        continue
                    j, k, l = loc[r, cc], loc[rr, c], loc[rr, cc]
                    block = frozenset((i, j, k, l))
                    assert block not in complete
                    complete.add(block)
                    diag_degree.update((frozenset((i, l)), frozenset((j, k))))
                    transport_degree.update([(a, b) for a, b in (
                        (i, j), (k, l), (i, k), (j, l), (j, i), (l, k), (k, i), (l, j))])
    assert complete == expected
    assert max(diag_degree.values()) == max(transport_degree.values()) == 1
    plus, minus = Counter(), Counter()
    cuts = []
    for a, b, c, d in ROWS:
        # Check the displayed signs, not just membership of this four-set.
        t = [j for j in range(8) if w[a][j] != w[c][j]]
        assert len(t) == 4 and all(w[a][j] != w[b][j] for j in range(8))
        assert w[c] == "".join(w[b][j] if j in t else w[a][j] for j in range(8))
        assert w[d] == "".join(w[a][j] if j in t else w[b][j] for j in range(8))
        cuts.append("".join(str(j+1) for j in t))
        plus.update((a, b))
        minus.update((c, d))
    assert plus == minus == Counter(w.keys()) and len(ROWS) % 2 == 1

    seen = set(SEED)
    forcing = []
    while True:
        for j, r in enumerate(ROWS, start=1):
            missing = set(r) - seen
            if len(missing) == 1:
                i = missing.pop()
                seen.add(i)
                forcing.append((j, i))
                break
        else:
            break
    assert seen == set(w)
    # Rank of unsigned rectangle incidence over F_2.
    basis = {}
    for r in ROWS:
        v = sum(1 << (i-1) for i in r)
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    assert len(basis) == 8 and len(SEED) == len(w) - len(basis)
    print("distance histogram:", dict(sorted(distance.items())))
    print("all 35 cuts: fibre cap 2; rectangle closure; exactly 9 blocks")
    print("cut sides in row order:", ", ".join(cuts))
    print("nonisolated diagonal/ordered-transport vertices:", len(diag_degree), len(transport_degree),
          "(each degree 1)")
    print("18 positive and 18 negative terms cancel, one of each sign per word; 9 RHS halves.")
    print("forced (row, word):", forcing)
    print("unsigned incidence rank =", len(basis), "; smallest seed for this patch alone =", len(SEED))


if __name__ == "__main__":
    main()
