"""Independent exact checks of the published patch and local residual."""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import re


def check_literal_patch():
    draft = Path(__file__).with_name("draft_1.md").read_text(encoding="utf-8")
    ids = re.findall(r"(\**)(\d+)\**\|`([0-3]{8})`", draft)
    words = {int(i): w for _, i, w in ids}
    assert set(words) == set(range(1, 19))
    seed = {int(i) for bold, i, _ in ids if bold == "**"}
    displayed = [tuple(map(int, r)) for r in re.findall(
        r"^\|\d+\|([1-8]{4})\|(\d+),(\d+)\|(\d+),(\d+)\|$", draft, re.M
    )]
    assert len(displayed) == 9

    for sites in combinations(range(8), 4):
        counts = Counter(tuple(w[i] for i in sites) for w in words.values())
        assert max(counts.values()) <= 2
    changes = {(a, b): frozenset(i for i, (s, t) in enumerate(zip(u, v)) if s != t)
               for a, u in words.items() for b, v in words.items()}
    distances = Counter(len(changes[a, b]) for a, b in combinations(words, 2))
    assert distances == {4: 48, 5: 24, 6: 33, 7: 30, 8: 18}
    inverse = {w: i for i, w in words.items()}
    blocks = set()
    for a, w in words.items():
        for b, c in combinations(words.keys() - {a}, 2):
            left, right = changes[a, b], changes[a, c]
            if len(left) <= 4 and len(right) <= 4 and not left & right:
                d = inverse["".join(words[b][j] if j in left else
                                    words[c][j] if j in right else w[j]
                                    for j in range(8))]
                blocks.add(frozenset((a, b, c, d)))
    assert blocks == {frozenset(r[1:]) for r in displayed}

    counts = Counter()
    diagonals, partners = [], []
    for cut, a, b, c, d in displayed:
        left = frozenset(int(i)-1 for i in str(cut))
        right = frozenset(range(8)) - left
        assert changes[a, c] == changes[b, d] == left
        assert changes[a, d] == changes[b, c] == right
        counts.update((a, b))
        counts.subtract((c, d))
        diagonals.extend((frozenset((a, b)), frozenset((c, d))))
        partners.extend(frozenset(p) for p in ((a, c), (a, d), (b, c), (b, d)))
    assert set(counts.values()) == {0} and len(blocks) % 2 == 1
    assert len(set(diagonals)) == len(diagonals) == 18
    assert len(set(partners)) == len(partners) == 36  # Doubles on ordering.

    basis_span = {0}
    for block in blocks:
        mask = sum(1 << (i-1) for i in block)
        basis_span |= {mask ^ v for v in basis_span}
    assert len(basis_span) == 256
    forced = set(seed)
    for idx, word in ((1, 8), (2, 7), (3, 3), (6, 1), (7, 2),
                      (5, 5), (8, 4), (4, 9)):
        missing = set(displayed[idx-1][1:]) - forced
        assert missing == {word}
        forced |= missing
    assert forced == set(words) and len(seed) == 10
    print("Literal patch: 18 words, nine signed blocks; both graphs are matchings; rank 8, seed 10.")


def check_counts_and_packings():
    full = (1 << 8) - 1
    sides = {v for v in range(1, full) if v.bit_count() == 4}
    cuts = [(v, full ^ v) for v in sorted(sides) if v < full ^ v]
    triples = [v for v in range(1, full) if v.bit_count() == 3]
    allowed = [sum(1 << j for j, u in enumerate(triples)
                   if j > i and (u & v).bit_count() <= 1)
               for i, v in enumerate(triples)]
    # Represent a set of cut sides by its 256-bit incidence mask.
    containing = [sum(1 << s for s in sides if t & s == t) for t in triples]
    assert len(cuts) == 35 and all(m.bit_count() == 5 for m in containing)
    count = 0
    strict = Counter()
    shapes = set()

    def visit(indices, remaining, short_sides, q):
        nonlocal count
        count += 1
        r = len(indices)
        two_shorts = sum((short_sides >> v) & (short_sides >> vc) & 1
                         for v, vc in cuts)
        assert short_sides.bit_count() == 5*r and two_shorts == 2*q
        adjacent = {i: {j for j in indices if triples[i] & triples[j] == 0}
                    for i in indices}
        if all(adjacent.values()):
            strict[r, q] += 1
            unseen, sizes = set(indices), []
            while unseen:
                component = {unseen.pop()}
                while new := set.union(*(adjacent[i] for i in component)) - component:
                    component.update(new)
                unseen.difference_update(component)
                assert sum(len(adjacent[i]) for i in component) == 2*(len(component)-1)
                sizes.append(len(component))
            shapes.add(tuple(sorted(sizes)))
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            j = bit.bit_length()-1
            visit(indices + (j,), remaining & allowed[j], short_sides | containing[j],
                  q + sum((triples[i] & triples[j]) == 0 for i in indices))

    visit((), (1 << len(triples))-1, 0, 0)
    assert count == 231_577
    assert strict == {(0, 0): 1, (2, 1): 280, (3, 2): 840, (4, 2): 5040,
                      (5, 3): 10080, (6, 3): 3360, (8, 4): 840}
    assert shapes == {(), (2,), (3,), (2, 2), (2, 3), (2, 2, 2), (2, 2, 2, 2)}
    print(f"All {count:,} labelled packings: verified two-short cuts = 2q.")
    print("Packings without isolated directions:", dict(sorted(strict.items())))

    for size, degree, total, expected in ((8, 4, 512, 76), (7, 3, 128, 2)):
        assert sum((-1)**i * comb(size, i) * (total // 4**i)
                   for i in range(degree+1)) == expected
        for matches in range(1, size+1):
            assert sum((-1)**i * comb(matches, i) for i in range(degree+1)) == (
                (-1)**degree * comb(matches-1, degree)
            )
    print("Point and symbol count binomial identities verified.")


if __name__ == "__main__":
    check_literal_patch()
    check_counts_and_packings()
