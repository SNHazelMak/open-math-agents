"""Exhaust all triples of antipodal pairs, including nonadjacent pairs."""

from collections import Counter
from itertools import combinations


CUTS = tuple(s for s in range(128) if s.bit_count() == 4)
assert len(CUTS) == 35


def four_fibre_ok(words):
    return all(((a ^ b) | (a ^ c)).bit_count() >= 5
               for a, b, c in combinations(words, 3))


def main():
    types = set()
    good_types = set()
    for k in range(2, 9):
        f = (1 << k) - 1
        # A representative for each unordered pair has last active bit zero.
        reps = range(1 << (k - 1))
        edge = {a for a in reps if a and any((s & f) in (a, f ^ a) for s in CUTS)}
        counts = Counter()
        for a, b in combinations(reps[1:], 2):
            sides = (a, b, a ^ b)
            e = sum(t in edge for t in sides)
            cells = tuple(sorted(v.bit_count() for v in
                                 (a & b, a & (f ^ b), (f ^ a) & b, f ^ (a | b))))
            admissible = four_fibre_ok((0, f, a, f ^ a, b, f ^ b))
            assert admissible == (8 - k + max(cells) <= 3)
            if e == 3:
                types.add((k, cells))
                if admissible:
                    good_types.add((k, cells))
            if not admissible:
                continue
            counts[e] += 1
            assert k >= 7
            if k == 7:
                assert e == 3
            elif not any(t.bit_count() % 2 for t in sides):
                assert (cells, e) in {((1, 1, 3, 3), 2), ((2, 2, 2, 2), 3)}
            if all(3 <= t.bit_count() <= k - 3 for t in sides):
                if k == 8 and not any(t.bit_count() % 2 for t in sides):
                    assert e == 3
        print(f"k={k}: fibre-compatible triples through 0, by edge count: {dict(sorted(counts.items()))}")
    assert len(types) == 11 and good_types == {(7, (1, 2, 2, 2)), (8, (2, 2, 2, 2))}
    print("unmarked triangle types: 11; violating: 9; survivors:", sorted(good_types))

    # A full-distance box with a square but no triangle; not a full support.
    f, a, b = 255, 0b00001111, 0b00010001
    reps = (0, a, b, a ^ b)
    words = {r ^ s for r in reps for s in (0, f)}
    assert four_fibre_ok(words) and min((s ^ t).bit_count() for s, t in combinations(words, 2)) == 2
    assert all(sum((u ^ v).bit_count() == 4 for u in reps) == 2 for v in reps)
    assert all(x ^ y ^ z in words for x, y, z in combinations(words, 3))
    print("eight-word local C4 checked (cap and rectangle closure; distance 2).")


if __name__ == "__main__":
    main()
