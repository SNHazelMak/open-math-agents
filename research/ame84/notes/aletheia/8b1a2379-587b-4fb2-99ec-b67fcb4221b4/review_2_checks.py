"""Independent six-word triangle census; no SAT construction or solve."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def census(n):
    m = n // 2
    unmarked, labelled, marked = Counter(), Counter(), Counter()
    cut_shapes = set()
    profiles = {}
    for k in range(2, n + 1):
        full = (1 << k) - 1
        off = n - k
        choices = {}
        for g in range(1, full):
            if g < (full ^ g) and 0 <= m - g.bit_count() <= off:
                choices[g] = [g | (sum(1 << i for i in T) << k)
                              for T in combinations(range(off), m - g.bit_count())]
        for a, b in combinations(choices, 2):
            c = min(a ^ b, full ^ a ^ b)
            if c not in choices:
                continue
            words = (0, full, a, full ^ a, b, full ^ b)
            cells = Counter(((a >> i) & 1, (b >> i) & 1) for i in range(k))
            typ = (k, tuple(sorted(cells[p] for p in product(range(2), repeat=2))))
            unmarked[typ] += comb(n, k)
            labelled[k] += comb(n, k)
            fibre_ok = all(((x ^ y) | (x ^ z)).bit_count() > m
                           for x, y, z in combinations(words, 3))
            assert fibre_ok == (off + max(cells.values()) < m)
            if fibre_ok:
                ds = Counter((x ^ y).bit_count() for x, y in combinations(words, 2))
                assert profiles.setdefault(typ, ds) == ds
                pairs = [{0, full}, {a, full ^ a}, {b, full ^ b}]
                coefficients = Counter()
                for i, j, g in ((0, 1, a), (1, 2, c), (2, 0, b)):
                    assert {v ^ g for v in pairs[i]} == pairs[j]
                    coefficients.update(pairs[i])
                    coefficients.subtract(pairs[j])
                assert not any(coefficients.values())
            for s, t, u in product(choices[a], choices[c], choices[b]):
                marked[k] += comb(n, k)
                # Positions are (first edge incident to root, opposite,
                # second edge incident to root).
                cut_code = Counter(sum(((v >> i) & 1) << j
                                       for j, v in enumerate((s, t, u)))
                                   + 8 * (i < k) for i in range(n))
                cut_shapes.add(tuple(cut_code[i] for i in range(16)))
    cut_types = {canonical(raw, tuple(permutations(range(3)))) for raw in cut_shapes}
    rooted_cut_types = {canonical(raw, ((0, 1, 2), (2, 1, 0))) for raw in cut_shapes}
    print(f"n={n} rooted, cut-marked labelled by k: {dict(marked)}")
    print(f"n={n} undecorated labelled by k, containing reference pair per delta: {dict(labelled)}")
    print(f"n={n} orbits: rooted cut-marked {len(rooted_cut_types)}, "
          f"unrooted cut-marked {len(cut_types)}, undecorated {len(unmarked)}")
    print("  all undecorated orbit signatures:", sorted(unmarked))
    print("  surviving orbit signatures, distances and clause counts:")
    for typ, ds in sorted(profiles.items()):
        k = typ[0]
        # Each unordered choice of the two symbols at active sites specifies a
        # box. Reference-pair incidence counts each triangle three times.
        alphabet = 2 if n == 4 else 4
        label_count = unmarked[typ] * 2 ** (k - 1) // 3
        clause_count = label_count * comb(alphabet, 2) ** k * alphabet ** (n - k)
        print(f"  {typ}: {dict(sorted(ds.items()))}; {clause_count} clauses")
    return marked, labelled, unmarked, profiles


def canonical(raw, orders):
    return min(
        tuple(raw[(i & 8) | (flip ^ sum(((i >> j) & 1) << p for j, p in enumerate(order)))]
              for i in range(16))
        for order in orders for flip in range(8)
    )


if __name__ == "__main__":
    for n in (4, 8):
        marked, labelled, unmarked, profiles = census(n)
        if n == 8:
            assert sum(marked.values()) == 428_295
            assert set(profiles) == {(7, (1, 2, 2, 2)), (8, (2, 2, 2, 2))}
        else:
            assert set(profiles) == {(4, (1, 1, 1, 1))}
