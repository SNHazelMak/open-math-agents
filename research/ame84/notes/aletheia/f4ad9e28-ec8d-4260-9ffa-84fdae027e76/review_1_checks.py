"""Independent coefficient replay of the rectangle dual, using physical tuples."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

import numpy as np

CUTS = list(combinations(range(8), 4))


def turn(word):
    return (word[3] ^ 2, *word[:3], word[7] ^ 2, *word[4:7])


def orbit(word):
    values = [word]
    for _ in range(7):
        values.append(turn(values[-1]))
    assert turn(values[-1]) == word and len(set(values)) == 8
    return values


def weight(a, b):
    return sum(x != y for x, y in zip(a, b))


def monomial(a, b, c, d):
    return tuple(sorted((a, c))), tuple(sorted((b, d)))


def image(values, words):
    # Key: oriented cut equation (including its ordered row indices)
    # and orbit-variable multiplier; coefficient values are Gaussian integers.
    out = Counter()
    for (xs, ys), v in values.items():
        for (a, c), (b, d) in product(set(permutations(xs)), set(permutations(ys))):
            for (k, x), (l, y) in product(enumerate(words[a]), enumerate(words[b])):
                diff = {j for j in range(8) if x[j] != y[j]}
                if not diff or len(diff) > 4:
                    continue
                for cut in CUTS:
                    if diff.issubset(cut):
                        key = cut, tuple(x[j] for j in cut), tuple(y[j] for j in cut), c, d
                        out[key] += v * (1, 1j, -1, -1j)[(k-l) % 4]
    return Counter({k: v for k, v in out.items() if v})


def rectangle(ids, words):
    lifted, exponents = [words[ids[0]][0]], [0]
    for j in [*ids[1:], ids[0]]:
        ds = [weight(lifted[-1], w) for w in words[j]]
        assert min(ds) == 4 and ds.count(4) == 1
        k = ds.index(4)
        lifted.append(words[j][k])
        exponents.append(k)
    assert lifted[0] == lifted[-1]
    a, b, c, d, _ = lifted
    cut = tuple(j for j in range(8) if a[j] != b[j])
    assert all((a[j], b[j], c[j], d[j]) == ((a[j], b[j], b[j], a[j]) if j in cut
                                           else (a[j], a[j], c[j], c[j]))
               and a[j] != c[j] for j in range(8))
    edges = Counter()
    for i, j in zip(ids, ids[1:]+ids[:1]):
        edges[monomial(i, i, j, j)] = 1
    a, b, c, d = ids
    i, j, k, l, _ = exponents
    exponent = (i+k-j-l) % 4
    extra = {monomial(a, b, c, d): -(1, 1j, -1, -1j)[-exponent % 4],
             monomial(b, a, d, c): -(1, 1j, -1, -1j)[exponent]}
    assert image(edges, words)
    assert not image(dict(edges) | extra, words)
    return cut, exponent


def main():
    remaining = set(product(range(4), repeat=8))
    good = []
    count = 0
    for n in range(4**8):
        w = tuple((n >> (2*j)) & 3 for j in range(8))
        if w not in remaining:
            continue
        o = orbit(w)
        remaining.difference_update(o)
        count += 1
        if all(weight(w, q) > 4 for q in o[1:]):
            good.append(o)
    assert not remaining and (count, len(good)) == (8192, 5952)

    with np.load("relations.npz", allow_pickle=False) as archive:
        rectangles = archive["rect"].T.tolist()
        seen = set()
        exponents = set()
        checked = 0
        for ids in rectangles:
            a, b, *_ = ids
            w = good[a][0]
            v, = [v for v in good[b] if weight(w, v) == 4]
            cut = tuple(j for j in range(8) if w[j] != v[j])
            if cut in seen and checked >= 128:
                continue
            actual, exp = rectangle(ids, good)
            assert actual == cut
            checked += 1
            seen.add(cut)
            exponents.add(exp)
            if len(seen) == len(CUTS) and checked >= 128:
                break
        assert seen == set(CUTS) and exponents == set(range(4))
    print("Independent orbit count:", count, "orbits;", len(good), "good")
    print("Direct Gaussian coefficient check:", checked, "rectangles;",
          len(seen), "cut masks; phases", sorted(exponents))

    ns = {1: 38, 2: 1153, 3: 629, **dict.fromkeys(range(4, 9), 301)}
    h = [1]+[0]*8
    for degree, n in ns.items():
        for _ in range(n):
            for j in range(degree, 9):
                h[j] += h[j-degree]
    assert (sum((n-(k == 1))*h[8-k] for k, n in ns.items()), h[8]-1) == (
        1749749582122, 362924249093)
    p = sum(comb(8, k)*15**k for k in range(1, 5))
    assert p == 3739170
    print("Three-pair raw rows:", comb(8194, 3)**2, "columns:", p*comb(8193, 2)**2)


def check_discovery():
    from unittest.mock import patch
    import discover as d

    with np.load("relations.npz", allow_pickle=False) as reference:
        def compare(name, **arrays):
            assert name == "relations.npz" and arrays.keys() == set(reference.files)
            assert all(np.array_equal(reference[k], a) for k, a in arrays.items())
            print("Discovery archive arrays match without overwriting")

        with patch.object(d.np, "savez_compressed", compare), d.threadpool_limits(8):
            d.calc(d.constraints())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--discovery", action="store_true", help="also regenerate and compare archive arrays")
    args = parser.parse_args()
    main()
    if args.discovery:
        check_discovery()
