"""Independent integer/Fraction replay; party averages are formal orbit coordinates."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json


def orbit(words):
    return min(tuple(sorted(tuple(v[w[u[j]]] for j in range(3)) for w in words))
               for u, v in product(S3, repeat=2))


S3 = list(permutations(range(3)))
out, kinds = Counter(), Counter()
with open("control.json") as f:
    for coefficient, kind, ports, *indices in json.load(f):
        c = Fraction(coefficient)
        kinds[kind] += 1
        w = [S3[i] for i in ports]
        if kind == "alt":
            assert len(w) == 6
            for v in S3:
                s = 1 if v in [(0, 1, 2), (1, 2, 0), (2, 0, 1)] else -1
                out[orbit(w+[v])] += s*c
        else:
            assert len(w) == 7 and kind == "sew"
            a, b = indices
            t = sum(v[a] != b for v in w)
            assert t <= 3
            out[orbit(w)] += (2**t)*c
            # Remove the sewn pair, splice paths and append a disconnected pair.
            src = [i for i in range(3) if i != a]
            dst = [j for j in range(3) if j != b]
            rest = [tuple([dst.index(v[i] if v[i] != b else v[a]) for i in src]+[2])
                    for v in w]
            out[orbit(rest)] -= c
assert {k: v for k, v in out.items() if v} == {((0, 1, 2),)*7: 1}
print("AME(7,2): independently replayed", dict(kinds), "giving b^3")

words = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
for subset in combinations(range(4), 2):
    assert len({tuple(w[j] for j in subset) for w in words}) == 9
print("AME(4,3): all six projections bijective, X=Y=1/3 on nine words")
