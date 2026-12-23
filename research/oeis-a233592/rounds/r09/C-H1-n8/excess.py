import json, sys
from collections import Counter
from local import local_ok, v
from sympy import factorint

recs = json.load(open('egypt8_out.json'))
C = Counter()
for r in recs:
    n, h, g0, e, z = r['n'], r['h'], r['g0'], r['e'], r['z']
    I = r['I']; a = r['a']; B = r['B']
    word = [a, B]+I
    ps = set()
    for d in word:
        ps |= set(factorint(d).keys())
    for p in ps:
        vz = v(z, p)
        exc = tuple(i for i, d in enumerate(word) if v(d, p) > vz)
        if not exc:
            continue
        ok = local_ok(p, n, h, g0, e, z)
        C[(exc, ok)] += 1
for key in sorted(C, key=lambda k: (-C[k])):
    print(key, C[key])
