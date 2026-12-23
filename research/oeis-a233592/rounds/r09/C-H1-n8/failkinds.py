import json, sys
from collections import Counter
from local import local_ok, v
from sympy import factorint

recs = json.load(open('egypt8_out.json'))
C = Counter(); C2 = Counter()
for r in recs:
    n, h, g0, e, z = r['n'], r['h'], r['g0'], r['e'], r['z']
    I = r['I']; a = r['a']; B = r['B']
    word = [a, B]+I
    for p in factorint(2*z*h*g0):
        if local_ok(p, n, h, g0, e, z):
            continue
        typ = ('h' if h % p == 0 else '')+('g' if g0 % p == 0 else '')+('z' if (2*z) % p == 0 else '')
        divs = tuple(i for i, d in enumerate(word) if d % p == 0)
        divs1 = tuple(i for i, d in enumerate(word) if (d+1) % p == 0)
        C[(typ, divs, divs1)] += 1
    # record-level: does it fail at some prime not dividing 2z?
    fl = [p for p in factorint(2*z*h*g0) if not local_ok(p, n, h, g0, e, z)]
    C2[('fail_non2z', any((2*z) % p for p in fl)), ('fail_any', bool(fl))] += 1
for k in sorted(C, key=lambda k: -C[k])[:60]:
    print(k, C[k])
print(C2)
