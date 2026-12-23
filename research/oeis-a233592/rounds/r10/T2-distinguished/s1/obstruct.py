"""For each survivor find which prime-power moduli q || g already obstruct: e mod q not in {sigma mod q : sigma | T}."""
import json
from math import gcd
from collections import Counter
from sympy import factorint, divisors
from divtest import pdata, SRC

C = Counter()
ex = []
for fn in ('local_surv.json', 'local_surv_f2.json'):
    for r in json.loads((SRC / fn).read_text()):
        w = (r['a'], r['B'], *r['I'])
        N, h, g, e, z = pdata(w)
        T = 2 * z * N
        D = divisors(T)
        obs = []
        for p, m in factorint(g).items():
            q = p ** m
            cls = {s % q for s in D}
            if e % q not in cls:
                obs.append((p, m, e % q, sorted(cls)[:12]))
        # pairs
        if not obs:
            C['no single pp'] += 1
            ex.append((w, factorint(g), e, factorint(T)))
        else:
            C['pp:' + ','.join(str(o[0]) for o in obs)] += 1
print(C.most_common(30))
for x in ex[:10]:
    print(x)
