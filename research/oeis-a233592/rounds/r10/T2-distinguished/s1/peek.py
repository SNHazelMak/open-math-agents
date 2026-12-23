import json
from math import gcd
from pathlib import Path
from sympy import factorint
from divtest import pdata, SRC

recs = json.loads((SRC / 'local_surv.json').read_text())[:25]
for r in recs:
    w = (r['a'], r['B'], *r['I'])
    N, h, g, e, z = pdata(w)
    T = 2 * z * N
    print(w, 'z', z, 'g', factorint(g), 'e', e, 'eps', g - e, 'gcd(e,g)', gcd(e, g),
          'T', factorint(T), 'T mod g', T % g, 'h', factorint(h))
