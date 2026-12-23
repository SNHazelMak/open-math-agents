"""Independent check of which local survivors need the full residue bound."""
import json
from math import gcd
from collections import Counter
from pathlib import Path
from audit import pdata, local


def simple_test(T, M, g, e):
    # Re = T mod g constrains R to a single progression; no h needed.
    u = gcd(g,e)
    if T % u:
        return False
    d = g//u
    r = (T//u)*pow(e//u,-1,d) % d or d
    for R in range(r,T//M+1,d):
        if T % R == 0 and (T//R-e) % g == 0:
            return True
    return False


for file in ('local_surv.json','local_surv_f2.json'):
    counts = Counter()
    for record in json.loads((Path('..')/file).read_text()):
        w = (record['a'],record['B'],*record['I'])
        N,h,g,e,z = pdata(w)
        assert local(N,h,g,e,z)
        T,M = 2*z*N,g*w[-1]+e
        if T < M:
            counts['crude'] += 1
        elif simple_test(T,M,g,e):
            counts['survives'] += 1
        else:
            counts['global'] += 1
    print(file,counts,flush=True)
