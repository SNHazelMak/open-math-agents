"""All single-output Cauchy rows for right multiplication by T and by T²."""
from collections import Counter
from functools import cache
from itertools import product
from fractions import Fraction
from math import isqrt

from orbit_lp import G, histogram, histograms, trans


def all_cauchy(values, pair, label, ordinary):
    n = len(set(pair.values()))
    lookup = {h:i for i,h in enumerate(histograms(4,n))}
    local = [tuple(sorted(Counter((pair[a,a^d],trans(a)^trans(a^d))
                                  for a in range(16)).items())) for d in range(16)]
    sigs = sorted(set(local))
    kinds = [sigs.index(s) for s in local]

    @cache
    def summary(key):
        # A downward integer bound on each square root suffices to check
        # even arbitrarily weighted Cauchy cuts without rounding a float.
        tallies = [[0,0,0,0],[0,0,0,0]]
        for choices in product(*(sigs[i] for i in key)):
            cells = []; parity = 0; count = 1
            for (p,s),m in choices:
                cells.append(p); parity ^= s; count *= m
            x = values[lookup[histogram(cells,n)]]
            if x:
                y = tallies[parity]
                y[0] += count; y[1] += x*count; y[2] = max(y[2],x)
                y[3] += count*isqrt(x)
        return tallies

    cos = {}
    cycles = {}
    for ds in product(range(16), repeat=4):
        z = cos[ds] = summary(tuple(sorted(kinds[d] for d in ds)))
        # Two opposite pairs of the A cycle are positions 0 and 2, the B
        # cycle positions 1 and 3, in the chosen ordering of pairs.
        c = ds[0]^ds[2],ds[1]^ds[3]
        t = cycles.setdefault(c,[[0,0,0,0],[0,0,0,0]])
        for a,b in zip(t,z):
            a[0]+=b[0]; a[1]+=b[1]; a[2]=max(a[2],b[2]); a[3]+=b[3]
    for k,data,norm in [(1,cycles,16**6),(2,cos,16**4)]:
        worst=None; triangle=None
        for c,src in data.items():
            dst=data[tuple(v^G for v in c)]
            assert sum(y[1] for y in src)==sum(y[1] for y in dst)
            for s,(_,mass,v,_) in enumerate(src):
                if ordinary:
                    assert mass==dst[s^(k%2)][1]
                if not v: continue
                if ordinary:
                    m,total,_,lower=dst[s^(k%2)]
                else:
                    m=sum(b[0] for b in dst)
                    total=sum(b[1] for b in dst)
                    lower=sum(b[3] for b in dst)
                num=m*total; den=v*norm
                assert num>=den, (label,k,c,s,Fraction(num,den))
                assert lower**2>=den, (label,k,c,s,'triangle',Fraction(lower**2,den))
                if worst is None or num*worst[1]<worst[0]*den:
                    worst=num,den
                if triangle is None or lower**2*triangle[1]<triangle[0]*den:
                    triangle=lower**2,den
        print(f'{label}, T^{k}, {len(data)} cosets: least positive-source '
              f'Cauchy ratio floor {10000*worst[0]//worst[1]}/10000, '
              f'squared triangle ratio at least {10000*triangle[0]//triangle[1]}/10000')
