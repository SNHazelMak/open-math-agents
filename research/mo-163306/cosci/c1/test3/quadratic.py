"""Quadratic-map search: x,y,u,... common; b,c for M; a for N.
All functions represented as integers, one bit per vector. Extra parameter
'free' adds independent [a,b],[a,c] values to split the mixed coefficients.
"""
from itertools import product
from functools import lru_cache
from collections import defaultdict
import sys

n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
m = 1 << n
mask = (1 << m) - 1
x, y, u, *extra = L = [sum(1 << j for j in range(m) if j >> i & 1) for i in range(n)]
xy = x & y
lin = [0]
for v in L:
    lin += [v ^ z for z in lin]
aff = lin + [v ^ mask for v in lin]
def pack(*v):
    return sum(q << (i*m) for i, q in enumerate(v))

@lru_cache(None)
def score(q, k):
    # Walsh transform at zero gives sign, and the polar rank gives degree.
    rows = set([0])
    for i in range(k):
        v = 1 << i
        r = sum((((q >> (v ^ (1 << j))) ^ (q >> v) ^ (q >> (1 << j))) & 1) << j for j in range(k))
        if r not in rows:
            rows.update([z ^ r for z in rows])
    w = (1 << k) - 2*q.bit_count()
    return 3*len(rows) + (w>0) - (w<0)

def fs(k,*qs):
    chars = [0]
    for q in qs:
        chars += [a ^ q for a in chars]
    return tuple(sorted(score(q,k) for q in chars))

@lru_cache(None)
def gprofiles(i,j,l1,l2,free):
    # G direction d: common, a, d, a+d. i,j are changes in p,r on d.
    a = pack(0,mask,0,mask)
    ad = pack(0,0,0,mask)
    p = pack(xy,xy^l1,xy^i,xy^l1^i)
    q = pack(u,u^l2,u,u^l2)
    r = pack(0,0,j,j)
    out = defaultdict(list)
    for h in range(1 if free else 8):
        arg = [p^(ad if h&1 else 0),q^(ad if h&2 else 0),r^(ad if h&4 else 0),a]
        if free:
            arg.append(ad)
        out[fs(n+2,*arg)].append(h)
    return out

def run():
    targets = defaultdict(list)
    for l1,l2 in product(lin,lin[1:]):
        f = fs(n+1,pack(xy,xy^l1),pack(u,u^l2),pack(0,mask))
        targets[f].append((l1,l2))
    options = [(i,j) for i,j in product(aff,repeat=2) if (mask & ~(u | (xy^i) | j)).bit_count() == m//8]
    print(n, len(options),len(targets),flush=True)
    hits = 0
    for (i,j),(k,l) in product(options,repeat=2):
        for b,c in product([0,mask],repeat=2):
            o,t = i^k^b,j^l^c
            if (o,t) not in options:
                continue
            f = fs(n+2,pack(xy,xy^i,xy^k,xy^o),pack(u,u,u,u),pack(0,j,l,t))
            if f not in targets:
                continue
            hits += 1
            for l1,l2 in targets[f]:
                for free in [False,True]:
                    A = gprofiles(i,j,l1,l2,free)
                    B = gprofiles(k,l,l1,l2,free)
                    if A.keys().isdisjoint(B): continue
                    C = gprofiles(o,t,l1,l2,free)
                    for g in A.keys() & B.keys() & C.keys():
                        for h1,h2 in product(A[g],B[g]):
                            if h1^h2 in C[g]:
                                print("solution",hits,list(map(aff.index,[i,j,k,l,o,t,l1,l2])),h1,h2,free,f,g)
                                return
    print("count",hits,"none")

if __name__=="__main__":
    run()
