import sys
from collections import defaultdict
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
def rplus(m):
    r=1
    while not (T(r-1)<=m<T(r)): r+=1
    return r
K=int(sys.argv[1])
seen=set()
for k in range(2,K+1):
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    rp=[rplus(m) for m in range(n)]
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            rows=[rp[m] for m in ind]
            # row multiset
            from itertools import groupby
            prof=[(r,len(list(g))) for r,g in groupby(rows)]
            if any(c>=2 for r,c in prof) and len(prof)>=2:
                key=(k,d,tuple(prof))
                if key not in seen:
                    seen.add(key)
                    if k in (12,13,20): print(k,'d',d,'prof(row,count) G:',[(r,c,k+1-r) for r,c in prof])
