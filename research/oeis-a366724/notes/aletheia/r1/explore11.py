import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
out=Counter(); ex={}
for k in range(2,int(sys.argv[1])+1):
    K=k+1
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    rp=[]; r=1
    for m in range(n):
        while not (T(r-1)<=m<T(r)): r+=1
        rp.append(r)
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            c=Counter(rp[m] for m in ind)
            r0=rp[ind[0]]
            for z,cz in c.items():
                if cz>=2 and z>r0 and z<k:
                    G=K-z
                    key=(r0<=G, r0<G+0)
                    out[(r0<=G)]+=1
                    if r0<=G and len(ex)<15: ex[(k,d,z)]=(r0,G,sorted(c.items()))
print(out); print(ex)
