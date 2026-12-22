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
k=int(sys.argv[1]); K=k+1
P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
rp=[rplus(m) for m in range(n)]
F=defaultdict(int)
for b in range(n):
    for a in range(b):
        d=P[b]-P[a]
        if P[a]-d in idx: continue
        ind=[a]; x=P[a]+d
        while x in idx: ind.append(idx[x]); x+=d
        for L in range(len(ind)):
            xr=rp[ind[L]]
            F[(xr,d)]=max(F[(xr,d)],L+1)
# print table: rows x, columns d
ds=sorted(set(d for _,d in F))
for x in range(1,k+1):
    row=[]
    for d in range(1,3*K):
        # max over x'<=x
        m=max([F.get((xx,d),0) for xx in range(1,x+1)])
        row.append(m)
    print(x, 'G=',K-x, ' '.join('%2d'%(x-m) if m else ' .' for m in row))
