import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
best=None; cnt=0
for k in range(2,int(sys.argv[1])+1):
    K=k+1
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    rp=[]
    r=1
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
            stays=sum(v-1 for v in c.values())
            r0=rp[ind[0]]
            sl=r0-1-stays; cnt+=1
            if sl<0: print('VIOL',k,d,ind)
            hv=sum(1 for v in c.values() if v>=2)
            if hv>=2 and (best is None or sl<best[0]): best=(sl,k,d,r0,sorted(c.items()),ind)
print('APs',cnt,'tightest multi-heavy',best)
