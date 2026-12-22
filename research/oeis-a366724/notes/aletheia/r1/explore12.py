import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
best={}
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
            hv=[(z,c[z]-1,K-z) for z in sorted(c) if c[z]>=2]
            if len(hv)<2: continue
            r0=rp[ind[0]]; R=r0-1
            S=sum(h[1] for h in hv)
            G0=K-r0
            key=tuple(h[2] for h in hv)
            ratio=S/R if R else 9
            st=(r0 in c and c[r0]>=2)
            kk=(len(hv),st)
            if kk not in best or ratio>best[kk][0]: best[kk]=(ratio,k,d,G0,R,hv)
for kk in sorted(best): print(kk,best[kk])
