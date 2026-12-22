import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
bad=0; tot=0; ex=[]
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
            if d<2: continue
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            c=Counter(rp[m] for m in ind)
            r0=rp[ind[0]]; R=r0-1; G0=K-r0
            hv=[z for z in c if c[z]>=2]
            if not hv: continue
            if any(d==K-z for z in hv): continue  # v=1
            tot+=1
            lhs=sum((z-r0)*(K-z) for z in hv); rhs=R*(d-sum(K-z for z in hv))
            if lhs>rhs:
                bad+=1
                if len(ex)<12: ex.append((k,d,r0,[(z,c[z]-1,K-z) for z in sorted(hv)]))
print(tot,bad); print(ex)
