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
res=defaultdict(lambda:10**9)
ex={}
for k in range(3,int(sys.argv[1])+1):
    K=k+1
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    rp=[rplus(m) for m in range(n)]
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            rows=[rp[m] for m in ind]
            for q in range(1,len(ind)):
                r=rows[q]
                if r>=k: continue
                if rows[q-1]<r and q+1<len(ind) and rows[q+1]==r:
                    # entry into heavy row r at index ind[q]
                    G=K-r; v=d//G; s=ind[q]-T(r-1)
                    Nbefore=q
                    c=T(r-1)-ind[q-1]
                    slack=(r-1)-Nbefore - ((r-1-s)//v)
                    key=(min(v,9))
                    if slack<res[key]: res[key]=slack; ex[key]=(k,d,G,v,s,c,r,Nbefore,rows[:q+2])
for kk in sorted(res): print(kk,res[kk],ex[kk])
