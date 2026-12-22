import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
def rho(m):
    r=1
    while not (T(r-1)<m<=T(r)): r+=1
    return r
def rplus(m):
    r=1
    while not (T(r-1)<=m<T(r)): r+=1
    return r
best={}
for k in range(3,int(sys.argv[1])+1):
    K=k+1
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            L=len(ind)-1
            r0=rplus(ind[0])
            blocks=[]
            for i in range(1,L+1):
                r1=rho(ind[i-1]+1); r2=rho(ind[i])
                if r1==r2:
                    v=ind[i]-ind[i-1]
                    if not(blocks and blocks[-1][0]==r1 and blocks[-1][3]==i-1):
                        blocks.append([r1,v,0,i])
                    blocks[-1][2]+=1; blocks[-1][3]=i
            if len(blocks)>=2:
                SB=sum(bb[2] for bb in blocks)
                sl=r0-1-SB
                nb=len(blocks)
                if nb not in best or sl<best[nb][0]: best[nb]=(sl,k,d,r0,[(bb[0],bb[1],bb[2],K-bb[0]) for bb in blocks],ind)
for nb in sorted(best): print(nb,best[nb])
