import sys
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
K=int(sys.argv[1])
best={}
for k in range(2,K+1):
    P=pts(k); idx={p:i for i,p in enumerate(P)}
    for b in range(len(P)):
        for a in range(b):
            d=P[b]-P[a]; ind=[b]; x=P[b]-d
            while x in idx: ind.append(idx[x]); x-=d
            ind=ind[::-1]; L=len(ind)-1
            n=[ind[i+1]-ind[i] for i in range(L)]
            if len(set(n))>1:
                sl=ind[-1]-T(L)
                if L not in best or sl<best[L][0]: best[L]=(sl,k,tuple(ind),d,tuple(n))
for L in sorted(best): print(L,best[L])
