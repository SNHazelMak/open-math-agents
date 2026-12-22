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
worst=defaultdict(lambda:-99)
for k in range(2,K+1):
    P=pts(k); idx={p:i for i,p in enumerate(P)}; n=len(P)
    rp=[rplus(m) for m in range(n)]
    for b in range(n):
        for a in range(b):
            d=P[b]-P[a]
            if P[a]-d in idx: continue  # a is the first point
            ind=[a]; x=P[a]+d
            while x in idx: ind.append(idx[x]); x+=d
            # for each prefix ending in row r with >=2 pts in row r
            for L in range(1,len(ind)):
                r=rp[ind[L]]
                if rp[ind[L-1]]==r:
                    G=k+1-r; v=d//G
                    cnt=L+1
                    # slack r - cnt
                    key=v if v<6 else 6
                    worst[key]=max(worst[key],cnt-r)  # how close to r
                    if v>=2 and cnt-r> -2: print('close',k,ind[:L+1],d,G,r)
print(dict(worst))
