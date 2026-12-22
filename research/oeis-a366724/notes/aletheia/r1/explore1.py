import sys
from collections import Counter
def pts(k):
    P=[0]
    for r in range(1,k):
        for s in range(1,r+1): P.append(P[-1]+k+1-r)
    P.append(P[-1]+1); return P
T=lambda n:n*(n+1)//2
K=int(sys.argv[1])
viol=0
tight=Counter()
for k in range(2,K+1):
    P=pts(k); idx={p:i for i,p in enumerate(P)}
    for b in range(len(P)):
        for a in range(b):
            d=P[b]-P[a]; ind=[b]; x=P[b]-d
            while x in idx: ind.append(idx[x]); x-=d
            ind=ind[::-1]; L=len(ind)-1
            if ind[-1]<T(L): viol+=1
            if L>=3 and ind[-1]-T(L)<=1:
                n=[ind[i+1]-ind[i] for i in range(L)]
                if len(set(n))>1 and k<=14: tight[(k,tuple(ind),d,tuple(n))]+=1
print('viol',viol)
for t in list(tight)[:60]: print(t)
