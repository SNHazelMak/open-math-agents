import sys
from collections import Counter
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
pat=Counter(); ex={}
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
            # exclude row k
            c=Counter(rows)
            s=''
            for y in range(rows[0],rows[-1]+1):
                s+= 'E' if c[y]==0 else ('L' if c[y]==1 else 'H')
            import re
            s2=re.sub(r'L+','L',re.sub(r'E+','E',s))
            if 'H' in s2:
                pat[s2]+=1
                if s2 not in ex: ex[s2]=(k,d,[(y,c[y],K-y) for y in sorted(c)])
for p,cn in pat.most_common(): print(p,cn,ex[p])
