"""Non-vacuity / tightness statistics for L6-L9 (k <= argv[1])."""
import sys
from collections import Counter
T=lambda n:n*(n+1)//2
st=Counter()
for k in range(2,int(sys.argv[1])+1):
    K=k+1; N=T(k-1)+1
    g=[0]; r=1
    for m in range(1,N+1):
        while not (T(r-1)<m<=T(r)): r+=1
        g.append(K-r)
    p=[0]
    for m in range(1,N+1): p.append(p[-1]+g[m])
    rp=[]; r=1
    for m in range(N+1):
        while not (T(r-1)<=m<T(r)): r+=1
        rp.append(r)
    idx={p[m]:m for m in range(N+1)}
    for a in range(N+1):
        for b in range(a+1,N+1):
            d=p[b]-p[a]; A=[a]; x=p[a]+d
            while x in idx: A.append(idx[x]); x+=d
            if A[1]!=b: continue
            r0=rp[a]; G0=K-r0; R=r0-1; mu=-(-d//G0)
            for L in range(1,len(A)):
                AP=A[:L+1]; P=Counter(rp[m] for m in AP)
                H=[z for z in P if P[z]>=2]
                for z in H:
                    if AP[0]<T(z-1):
                        G=K-z; st['entered']+=1
                        if z==G+1: st['L6 tight']+=1
                        if G==R: st['L7 tight G=R']+=1
                        if G==mu: st['L8 tight G=mu']+=1
                if d>=2 and H:
                    lhs=sum((z-1)*(K-z) for z in H)
                    if lhs==R*d: st['L9 sum tight']+=1
                    if sum(P[z]-1 for z in H)==R: st['KL tight']+=1
                    if any(z>r0 for z in H) and sum(P[z]-1 for z in H)==R: st['KL tight multi']+=1
print(dict(st))
