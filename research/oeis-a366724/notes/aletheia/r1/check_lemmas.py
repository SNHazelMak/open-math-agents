"""Numerical check of every lemma in gen_opus.md for all k <= K (argv[1]).
Index language: points m = 0..N, N = T(k-1)+1, gap g(m) (m=1..N), position p(m).
Every AP is enumerated as a prefix of the forward-maximal AP from its first point."""
import sys
T=lambda n:n*(n+1)//2
def setup(k):
    K=k+1; N=T(k-1)+1
    rho=[0]*(N+1)   # row of gap m
    r=1
    for m in range(1,N+1):
        while not (T(r-1)<m<=T(r)): r+=1
        rho[m]=r
    g=[0]+[K-rho[m] for m in range(1,N+1)]
    p=[0]*(N+1)
    for m in range(1,N+1): p[m]=p[m-1]+g[m]
    rp=[0]*(N+1)    # r+ of point m
    r=1
    for m in range(N+1):
        while not (T(r-1)<=m<T(r)): r+=1
        rp[m]=r
    return K,N,g,p,rp
fails={}
def F(name,info):
    fails.setdefault(name,[]).append(info)
cnt=0
Kmax=int(sys.argv[1])
for k in range(2,Kmax+1):
    K,N,g,p,rp=setup(k)
    Gr=lambda y:K-y
    # L0: g nonincreasing, g>=1, row formula, last gap 1
    for m in range(1,N):
        if g[m]<g[m+1]: F('L0',k)
    if g[N]!=1: F('L0last',k)
    for y in range(1,k):
        for s in range(0,y+1):
            S=sum(i*(K-i) for i in range(y))
            if p[T(y-1)+s]!=S+s*(K-y): F('L0pos',(k,y,s))
    idx={p[m]:m for m in range(N+1)}
    for a in range(N+1):
        for b in range(a+1,N+1):
            d=p[b]-p[a]
            # forward maximal AP from a
            A=[a]; x=p[a]+d
            while x in idx: A.append(idx[x]); x+=d
            if A[1]!=b: continue   # each (a,d) once: b must be next point
            r0=rp[a]; G0=Gr(r0); R=r0-1; mu=-(-d//G0)
            if d<G0: F('dgeG0',(k,a,d))
            # iterate prefixes
            for L in range(1,len(A)):
                cnt+=1
                AP=A[:L+1]
                n=[AP[i]-AP[i-1] for i in range(1,L+1)]
                # L1 on consecutive windows
                for i in range(1,L):
                    if n[i]<n[i-1]: F('L1',(k,AP))
                    if g[AP[i-1]+1]>g[AP[i]+1] and n[i]<=n[i-1]: F('L1strict',(k,AP))
                P={}
                for m in AP: P[rp[m]]=P.get(rp[m],0)+1
                x_end=rp[AP[-1]]
                # L3
                if d==1 and L>1: F('L3a',(k,AP))
                if d>=2 and P.get(k,0)>1: F('L3b',(k,AP))
                heavy=[z for z in P if P[z]>=2]
                for z in heavy:
                    if z<k:
                        G=Gr(z)
                        if d%G: F('L2div',(k,AP,z))
                        if (P[z]-1)*d>(z-1)*G: F('L2bound',(k,AP,z))
                # L4 no-skip
                for y in range(r0+1,x_end):
                    if y<=k-1 and y*Gr(y)>d and P.get(y,0)==0: F('L4',(k,AP,y))
                # L5 transitions
                tau={}
                for y in sorted(P):
                    lam=max(m for m in AP if rp[m]==y)
                    j=AP.index(lam)
                    if j<L:
                        tau[y]=AP[j+1]-lam
                        if tau[y]*Gr(y)<d: F('L5a',(k,AP,y))
                ys=sorted(tau)
                for i in range(len(ys)-1):
                    if tau[ys[i]]>=tau[ys[i+1]]: F('L5b',(k,AP,ys))
                for z in P:
                    if 2<=z<k and (z-1) in tau:
                        if tau[z-1]*Gr(z)>=d: F('L5c',(k,AP,z))
                # entered heavy rows
                for z in heavy:
                    if z<k and AP[0]<T(z-1):
                        G=Gr(z)
                        if not z>=G+1: F('L6',(k,AP,z))
                        if not AP[0]>=T(G): F('L7',(k,AP,z))
                        if not G<=mu: F('L8',(k,AP,z))
                        if not G<=R: F('L7b',(k,AP,z))
                        if not 2<=G: F('G2',(k,AP,z))
                        if (z-1)*G>R*G0: F('L9term',(k,AP,z))
                if d>=2:
                    s=sum(P[z]-1 for z in heavy)
                    if sum((z-1)*Gr(z) for z in heavy)>R*d: F('L9sum',(k,AP))
                    if s>R: F('L9KL',(k,AP))
                    if not L+1<=x_end: F('L10rows',(k,AP))
                if AP[-1]<T(L): F('L10',(k,AP))
    print('k',k,'done',flush=True) if k%10==0 else None
print('APs checked',cnt)
print('failures:',{k:len(v) for k,v in fails.items()})
for kk,v in fails.items(): print(kk,v[:3])

