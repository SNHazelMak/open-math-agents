from tree import run
from fractions import Fraction as F
from math import gcd
def primes(n):
    ps=[];p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:ps.append(n)
    return ps
def vp(x,p):
    x=F(x)
    if x==0: return 99
    v=0;n,d=x.numerator,x.denominator
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    return v
res=run(80,5)
tot=ok=bad=0
for (q,d,digs,xn,yn,R,c0,u0) in res:
    if d<2: continue
    for b0 in range(1,digs[0]+1):
        word=(b0,)+digs
        X=[0]*(len(word)+2); N=len(word)
        X[N]=-2; X[N+1]=1
        for n in range(N-1,-1,-1): X[n]=word[n]*(X[n+1]+X[n+2])
        # first column A,C of M
        A,B,C,D=1,0,0,1
        for b in word:
            A,B,C,D = A*b+B*1, A*b, C*b+D, C*b
        k=F(b0*b0*(q*q+4*q))/(R*R)
        lam=A*A-k*C*C
        assert 2*X[0]*X[1]==-(q+4)*(X[0]*C+X[1]*A+2*A*C), (word,q)
        assert X[0]**2-k*X[1]**2==lam*(q+4)
        for l in primes(q+4):
            if l==2: continue
            if vp(k,l)==0:
                tot+=1
                e=vp(q+4,l)//2
                if X[0]%l==0 and X[1]%l==0: ok+=1
                else: bad+=1; print('fail',q,word,l)
print('identities ok; ell-cases',tot,'ok',ok,'bad',bad)
