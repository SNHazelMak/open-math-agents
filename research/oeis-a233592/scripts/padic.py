from math import isqrt, gcd
from fractions import Fraction as F
import sys
def step(A,B,C):
    D=B*B+4*A*C
    w=(B+isqrt(D))//(2*A)
    A2,B2,C2=C+B*w-A*w*w, w*(2*A*w-B), A*w*w
    g=gcd(gcd(A2,B2),C2); return w,(A2//g,B2//g,C2//g)
def vp(x,p):
    if x==0: return 99
    v=0
    n,d=x.numerator,x.denominator
    while n%p==0: n//=p; v+=1
    while d%p==0: d//=p; v-=1
    return v
def factor(n):
    f=[];p=2
    while p*p<=n:
        while n%p==0: f.append(p); n//=p
        p+=1
    if n>1: f.append(n)
    return sorted(set(f))
KMAX=int(sys.argv[1]); STEPS=int(sys.argv[2])
stats={}
for k in range(2,KMAX):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: continue
    A,B,C=g,2*a*a,a*a; gg=gcd(gcd(A,B),C); A,B,C=A//gg,B//gg,C//gg
    tau1=F(B,A)
    ps=factor(tau1.denominator)
    orbit=[]
    for i in range(STEPS):
        tau=F(B,A); nu=F(C,A)
        orbit.append((tau,nu))
        w,(A,B,C)=step(A,B,C)
    # which primes of den(tau1) stay in den of tau or nu forever?
    pers=[p for p in ps if all(min(vp(t,p),vp(n,p))<0 for t,n in orbit)]
    key=('persist' if pers else 'none')
    stats.setdefault(key,[]).append(k)
    if not pers and len(stats[key])<8:
        print('k',k,'a',a,'g',g,'den primes',ps)
        for p in ps: print('  p',p,[ (vp(t,p),vp(n,p)) for t,n in orbit[:12]])
print({k:len(v) for k,v in stats.items()})
