from fractions import Fraction as F
from math import gcd, isqrt, sqrt
def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def node(q,word):
    D=q*q+4*q
    u,v=F(q,2),F(1,2)
    for b in reversed(word):
        n=u*u-v*v*D; iu,iv=u/n,-v/n
        u,v=b*(1+iu),b*iv
    return u,v,D
def check(q,word):
    u,v,D=node(q,word)
    tau=2*u; nu=-(u*u-v*v*D)
    rho2 = (tau==2*nu)
    # R = S x/(1+x): rational iff rho2
    den=(1+u)**2-v*v*D
    ru=u*(1+u)-v*v*D; rv=v*(1+u)-u*v
    R = rv*D/den if ru==0 else None
    return rho2,R
best=[]
for b in range(1,400):
    q=2*b*(b+2)**2; t=2*b*(b+1)*(b+2)
    w=(b,b,b,t)
    r2,R=check(q,w)
    if not r2: print('family breaks at',b); break
    p=R.numerator
    D=q*(q+4)
    G=1
    for l,e in factor(p).items():
        vD=0;DD=D
        while DD%l==0: DD//=l; vD+=1
        G*=l**min(e,vD//2)
    ps=p//G
    best.append((ps/b,b,str(R),ps))
    if ps<=b: print('II HOLDS?!',b,q,w,R,ps)
best.sort(); print(best[:10])
