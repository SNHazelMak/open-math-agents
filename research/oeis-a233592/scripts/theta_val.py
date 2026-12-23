from math import isqrt, gcd
from fractions import Fraction as F
import sys
def vp(x,p):
    if x==0: return 99
    v=0;n,d=x.numerator,x.denominator
    while n%p==0: n//=p; v+=1
    while d%p==0: d//=p; v-=1
    return v
KMAX=int(sys.argv[1]); STEPS=int(sys.argv[2])
PR=[3,5,7,11,13]
pos={p:0 for p in PR}; ex={p:[] for p in PR}
for k in range(2,KMAX):
    a=isqrt(k)
    if a*a==k: continue
    phi=F(0); th=F(1)
    for i in range(STEPS):
        # x = phi + th*sqrt(k); floor
        # x = phi + th*sqrt k ; compute floor exactly: floor of (n1 + n2 sqrt k)/d
        d=phi.denominator*th.denominator//gcd(phi.denominator,th.denominator)
        n1=phi*d; n2=th*d
        n1=int(n1); n2=int(n2)
        # floor((n1 + n2*sqrt(k))/d), n2>0
        s=isqrt(n2*n2*k)  # floor(n2 sqrt k)
        w=(n1+s)//d
        # E = |N(x-w)| = th^2 k - (phi-w)^2 sign: N(x-w)=(phi-w)^2 - th^2 k <0
        E=th*th*k-(phi-w)**2
        # x_{i+1} = w(x'-w)/N(x-w) = w(phi - w - th sqrt k)/(-E)
        phi, th = -w*(phi-w)/E, w*th/E
        for p in PR:
            if vp(th,p)>0:
                pos[p]+=1
                if len(ex[p])<3: ex[p].append((k,i+1,w,vp(th,p)))
print(pos); print(ex)
