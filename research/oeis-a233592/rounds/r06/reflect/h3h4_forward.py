# H3 (unit ceiling) and H4 (UV>=3) on real orbits of sqrt k
import sys
from math import gcd, isqrt
from fractions import Fraction as F
KMAX=int(sys.argv[1]); IMAX=int(sys.argv[2])
h3_viol=[]; h4_viol=[]; h3_checked=0; h4_checked=0; h3_min=None; h4min={}
for k in range(2,KMAX+1):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: continue
    Q1=F(4*a*a,g)
    A,B,C=1,0,k
    for i in range(0,IMAX):
        Dl=B*B+4*A*C
        b=(B+isqrt(Dl))//(2*A)
        Dn=C+B*b-A*b*b
        Mm=2*A*b-B
        # H4 at index i>=1
        if i>=1:
            U=A//gcd(A,B*B)
            V=Dn//gcd(Dn,b*Mm)
            h4_checked+=1
            if U*V<3:
                h4_viol.append((k,i,U,V))
            h4min[i]=min(h4min.get(i,99),U*V)
        # H3 at index i>=2
        if i>=2:
            Q=F(B*B,A*C)
            if Q>Q1:
                h3_checked+=1
                den=Q.denominator
                if den<3: h3_viol.append((k,i,Q,Q1,den))
        nA,nB,nC=Dn,b*Mm,A*b*b
        gg=gcd(gcd(nA,nB),nC)
        A,B,C=nA//gg,nB//gg,nC//gg
        if A>10**3000: break
print('H4 checked',h4_checked,'viol',len(h4_viol),h4_viol[:10])
print('H4 min by index',sorted(h4min.items())[:12])
print('H3 checked',h3_checked,'viol',len(h3_viol),h3_viol[:10])
