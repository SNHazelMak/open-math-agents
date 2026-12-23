# H3/H4 on real orbits of the integral proxy radicands k from r05 data (large k near-miss configurations)
import json, sys
from math import gcd, isqrt
from fractions import Fraction as F
ks=set()
for L in (4,5,6,7,8,9,10):
    recs=json.load(open(f'../../r05/D-lowerbound-data/data-{L}.json'))['lengths'][str(L)]['records']
    for r in recs[::max(1,len(recs)//6000)]:
        ks.add(r['j']**2*r['u'])
print('distinct k',len(ks),'max',max(ks),flush=True)
IMAX=14
h3c=h4c=0; v3=[]; v4=[]; skipped=0
for k in sorted(ks):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: skipped+=1; continue
    Q1=F(4*a*a,g)
    A,B,C=1,0,k
    for i in range(IMAX):
        b=(B+isqrt(B*B+4*A*C))//(2*A)
        Dn=C+B*b-A*b*b; Mm=2*A*b-B
        if i>=1:
            h4c+=1
            U=A//gcd(A,B*B); V=Dn//gcd(Dn,b*Mm)
            if U*V<3: v4.append((k,i,U,V))
        if i>=2:
            Q=F(B*B,A*C)
            if Q>Q1:
                h3c+=1
                if Q.denominator<3: v3.append((k,i,Q,Q1))
        nA,nB,nC=Dn,b*Mm,A*b*b
        gg=gcd(gcd(nA,nB),nC); A,B,C=nA//gg,nB//gg,nC//gg
print('good skipped',skipped,'H4 checks',h4c,'viol',v4[:5],'H3 checks',h3c,'viol',v3[:5])
