"""Remaining length-four n=2 possibilities after the proof in referee_v1.md."""
from fractions import Fraction as F
from math import isqrt

for d, bound in [(1,18),(2,16)]:
    for z in range(2,bound+1):
        if bound%z:
            continue
        h=z-1
        s=F(h*(h+3),d)-2
        q=2*(s+1)**2/z-2
        r=(2*s-d)*(s+1)/z**2
        t=q-h
        print(d,h,s,r,t,q)
        if not (1<=s<=r<=t<q and all(x.denominator==1 for x in (s,r,t,q))):
            continue
        s,r,t,q=map(int,(s,r,t,q))
        U=s*(s+2)
        V=r*(s+1)+s
        assert 2*U*V==s*q*(q+3) and t*s*(q+2)==2*r*U*(s+1)
        D=q*(q+4)
        c=max(i for i in range(1,isqrt(D)+1) if D%(i*i)==0)
        u=D//(c*c)
        print('verified branch',s,s,r,t,q,'u',u)
        assert u>=(s+1)**2
