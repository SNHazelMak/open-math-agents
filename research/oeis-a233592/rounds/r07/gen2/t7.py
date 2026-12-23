import sys
from math import gcd, isqrt
from functools import reduce
from fractions import Fraction as Fr
Q=int(sys.argv[1]); DEP=int(sys.argv[2])
def red(F):
    g=reduce(gcd,F); return tuple(v//g for v in F)
def floorx(F):
    A,B,C=F; r=isqrt(B*B+4*A*C); return (B+r)//(2*A)
best={}
for q in range(1,Q+1):
    D=q*q+4*q
    if isqrt(D)**2==D: continue
    stack=[((1,q,q),q,0,())]
    while stack:
        F,maxb,d,word=stack.pop()
        if d>=DEP: continue
        fx=floorx(F)
        for b in range(1,min(maxb,fx)+1):
            if d==0 and b==q: continue
            A,B,C=F
            P=red((C,b*(2*C-B),b*b*(A+B-C)))
            if P[0]+P[1]-P[2]<=0: continue
            w=(b,)+word
            r=Fr(P[0]*P[0],P[1])  # A/tau = A^2/B
            key=(d+1, P[1]==2*P[2])
            if key not in best or r<best[key][0]: best[key]=(r,q,w,P)
            stack.append((P,b,d+1,w))
for kk in sorted(best): print(kk,float(best[kk][0]),best[kk][1:])
