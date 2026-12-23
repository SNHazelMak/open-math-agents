import sys
from math import gcd, isqrt
from functools import reduce
from fractions import Fraction as Fr
Q=int(sys.argv[1]); DEP=int(sys.argv[2])
def red(F):
    g=reduce(gcd,F); 
    if F[0]<0: g=-g
    return tuple(v//g for v in F)
def floorx(F):
    A,B,C=F; r=isqrt(B*B+4*A*C); return (B+r)//(2*A)
res=[]
for q in range(1,Q+1):
    D=q*q+4*q
    if isqrt(D)**2==D: continue
    root=(1,q,q)
    stack=[(root,q,0,())]
    while stack:
        F,maxb,d,word=stack.pop()
        if d>=DEP: continue
        fx=floorx(F)
        for b in range(1,min(maxb,fx)+1):
            if d==0 and b==q: continue
            A,B,C=F
            P=red((C,b*(2*C-B),b*b*(A+B-C)))
            if P[0]+P[1]-P[2]<=0 and not (P[1]==2*P[2]): continue
            assert floorx(P)==b
            w=(b,)+word
            if P[1]==2*P[2] and d+1>=2:
                A2,B2,C2=P
                m=1
                c2=C2;dd=2
                while dd*dd<=c2:
                    while c2%(dd*dd)==0: c2//=dd*dd; m*=dd
                    dd+=1
                res.append((Fr(A2,2*m),q,w,P,m))
            stack.append((P,b,d+1,w))
res.sort()
print(len(res))
for r in res[:15]: print(float(r[0]),r[1],r[2],r[3])
sm=[r for r in res if r[3][0]**2<=4*r[3][2]]
print('A^2<=4C nodes',len(sm),[(r[1],r[2],r[3]) for r in sm])

