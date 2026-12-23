# backward chain: r_N = alpha_q ; r_{i} = b_i (1 + 1/r_{i+1}); elements x+yS in Q(S), S^2=D=q^2+4q
from fractions import Fraction as F
from math import isqrt
import sys, itertools
def mul(u,v,D): return (u[0]*v[0]+u[1]*v[1]*D, u[0]*v[1]+u[1]*v[0])
def inv(u,D):
    n=u[0]*u[0]-u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
def chain(q,digs):
    D=q*q+4*q
    r=(F(q,2),F(1,2))
    for b in reversed(digs):
        ir=inv(r,D); r=(b*(1+ir[0]), b*ir[1])
    return r,D
def minimal_a(n):
    a=1;p=2;m=n
    while p*p<=m:
        e=0
        while m%p==0: m//=p; e+=1
        a*=p**((e+1)//2); p+=1
    if m>1: a*=m
    return a
QMAX=int(sys.argv[1]); L=int(sys.argv[2])
found=0
for q in range(2,QMAX):
    # digits b_1<=...<=b_{L} < q  (word after b_0), last digit < q
    def rec(prefix,lo):
        global found
        if len(prefix)==L:
            r,D=chain(q,prefix)
            x,y=r
            if (2*x+1)**2-4*y*y*D==1:
                n,d=x.numerator,x.denominator
                am=minimal_a(n)
                ok= am*d<=2*n
                print('q',q,'digits',prefix,'x=',x,'a_min',am,'bound 2x=',float(2*x),'INTEGER' if ok else '')
                found+=1
            return
        for b in range(lo,q):
            rec(prefix+[b],b)
    rec([],1)
print('found',found)
