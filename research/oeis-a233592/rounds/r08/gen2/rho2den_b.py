# rho=2 nodes x_1 = R + sqrt(R^2+R) in backward tree of alpha_q: word (b_1..b_{L}) nondecreasing, b_L<q.
# condition (i): N(2x_1+1)=1 ; R = rational part of x_1. (ii) <=> d <= 2*sq(n), R=n/d.
from fractions import Fraction as F
import sys
def mul(u,v,D): return (u[0]*v[0]+u[1]*v[1]*D, u[0]*v[1]+u[1]*v[0])
def inv(u,D):
    n=u[0]*u[0]-u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
def chain(q,digs):
    D=q*q+4*q
    r=(F(q,2),F(1,2))
    for b in reversed(digs):
        ir=inv(r,D); r=(b*(1+ir[0]), b*ir[1])
    return r,D
def sq(n):
    s=1;p=2;m=n
    while p*p<=m:
        e=0
        while m%p==0: m//=p;e+=1
        s*=p**(e//2); p+=1
    return s
QMAX=int(sys.argv[1]); LMIN=int(sys.argv[2]); LMAX=int(sys.argv[3])
best=None; cnt=0
for q in range(2,QMAX):
    def rec(prefix,lo):
        global best,cnt
        if len(prefix)>=LMIN:
            r,D=chain(q,prefix); x,y=r
            if (2*x+1)**2-4*y*y*D==1:
                n,d=x.numerator,x.denominator
                cnt+=1
                ratio=F(d,2*sq(n))   # (ii) needs ratio<=1
                ratio2=F(d*d,4*n)     # weaker: (ii) => ratio2<=1
                if best is None or ratio2<best[0]: best=(ratio2,q,tuple(prefix),x,ratio)
                if prefix[0]>=2: print(q,prefix,'R=',x,'d/(2sq n)=',float(ratio),'d^2/4n=',float(ratio2),'d/b1=',d/prefix[0])
        if len(prefix)==LMAX: return
        for b in range(lo,q): rec(prefix+[b],b)
    rec([],1)
print('count',cnt,'min d^2/(4n)',best)
