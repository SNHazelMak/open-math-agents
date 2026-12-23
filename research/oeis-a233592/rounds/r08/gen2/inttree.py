# Which nodes of the backward Blazys tree of alpha_q are algebraic integers?
# x_m = M_w(alpha), w nondecreasing, last < q, depth m = len(w).
from fractions import Fraction as F
import sys
from collections import Counter
def inv(u,D):
    n=u[0]*u[0]-u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
QMAX=int(sys.argv[1]); LMAX=int(sys.argv[2])
hits=Counter(); ex={}
for q in range(2,QMAX):
    D=q*q+4*q
    al=(F(q,2),F(1,2))
    def rec(r,w):
        # r = current node (x+yS), w = digits so far (front = smallest index); next digit must be <= w[0]
        if w:
            x,y=r
            tr=2*x; nm=x*x-y*y*D
            if tr.denominator==1 and nm.denominator==1:
                hits[len(w)]+=1
                if len(w)>=2 and len(ex.setdefault(len(w),[]))<12: ex[len(w)].append((q,tuple(w),tr,nm))
        if len(w)==LMAX: return
        hi = w[0] if w else q-1
        for b in range(1,hi+1):
            ir=inv(r,D)
            rec((b*(1+ir[0]), b*ir[1]), [b]+w)
    rec(al,[])
print(dict(hits))
for m in sorted(ex):
    print('depth',m)
    for e in ex[m]: print('  q',e[0],'w',e[1],'Tr',e[2],'N',e[3])
