# Backward-tree nodes x = M_w(alpha_q) (w nondecreasing, last<q), depth = len(w) >= 2.
# For nodes with Tr(x) not integral, measure den(nu)/b and den(tau)/b, b=floor(x)=w[0]. rho=2 nodes flagged.
from fractions import Fraction as F
import sys
def inv(u,D):
    n=u[0]*u[0]-u[1]*u[1]*D; return (u[0]/n, -u[1]/n)
QMAX=int(sys.argv[1]); LMAX=int(sys.argv[2])
stats={}
for q in range(2,QMAX):
    D=q*q+4*q
    def rec(r,w):
        if len(w)>=2:
            x,y=r; tau=2*x; nu=-(x*x-y*y*D)
            if tau.denominator!=1 and nu>0:
                b=w[0]
                key=len(w)
                rn=F(nu.denominator,b); rt=F(tau.denominator,b)
                s=stats.setdefault(key,[None,None,0])
                if s[0] is None or rn<s[0][0]: s[0]=(rn,q,tuple(w),tau,nu)
                if s[1] is None or rt<s[1][0]: s[1]=(rt,q,tuple(w),tau,nu)
                s[2]+=1
        if len(w)==LMAX: return
        hi = w[0] if w else q-1
        ir=inv(r,D)
        for b in range(1,hi+1):
            rec((b*(1+ir[0]), b*ir[1]), [b]+w)
    rec((F(q,2),F(1,2)),[])
for m in sorted(stats):
    s=stats[m]; print('depth',m,'nodes',s[2]); print('  min den(nu)/b',s[0]); print('  min den(tau)/b',s[1])
