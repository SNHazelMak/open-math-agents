# Verify the branch formulas (C3, C4, C5, C6) on all unit-branch solutions found by branchsearch for small ranges.
from fractions import Fraction as F
from clean import T_of
import branchsearch_lib as bl
checked=0
for L,BM in [(3,25),(4,30),(5,14),(6,9),(7,7)]:
    for (w,q,n) in bl.find(L,BM,4):
        pre=w[:-1]; t=w[-1]
        al,be,ga,de=T_of(pre); p=1
        for x in pre: p*=x
        E=al*de+be*ga; eps=1 if (al*de-be*ga)==p else -1
        assert al*de-be*ga==eps*p and eps==(1 if L%2==0 else -1)
        th=F(2*be*de,t)
        # (i) norm form
        X=F(E,p)-q*th/p; Y=th/p
        assert X*X+q*X*Y-q*Y*Y==1
        A,B=bl.AB(n,q); assert (X,Y)==(A,B)
        Kk=ga*t+2*de; Lam=al*t+2*be
        rho=F(al*Lam,ga*Kk)
        assert rho==F(al*be)*(al*de+th)/(ga*de*(be*ga+th))
        assert rho==q*(al*de+th)**2/(F(ga*de)**2*(q+4))
        assert rho==(q+4)*F(al*be)**2/(q*(be*ga+th)**2)
        bd2=F(be,de)**2
        if n==1 and eps==1: assert rho==bd2*F(q+4,q)
        if n==1 and eps==-1: assert rho==bd2*F(q,q+4)
        if n==2 and eps==1: assert rho==bd2*F((q+2)**2,q*(q+4)); assert 2*be*ga==p*q*(q+3)
        if n==2 and eps==-1: assert rho==bd2*F(q*(q+4),(q+2)**2); assert 2*be*ga==p*(q+1)*(q+2)
        checked+=1
print('verified',checked)
