# Forward real orbits of sqrt k (non-good): test candidate monotone invariants of den(tau_i), den(rho_i), A_i.
from math import isqrt, gcd
from fractions import Fraction as F
import sys
def step(A,B,C):
    D=B*B+4*A*C
    w=(B+isqrt(D))//(2*A)
    A2,B2,C2=C+B*w-A*w*w, w*(2*A*w-B), A*w*w
    g=gcd(gcd(A2,B2),C2); return w,(A2//g,B2//g,C2//g)
KMAX=int(sys.argv[1]); STEPS=int(sys.argv[2])
viol={'denTau_nondecr':0,'denRho_nondecr':0,'A_nondecr':0,'denTau>=3':0,'denTau_ge_bprev':0}
tot=0; ex={key:[] for key in viol}
for k in range(2,KMAX):
    a=isqrt(k)
    if a*a==k: continue
    g=k-a*a
    if (2*a*a)%g==0: continue
    A,B,C=1,0,k
    prev=None; bprev=None
    for i in range(STEPS):
        w,(A,B,C)=step(A,B,C)   # now (A,B,C) is form of x_{i+1}, w=b_i
        tau=F(B,A); nu=F(C,A); rho=tau/nu
        cur=(tau.denominator, rho.denominator, A)
        tot+=1
        if prev is not None:
            for key,idx in (('denTau_nondecr',0),('denRho_nondecr',1),('A_nondecr',2)):
                if cur[idx]<prev[idx]:
                    viol[key]+=1
                    if len(ex[key])<4: ex[key].append((k,i+1,prev,cur))
        if cur[0]<3:
            viol['denTau>=3']+=1
            if len(ex['denTau>=3'])<4: ex['denTau>=3'].append((k,i+1,cur))
        if bprev is not None and cur[0]<w:
            viol['denTau_ge_bprev']+=1
            if len(ex['denTau_ge_bprev'])<4: ex['denTau_ge_bprev'].append((k,i+1,cur,w))
        prev=cur; bprev=w
        if A>10**60: break
print('steps',tot); print(viol)
for key in ex: print(key, ex[key])
