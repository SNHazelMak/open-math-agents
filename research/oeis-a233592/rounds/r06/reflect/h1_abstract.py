# H1 first lemma, abstract form: I=(c,d,e) any positive ints, H,s>=1, B>=0, z=H*c*d*e/P integral>0
# claim: if den(lam*(lam*S+2z)/S) squarefree then d | z
from fractions import Fraction as F
from sympy import factorint
from functools import lru_cache
@lru_cache(None)
def sqf(n): return all(e==1 for e in factorint(n).values())
viol=[];checked=0;sqcases=0
R=14
for c in range(1,R+1):
  for d in range(1,R+1):
    for e in range(1,R+1):
      P=c*d*e+c*e+c*d+d*e+d; Q=c*d*e+c*e+d*e; X=c*d*e+c*e+c*d
      for H in range(1,60):
        if (H*c*d*e)%P: continue
        z=H*c*d*e//P
        for B in range(0,4):
          for s in range(1,6):
            lam=H*(B+F(X,P)); S=s*P+Q
            N=lam*(lam*S+2*z)/S
            checked+=1
            if N==0: continue
            if sqf(N.denominator):
              sqcases+=1
              if z%d: viol.append((c,d,e,H,B,s,z,N))
print('checked',checked,'squarefree-den cases',sqcases,'violations',len(viol),viol[:5])
