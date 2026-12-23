import sympy
from clean import T_of
from fractions import Fraction as F
# L=4: find (prefix,t) with W | 2 al ga t^2 (q integer), ignoring ordering, where m does not divide 2rs
BM=int(__import__('sys').argv[1])
bad=[]; tot=0
for s in range(1,BM+1):
  for m in range(1,BM+1):
    for r in range(1,BM+1):
      al,be,ga,de=T_of([s,m,r]); E=al*de+be*ga; H=2*al*ga; G0=2*be*de
      for W in sympy.divisors(H*G0*G0):
        if W<=G0 or (W-G0)%E: continue
        t=(W-G0)//E
        if (H*t*t)%W: continue
        q=H*t*t//W; tot+=1
        P=s*m*r
        if E%P: bad.append(((s,m,r),t,q, 'sorted' if s<=m<=r else '', 'ordered' if (s<=m<=r<=t<q) else ''))
print(tot, len(bad)); 
for b in bad[:40]: print(b)
