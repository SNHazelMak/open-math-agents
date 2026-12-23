from tree import run
from math import gcd
res=run(80,5)
for (q,d,digs,xn,yn,R,c0,u0) in res:
    if d<2: continue
    p=R.numerator; r=R.denominator; G=gcd(p,c0); ps=p//G
    print(q,digs,'R=',R,'c0=',c0,'u=',u0,'p*=',ps,'b1=',digs[0], 'q+4=',q+4, 'ps|u?', u0%ps==0 if ps>0 else None)
