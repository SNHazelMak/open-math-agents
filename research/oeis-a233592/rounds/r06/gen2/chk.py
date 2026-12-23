from tree import run
from math import gcd
import sys
Q=int(sys.argv[1]); DEP=int(sys.argv[2])
res=run(Q,DEP)
cnt=0; worst=None
for (q,d,digs,xn,yn,R,c0,u0) in res:
    if d<2: continue
    cnt+=1
    p=R.numerator; G=gcd(p,c0); ps=p//G
    ratio=ps/digs[0]
    if worst is None or ratio<worst[0]: worst=(ratio,q,digs,R,c0,ps)
    if ps<=digs[0]: print('II-HOLDS',q,digs,R)
print('count',cnt,'worst p*/b1',worst)
