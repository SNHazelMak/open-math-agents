from tree import run
from math import gcd
import sys
res=run(int(sys.argv[1]),int(sys.argv[2]))
rows=[]
for (q,d,digs,xn,yn,R,c0,u0) in res:
    if d<3: continue
    p=R.numerator; G=gcd(p,c0); ps=p//G
    rows.append((ps/digs[0],q,digs,str(R),c0,ps))
rows.sort()
print(len(rows))
for r in rows[:15]: print(r)
