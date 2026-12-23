from tree import run
from math import gcd
import sys
res=run(int(sys.argv[1]),int(sys.argv[2]))
n=0;fails=[];mins=[]
for (q,d,digs,xn,yn,R,c0,u0) in res:
    if d<3 or digs[0]<2: continue
    n+=1
    p=R.numerator; D=q*(q+4)
    W=p
    g=gcd(W,D)
    while g>1:
        W//=g; g=gcd(W,D)
    mins.append((W/digs[0],q,digs,str(R),W))
    if W<=digs[0]: fails.append((q,digs,str(R),W))
mins.sort()
print('words',n,'fails',len(fails)); print(fails[:10]); print(mins[:8])
