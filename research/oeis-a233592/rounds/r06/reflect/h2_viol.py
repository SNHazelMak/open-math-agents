from fractions import Fraction as F
from math import gcd, isqrt
from h2_dfs_lib import split
q=722; digs=(8,16,684)
c,u=split(q*(q+4)); print('c,u',c,u)
P,R,h=q,c,2*q
g=gcd(gcd(P,R),h); P,R,h=P//g,R//g,h//g
lim=q-1
for d in reversed(digs):
    K=u*R*R-P*P
    W=d*K-h*P; Dd=h*h+2*d*h*P-d*d*K
    lo=(h*P)//K+1; hi=min(lim,(h*P+isqrt(h*h*R*R*u))//K)
    print('d',d,'range',lo,hi,'W',W,'D',Dd, 'W<=D',W<=Dd)
    P,R,h=W,h*R,d*K
    g=gcd(gcd(P,R),h); P,R,h=P//g,R//g,h//g
    lim=d
K=u*R*R-P*P
print('final P,R,h,K',P,R,h,K,'h*gcd',h*gcd(P,R),'barrier K>h*gcd?',K>h*gcd(P,R))
beta=F(h*P,K); amin=P//gcd(P,R)
print('beta',beta,'a_min',amin)
