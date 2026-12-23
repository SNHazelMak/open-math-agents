# H2: relaxed backward height barrier
import sys
from math import gcd, isqrt
def split(n):
    c=1;u=n;p=2
    while p*p<=u:
        while u%(p*p)==0: u//=p*p; c*=p
        p+=1
    return c,u
QM=int(sys.argv[1]); DEP=int(sys.argv[2])
viol={}; nodes={}; ex={}
for q in range(1,QM+1):
    c,u=split(q*(q+4))
    P,R,h=q,c,2*q
    g=gcd(gcd(P,R),h); P,R,h=P//g,R//g,h//g
    stack=[(P,R,h,q-1,0,())]
    while stack:
        P,R,h,lim,dep,digs=stack.pop()
        if dep>=DEP: continue
        K=u*R*R-P*P
        assert K>0
        lo=(h*P)//K+1
        hi=min(lim,(h*P+isqrt(h*h*R*R*u))//K)
        for d in range(lo,hi+1):
            W=d*K-h*P; Dd=h*h+2*d*h*P-d*d*K
            if not (W>0 and W<=Dd): continue
            nP,nR,nh=W,h*R,d*K
            g=gcd(gcd(nP,nR),nh); nP,nR,nh=nP//g,nR//g,nh//g
            nK=u*nR*nR-nP*nP
            nd=dep+1
            nodes[nd]=nodes.get(nd,0)+1
            if not (nK>nh*gcd(nP,nR)):
                viol[nd]=viol.get(nd,0)+1
                if nd>=2 and len(ex.setdefault(nd,[]))<5: ex[nd].append((q,(d,)+digs))
                if nd==1 and len(ex.setdefault(1,[]))<3: ex[1].append((q,(d,)+digs))
            stack.append((nP,nR,nh,d,nd,(d,)+digs))
print('nodes per depth',sorted(nodes.items()))
print('violations per depth',sorted(viol.items()))
print('examples',ex)
