import json
from math import gcd,isqrt
from h2_dfs_lib import split
def path(q,digs):
    c,u=split(q*(q+4))
    P,R,h=q,c,2*q
    g=gcd(gcd(P,R),h); P,R,h=P//g,R//g,h//g
    lim=q-1; ok=True
    for d in reversed(digs):
        K=u*R*R-P*P
        lo=(h*P)//K+1; hi=min(lim,(h*P+isqrt(h*h*R*R*u))//K)
        W=d*K-h*P; Dd=h*h+2*d*h*P-d*d*K
        if not(lo<=d<=hi and W>0 and W<=Dd): return False,None
        P,R,h=W,h*R,d*K
        g=gcd(gcd(P,R),h); P,R,h=P//g,R//g,h//g
        lim=d
    K=u*R*R-P*P
    beta=(h*P, K)
    return True,(K>h*gcd(P,R), beta, P//gcd(P,R))
for L in (5,):
    recs=json.load(open(f'../../r05/D-lowerbound-data/data-{L}.json'))['lengths'][str(L)]['records']
    ret=0;notret=0;barrier=0;betaok=0
    for r in recs[:20000]:
        dig=r['digits']; q=r['q']
        ok,info=path(q,dig[1:])
        if ok:
            ret+=1; barrier+=info[0]
            hb,K=info[1]
            if hb==dig[0]*K: betaok+=1
        else: notret+=1
    print(L,'retained',ret,'not',notret,'barrier holds',barrier,'beta==b1',betaok)
