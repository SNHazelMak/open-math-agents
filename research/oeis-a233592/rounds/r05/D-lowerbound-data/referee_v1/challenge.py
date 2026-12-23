"""Targeted L=6 challenge to C5; no bounds on b3,b4,b5."""
from collections import Counter
from math import gcd
from sys import argv

def search(limit):
    counts = Counter()
    for x in range(2,limit+1):
        for z in range(1,x):
            low = max(x,z*x//(x-z)+1)
            high = z*(2*x+1)//(x-z)
            for y in range(low,high+1):
                v,r = divmod(z*y*(x+1), (x-z)*y-z*x)
                if r:
                    continue
                assert v>=y
                counts['triples']+=1
                W = y*(x+1)+x
                V = v*W+y*(x+1)
                for m in range(1,x+1):
                    counts['heads']+=1
                    p = m*x*y*v
                    gam = m*V
                    ap = gam+x*(v*(y+1)+y)
                    assert gam*z == p*(z+1)
                    if (2*ap*v*m*W)%p:
                        continue
                    counts['integral_h']+=1
                    gcd0 = gcd(z*ap,p)
                    n,d = z*ap//gcd0,p//gcd0
                    K = 2*z*n*d
                    maxR = K//(v*(gam+m*W))
                    for R in range((-n*n-1)%(d*d)+1, maxR+1,d*d):
                        counts['possible_R']+=1
                        g,r = divmod(K,R)
                        if r:
                            continue
                        e,r = divmod(g-v*m*W,gam)
                        if r or e<v or (2*ap*g)%p:
                            continue
                        t,r = divmod(2*e*ap*gam,p)
                        q = 2*ap*g//p
                        assert not r and e<=t<q
                        assert (z+1)**2*ap*(ap*g+2*p)%(g*gam*gam)==0
                        counts['counterexamples']+=1
                        print('counterexample',m,x,y,v,e,t,q,z)
    print('b2 <=',limit,dict(counts))

if __name__=='__main__':
    search(int(argv[1]))
