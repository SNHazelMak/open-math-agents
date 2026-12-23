"""Independent exhaustive enumeration. From B-construct: py -B -X utf8 referee_v1\\boxes.py"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod
from functools import lru_cache
from sympy import factorint, divisors
from audit import matrix, check, vp


@lru_cache(maxsize=50000)
def factors(x):
    return tuple(factorint(x).items())


def sieve(p):
    a,b,c,d = matrix(p)
    P = prod(p)
    E, G, H = a*d+b*c, 2*b*d, 2*a*c
    g = gcd(E,G)
    e,f,h = E//g, G//g, H//gcd(g,H)
    # e*t+f divides h*f^2, and is coprime to e. Split its divisors
    # into two coprime blocks; join only matching residues modulo e.
    exps = Counter(dict(factors(h)))
    for l,r in factors(f):
        exps[l] += 2*r
    x,y = [1],[1]
    for l,r in sorted(exps.items(),key=lambda z:-z[1]):
        if not e%l:
            continue
        if len(x)>len(y):
            x,y = y,x
        x = [v*l**i for i in range(r+1) for v in x]
    index = defaultdict(list)
    for v in x:
        index[v%e].append(v)
    for u in y:
        for v in index.get((f*pow(u,-1,e))%e, ()):
            t = (u*v-f)//e
            if t<p[-1]:
                continue
            q,rem = divmod(H*t*t,E*t+G)
            if rem or q<=t:
                continue
            # Trace identifies the exponent on integral branches.
            if E%P or G%(t*P):
                yield 0,t,q
            else:
                tau = (2*E-q*(G//t))//P
                r,s,n = 2,q+2,1
                while s<tau:
                    r,s,n = s,(q+2)*s-r,n+1
                assert s==tau
                yield n,t,q


def unit(p):
    a,b,c,d = matrix(p)
    P = prod(p)
    e,rem = divmod(a*d+b*c,P)
    if rem:
        return
    for n in range(2,11):
        # t=q-(e-A_n)/B_n, so B_n divides e^2-1, by norm one.
        # A_n >= q^(n-1). Use q > last digit and the increasing recurrence
        # for B_n when n >= 3.
        lo = p[-1]+1
        if lo**(n-1)>=e:
            break
        qs = (v-2 for v in divisors(e+1) if v>=lo+2 and v<e+1) if n==2 else range(lo,isqrt(e)+1)
        for q in qs:
            B0,B = 0,1
            for _ in range(1,n):
                B0,B = B,(q+2)*B-B0
            A = B-B0
            if A+B>e:
                break
            gap,rem = divmod(e-A,B)
            if rem:
                continue
            t = q-gap
            r,rem = divmod(P*B*t,2*a*c)
            if rem or not p[-1]<=r<=t<q:
                continue
            yield n,p+(r,t),q


def units():
    anomalies = set()
    for L,D in ((5,120),(6,30),(7,14),(8,9),(9,7),(10,6)):
        count = Counter()
        best = None
        killed = 0
        for p in combinations_with_replacement(range(1,D+1),L-2):
            for n,w,q in unit(p):
                m,K,G = check(w,q,n)
                assert m>w[0]
                count[n] += 1
                killed += max(K,G)>w[0]
                val = (F(m,w[0]),w,q)
                if not best or val<best:
                    best = val
                if L%2 and n==2:
                    a,b,c,d = matrix(w[:-1])
                    P = prod(w[:-1])
                    for l,_ in factors(2*q+6):
                        if l==2 or P%l==0 or d%l:
                            continue
                        if vp(d,l)!=vp(m,l) and 'valuation' not in anomalies:
                            print('valuation mismatch',w,q,m,l,(a,b,c,d))
                            anomalies.add('valuation')
                    for l,_ in factors(q+2):
                        if l>2 and P%l and c%l==0 and 'U' not in anomalies:
                            print('U in ga',w,q,m,l,(a,b,c,d))
                            anomalies.add('U')
        print('unit',L,D,dict(count),killed,best,flush=True)


def sieves():
    assert (0,21,36) in set(sieve((8,3,1)))
    for L,D in ((4,25),(5,24),(6,13),(7,9),(8,7)):
        count = Counter()
        for p in combinations_with_replacement(range(1,D+1),L-1):
            for n,t,q in sieve(p):
                check(p+(t,),q,n)
                count[n] += 1
        print('sieve',L,D,sum(count.values()),dict(count),flush=True)
    for p in product(range(1,25),repeat=3):
        for n,t,q in sieve(p):
            if not n and max(p)<=t:
                print('unordered',p,t,q,check(p+(t,),q,0))


if __name__=='__main__':
    units()
    sieves()
