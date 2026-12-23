"""Independent exact checks; run under B-construct: py -X utf8 referee_v1\\audit.py"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as prefixes
from math import gcd, isqrt, prod
from pathlib import Path
from sympy import factorint


def matrix(p):
    # Prepend digits to the identity, then apply J.
    A, B, C, D = 1, 0, 0, 1
    for x in reversed(p):
        A, B, C, D = x*(A+C), x*(B+D), A, B
    return A+C, B+D, A, B


def forward(k, count):
    # x = (m + n sqrt(k))/d; rationalize after subtracting the floor.
    m, n, d = 0, 1, 1
    out = []
    fixed = None
    for i in range(count):
        x = (m + isqrt(n*n*k)) // d
        out.append(x)
        if fixed is None and 2*m == d*x and n*n*k - m*m == d*d*x:
            fixed = i
        h = m - d*x
        m, n, d = -x*d*h, x*d*n, n*n*k-h*h
        g = gcd(m,n,d)
        m, n, d = m//g, n//g, d//g
    return tuple(out), fixed


def rootdiv(x):
    return prod(int(p)**((e+1)//2) for p,e in factorint(x).items())


def vp(x,p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def check(w,q,n):
    a,b,c,d = matrix(w[:-1])
    t, P, s = w[-1], prod(w[:-1]), (-1)**len(w)
    assert a*d-b*c == s*P
    assert q*((a*d+b*c)*t+2*b*d) == 2*a*c*t*t
    rho = F(a*(a*t+2*b), c*(c*t+2*d))
    lam = F(2*c*t-q*d,b)
    assert lam == F(q*(c*t+2*d),a*t) and rho*lam*lam == q*(q+4)
    n0 = rootdiv(rho.denominator)
    if not n:
        return n0
    tau0,tau,B0,B = 2,q+2,0,1
    for _ in range(1,n):
        tau0,tau,B0,B = tau,(q+2)*tau-tau0,B,(q+2)*B-B0
    U = isqrt((tau+2)//(q+4 if n%2 else 1))
    V = isqrt((tau-2)//(q if n%2 else q*(q+4)))
    assert U*V == B and t*P*B == 2*b*d
    assert lam == F(d*(tau-2*s),b*B)
    for m,l,sign in ((a,b,1),(c,d,-1)):
        norm = l*l + m*l*t - F(m*m*t*t,q)
        assert norm == F(-l*l*(sign*s*tau+2),q*B*B)
        assert norm*sign*(rho*c*c-a*a) == P*P*(rho if sign == 1 else 1)
    K,G = 1,1
    if s == (-1)**n:
        for p,e in factorint(q+4).items():
            if p == 2:
                continue
            assert vp(lam.numerator,p)-vp(lam.denominator,p)-e//2 == (e+1)//2+vp(c*d,p)-vp(P,p)
            if P%p:
                K *= p**((e+1)//2)
    else:
        G = prod(p**e for p,e in factorint(d).items() if (P*(U if s==1 else V*q))%p)
    assert n0%K == n0%G == 0
    return n0, K, G


def corpus():
    stats = Counter()
    first = set()
    for file in Path('..','..','r01','B-chain').glob('bs_L*.txt'):
        for line in file.read_text().splitlines():
            if not line.startswith('('):
                continue
            w,q,n,N = literal_eval(line)
            m,K,G = check(w,q,n)
            assert m == N > w[0]
            stats[len(w)%2,n,K>w[0],G>w[0]] += 1
            if n==2 and len(w)%2:
                a,b,c,d = matrix(w[:-1])
                for p in factorint(m):
                    if p==2 or prod(w[:-1])%p == 0:
                        continue
                    for label,test in (('de and 2q+6', d%p==0 and (2*q+6)%p==0),
                                       ('ga and U', c%p==0 and (q+2)%p==0),
                                       ('de valuation differs',d%p==0 and (2*q+6)%p==0 and vp(m,p)!=vp(d,p))):
                        if test and label not in first:
                            print(label,w,q,m,p,(a,b,c,d))
                            first.add(label)
    print('C5 (length parity,n,K,G)',stats)
    for L,D in ((5,30),(7,9)):
        N = killed = 0
        for p in prefixes(range(1,D+1),L-1):
            a,b,c,d = matrix(p)
            P = prod(p)
            q,x = divmod(a*d+b*c-P,P)
            t,y = divmod(2*b*d,P)
            if x or y or not p[-1]<=t<q:
                continue
            m,K,G = check(p+(t,),q,1)
            N += 1
            killed += K>p[0]
        print('distinguished',L,N,killed)


def relaxed():
    stats = Counter()
    for pattern in ('e9b*.txt','e9_P4*.txt','e9_P6*.txt','e9_P7*.txt'):
        for file in Path('.').glob(pattern):
            for line in file.read_text().splitlines():
                if not line.startswith('  relaxed'):
                    continue
                pre,q,m,r,t,rho = literal_eval(line.strip()[7:].strip())
                r,t,rho = F(r),F(t),F(rho)
                assert r.denominator>1 and t.denominator==1 and r<=t<q
                assert rootdiv(rho.denominator)==m<=pre[0]
                assert check(pre+(r,t),q,0)==m
                k = int(m*m*rho)
                assert isqrt(k)==m
                orbit,hit = forward(k,len(pre)+3)
                if r<pre[-1]:
                    stats['unordered'] += 1
                    assert orbit[1:1+len(pre)]!=pre and 2*m*m%(k-m*m)
                elif hit==2:
                    stats['ghost'] += 1
                    assert orbit==(m,pre[0])+(2*pre[0],)*(len(pre)+1)
                    assert pre==orbit[1:len(pre)+1] and 2*pre[0]<r<2*pre[0]+1
                else:
                    stats['near'] += 1
                    assert orbit[1:1+len(pre)]==pre and 2*m*m%(k-m*m)
                    if orbit[-2]!=int(r):
                        print('floor mismatch',pre,r,orbit)
                        stats['mismatch'] += 1
                    stats['twice'] += orbit[-2]==2*pre[0]
    print('C10',stats)


def corrections():
    for w,q,n in [((11,16,16,68,720),729,2),((1,2,6,9,30),32,2),
                  ((8,8,15,50),52,2),((4,4,5,8,3248),3596,1),
                  ((1,19,1,1768),3468,0)]:
        a,b,c,d = matrix(w[:-1])
        P = prod(w[:-1])
        print('witness',w,q,(a,b,c,d),P,F(a*d+b*c,P),F(2*b*d,w[-1]*P),check(w,q,n))
    p,q = (20,53,53),15000
    a,b,c,d = matrix(p)
    P = prod(p)
    E = a*d+b*c
    N = P*(q*q+3*q+1)-E
    r,t = F(N,2*a*c),F(N,P*(q+2))
    assert p[-1] <= r <= t < q and t.denominator > 1
    print('omitted',p,q,r,t,F(q*(q+4)*a*a,(q+2)**2*c*c),check(p+(r,t),q,0),forward(186,6))


if __name__ == '__main__':
    print('unordered n0',check((8,3,1,21),36,0))
    print('good counts',sum(2*isqrt(k)**2%(k-isqrt(k)**2)==0 for k in range(2,10**6) if isqrt(k)**2!=k))
    for k in range(2,1001):
        a = isqrt(k)
        if k==a*a:
            continue
        orbit,hit = forward(k,12)
        assert (hit==2)==(2*a*a%(k-a*a)==0)
        if orbit[1]<=3:
            print('small',k,orbit[:3],hit)
    corpus()
    relaxed()
    corrections()
