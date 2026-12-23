"""Independent exact checks. Run py -X utf8 audit.py [full|branch|small]."""
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
from math import gcd, prod
from sympy import factorint


def equation(prefix):
    # Push H*x*x' + E*(x+x') + G = 0 through each inverse digit.
    H, E, G = 2, 1, 0
    for t in prefix:
        H, E, G = H*t*t + 2*E*t + G, H*t*t + E*t, H*t*t
    return H, E, G


def from_tail(word, q):
    # x = (A+B*w)/(C+D*w), representing w^2=q*w+q
    A, B, C, D = 0, 1, 1, 0
    for t in reversed(word):
        A, B, C, D = t*(A+C), t*(B+D), A, B
    N = A*A + q*B*(A-B)
    den = C*C + q*D*(C-D)
    tr = 2*A*C + q*(A*D+B*C-2*B*D)
    assert 2*N + tr == 0
    X = F(tr, 2*den)
    assert X > 0
    return X


def allpairs(w, H, E, G):
    # Normalize and match divisors by residues instead of listing every W.
    h = gcd(H,E,G)
    H,E,G = H//h,E//h,G//h
    factors = Counter(factorint(H))
    for l, e in factorint(G).items():
        factors[l] += 2*e
    left, right = [1],[1]
    for l,e in sorted(factors.items(), key=lambda z:-z[1]):
        if len(left)>len(right):
            left,right = right,left
        left = [d*l**i for i in range(e+1) for d in left]
    tables = {}
    for d in left:
        g = gcd(E,d)
        if G%g:
            continue
        m = E//g
        if m not in tables:
            table = tables[m] = {}
            for r in right:
                table.setdefault(r%m,[]).append(r)
        a = (G//g)*pow(d//g,-1,m)%m
        for r in tables[m].get(a,()):
            b = (d*r-G)//E
            if b < w[-1]:
                continue
            q, rem = divmod(H*b*b, d*r)
            if not rem and q>b:
                yield b, q


def classify(p,E,G,t,q):
    X,Y = F(E,p), F(G,p*t)
    assert X*X-q*Y*(X+Y)==1
    # Different recurrence for M_n=A_n+q B_n and B_n via trace of unit
    M0,M1,Y0,Y1 = 1,q+1,0,1
    n=1
    while M1 < X:
        M0,M1,Y0,Y1 = M1,(q+2)*M1-M0,Y1,(q+2)*Y1-Y0
        n+=1
    return n if (M1,Y1)==(X,Y) else 0


def full(L,B):
    count, hits = Counter(), 0
    for w in cwr(range(1,B+1),L-1):
        H,E,G = equation(w)
        p=prod(w)
        for b,q in allpairs(w,H,E,G):
            n=classify(p,E,G,b,q)
            X=from_tail(w+(b,),q)
            hits += any(a*a%X.numerator==0 and a<=2*X for a in range(1,w[0]+1))
            count[n]+=1
    print('Unrestricted',L,B,count,'hits',hits,flush=True)


def branches(L,B,max_n=8):
    count,hits=Counter(),0
    # M_n(q)>q^n; for n>=2 precompute a lookup on the whole relevant interval.
    bound=equation((B,)*(L-1))[1]//B**(L-1)
    # Some Laurent monomials need not increase with every digit. Double as needed.
    tab={}
    upto=1
    def extend(lim):
        nonlocal upto
        while upto*upto<=lim:
            q=upto
            M0,M1,Y0,Y1=1,q+1,0,1
            for n in range(2,max_n+1):
                M0,M1,Y0,Y1=M1,(q+2)*M1-M0,Y1,(q+2)*Y1-Y0
                tab.setdefault(M1,[]).append((n,q,Y1))
            upto+=1
    extend(bound)
    for w in cwr(range(1,B+1),L-1):
        H,E,G=equation(w)
        p=prod(w)
        M,rem=divmod(E,p)
        if rem:
            continue
        extend(M)
        for n,q,Y in [(1,M-1,1)]+tab.get(M,[]):
            t,rem=divmod(G,p*Y)
            if rem or not (w[-1]<=t<q):
                continue
            assert q*(E*t+G)==H*t*t
            X=from_tail(w+(t,),q)
            rho=1+1/X
            # Check all four entries against the trace for the actual prefix.
            if n<=2:
                A,C=1,1
                A0,C0=1,0
                prev=1
                for z in w[:-1]:
                    A0,A,C0,C=A,A*z+prev*A0,C,C*z+prev*C0
                    prev=z
                r=F(q+4,q) if n==1 else F((q+2)**2,q*(q+4))
                assert rho==F(A,C)**2*(r if L%2==0 else 1/r)
            hits+=any(a*a%X.numerator==0 and a<=2*X for a in range(1,w[0]+1))
            count[n]+=1
    print('Unit',L,B,count,'hits',hits,flush=True)


def small():
    stats=Counter()
    ratio=None
    for s,m,r,o in cwr(range(1,21),4):
        w=s,m,r,o
        H,E,G=equation(w)
        p=prod(w)
        if E%p or G%p:
            continue
        t,q=G//p,E//p-1
        if not o<=t<q:
            continue
        A=r*(s*m+s+m)+m*(s+1)
        inner=s*m*r
        need=A//gcd(A,inner)
        co=A
        while gcd(co,inner)>1:
            co//=gcd(co,inner)
        stats['all']+=1
        stats['coprime']+=2*co*co<(s+1)**2
        stats['full-j']+=2*need*need<(s+1)**2
        stats['dist_test']+=need<=s
        if need<=s and 2*co*co>=(s+1)**2 and 'mismatch' not in stats:
            print('dist_test overcounts',w,t,q,A,co,need)
            stats['mismatch']=1
        if 2*co*co<(s+1)**2 and need>s and 'extra' not in stats:
            print('coprime test misses',w,t,q,A,co,need)
            stats['extra']=1
        X=from_tail(w+(t,),q)
        a0=prod(l**((e+1)//2) for l,e in factorint(X.numerator).items())
        ratio=min(ratio or F(a0,s), F(a0,s))
    print('L5',stats,'min ratio',ratio)
    kills,total=0,0
    for w in cwr(range(1,17),3):
        for b,q in allpairs(w,*equation(w)):
            total+=1
            u=prod(l for l,e in factorint(q*(q+4)).items() if e%2)
            kills+=u>=(w[0]+1)**2
    print('L4 C7',kills,total)
    for w,b,q in [((8,3,1),21,36),((8,8,15),50,52),((33,33,34),280,287)]:
        H,E,G=equation(w)
        p=prod(w)
        assert q*(E*b+G)==H*b*b
        M,Y=F(E,p),F(G,b*p)
        print(w,b,q,'M',M,'Y',Y,'trace',2*M-q*Y,'X',from_tail(w+(b,),q),
              'u',prod(l for l,e in factorint(q*(q+4)).items() if e%2))


if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='small':
        small()
    elif mode=='full':
        for L,B in [(3,30),(3,60),(4,40),(5,14),(6,8),(7,6)]:
            full(L,B)
    elif mode=='branch':
        for L,B in [(4,150),(5,50),(6,22),(7,13),(8,9)]:
            branches(L,B)
