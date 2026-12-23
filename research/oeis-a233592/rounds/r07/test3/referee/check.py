"""Independent all-t audit. Run with python -B referee\\check.py; no author imports."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as ordered
from math import gcd, prod
from sympy import factorint


def rays(word):
    A, B, C, D = 1, 0, 1, 1
    for x in reversed(word):
        A, B, C, D = x*C, x*D, x*C+A, x*D+B
    return A, B, C, D


@lru_cache(maxsize=32768)
def factors(n):
    return tuple(factorint(n).items())


def halves(H, K, e):
    # Factor only H and K, splitting the prime powers between two lists.
    counts = Counter(dict(factors(H)))
    counts.update({p: 2*r for p, r in factors(K)})
    l, r = [1], [1]
    for p, a in sorted(counts.items(), key=lambda pair: -pair[1]):
        if e % p == 0:
            continue
        if len(l) > len(r):
            l, r = r, l
        l = [x * p**i for i in range(a+1) for x in l]
    return l, r


def solutions(w):
    A, B, C, D = rays(w)
    E, K, H = A*D+B*C, 2*B*D, 2*A*C
    common = gcd(E, K)
    e, y = E//common, K//common
    # gcd(e*t+y,t) divides y. Hence e*t+y divides (H/gcd(H,common))*y^2.
    # Match divisors modulo e instead of enumerating the author's W.
    l, r = halves(H//gcd(H, common), y, e)
    lookup = {}
    for d in r:
        lookup.setdefault(d % e, []).append(d)
    for d in l:
        for f in lookup.get(y*pow(d, -1, e) % e, ()):
            t = (d*f-y)//e
            if t < w[-1]:
                continue
            q, rem = divmod(H*t*t, E*t+K)
            if not rem and q > t:
                yield t, q


def outside(x, z):
    while (h := gcd(x, z)) > 1:
        x //= h
    return x


def audit(w, t, q):
    m, P = w[0], prod(w)
    A, B, C, D = rays(w)
    F, G = t*A+2*B, t*C+2*D
    W = t*(A*D+B*C)+2*B*D
    assert A*G-C*F == 2*(-1)**len(w)*P
    assert q*W == 2*t*t*A*C and (q+4)*W == 2*F*G
    I, J = gcd(A,C), gcd(F,G)
    assert (P//w[-1]) % I == (gcd(2,t)*P) % J == 0
    b, d, f, g = A//I, C//I, F//J, G//J
    R, T = gcd(b,g), gcd(d,f)
    X, Y, U, V = b//R, d//T, f//T, g//R
    z = Q(C*G,A*F)
    assert (z.numerator,z.denominator) == (Y*V,X*U)
    assert gcd(U,Y) == gcd(X,V) == 1
    det = abs(R*R*X*V-T*T*Y*U)
    assert det*I*J == 2*P and gcd(det,R*T) == 1 and W%(R*T) == 0
    assert q*(W//(R*T)) == 2*t*t*I*I*X*Y
    assert (q+4)*(W//(R*T)) == 2*J*J*U*V
    assert outside(W//(R*T),2*P*t) == 1
    assert X*Y % outside(q,2*P*t) == U*V % outside(q+4,2*P*t) == 0
    delta = I*J*gcd(A,F)*gcd(C,G)
    assert outside(delta,2*P) == 1
    base = Q((q+4)*t*t,q)
    rho = Q(f*g,b*d)
    assert rho == Q(I*I,J*J)*base == Q(U*V,X*Y)
    height = rho.numerator*rho.denominator
    assert height*(gcd(b,f)*gcd(d,g))**2 == X*Y*U*V
    assert outside(U*V,delta) == outside(base.numerator,delta)
    assert outside(X*Y,delta) == outside(base.denominator,delta)
    assert outside(gcd(X*V,Y*U),delta) == 1
    assert X*U % outside(m,C*G)**2 == 0
    assert det % gcd(R*X,T*U) == 0
    if len(w) >= 2:
        _, _, C3, D3 = rays(w[2:])
        assert gcd(m,C*G) == gcd(m,w[1]**2*C3*(t*C3+2*D3))
    # Directly try every allowable first digit, avoiding squarefree extraction.
    real = any(a*a*z.numerator % z.denominator == 0 and
               a*a*z.numerator < (a+1)**2*z.denominator for a in range(1,m+1))
    assert not real
    assert max(X,U) > (m-1)**2 or max(Y,V) >= m*m
    assert height >= (m*(m-1))**2
    return (Q(max(X,U),m*m), Q(height,(m*(m-1))**2) if m>1 else 0,
            gcd(m,C*G)==1, t*I >= gcd(t,2)*P*(m-1)*m,
            outside(base.numerator*base.denominator,2*P) >= (m*(m-1))**2,
            t*I < gcd(t,2)*P*m*(m+1), t*I < J*m*(m+1) and
            J*J*q < (t*I*m*(m+1))**2*(q+4),
            t <= 2*P*m*(m+1)//I+1, X, U)


def scan(L, cap, width=None):
    rows = []
    seq = (ordered(range(2,cap+1),L-1) if width is None else
           ((m,)+tail for m in range(2,cap+1) for tail in ordered(range(m,m+width+1),L-2)))
    for w in seq:
        for t,q in solutions(w):
            rows.append((w,t,q,*audit(w,t,q)))
    print('box',L,cap,width,'solutions',len(rows),'strong exceptions',sum(r[3]<=1 for r in rows))
    if rows:
        print('strong minima',sorted((r[3],*r[:3]) for r in rows)[:2],
              'height min',min((r[4],*r[:3]) for r in rows))
    if width is None and L in (5,6):
        for bound in ([20,24] if L==5 else [12]):
            sub = [r for r in rows if r[0][-1]<=bound]
            print('cap',bound,'total',len(sub),'C7/ceiling/smooth/loose ceiling pass/loose J pass/buffer pass',
                  [sum(r[i] for r in sub) for i in range(5,11)])


def inclusive(L, cap, subcap):
    cnt = sub = 0
    for w in ordered(range(1,cap+1),L-1):
        for t,q in solutions(w):
            audit(w,t,q)
            cnt += 1
            sub += w[-1] <= subcap
    print('including b1=1',L,cap,cnt,subcap,sub)


if __name__ == '__main__':
    # Norm-equation coordinates are not preserved by every norm-one unit.
    assert 33**2 - 17*8**2 == 1 and (8*136 + 33*33) % 3 != 0
    assert (48,64) in solutions((2,2,2))
    for args in [(4,16,16),(5,32,14),(6,16,9),(7,11,7),(8,9,0)]:
        inclusive(*args)
    for m in range(2,16):
        result = audit((m,m,m),2*m*(m+1)*(m+2),2*m*(m+2)**2)
        assert result[-1] == (m+1)**2
    for L,cap,width in [(5,60,4),(6,30,3)]:
        scan(L,cap,width)
    for L,cap in enumerate([400,120,40,40,20,13,11,9],2):
        scan(L,cap)
