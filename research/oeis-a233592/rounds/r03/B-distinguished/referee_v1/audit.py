"""Independent H1 matrix, radicand-equation, and forward digit checks."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod
from collections import Counter


def matrix(w):
    A, B, C, D = 1, 0, 0, 1
    for x in w:
        A, B, C, D = x*A+B, x*A, x*C+D, x*C
    return A, B, C, D


def h1(w):
    A, B, C, D = matrix(w)
    delta = abs(A*D-B*C)
    t, r = divmod(2*B*D, delta)
    q, s = divmod(2*A*C*t, A*D+B*C+delta)
    if r or s or not w[-1] <= t < q:
        return
    k = F(A*(A*t+2*B), C*(C*t+2*D))
    return t, q, k


def part(n, base):
    while (g := gcd(n, base)) > 1:
        n //= g
    return n


def verify_box(L, bound, cutoff):
    stats = Counter()
    survivors = []
    for w in combinations_with_replacement(range(1, bound+1), L-1):
        detail = h1((1,)+w)
        if not detail:
            continue
        t, q, rho = detail
        stats['total'] += 1
        A, B, g, D = matrix((1,)+w)
        a, _, h, _ = matrix((1,)+w[:-1])
        a2, _, g2, _ = matrix((1,)+w[:-2])
        a3, _, g3, _ = matrix((1,)+w[:-3])
        x, y, z = w[-3:]
        m, p, P = w[0], prod(w[:-1]), prod(w[:-2])
        assert (B,D) == (z*a,z*h) and A*h-a*g == (-1)**L*p
        assert p*q == 2*min(a*g,A*h) and p*t == 2*z*a*h
        assert all(p%gcd(u,v)==0 for u in (A,h) for v in (a,g))
        assert P%gcd(a,h)==0
        S2 = q*(q+4)
        den = rho.denominator
        if L%2:
            assert t*A == q*B
            assert rho == F(4*A*A*a*a,p*p*S2) == F(A*A*(q+2)**2,g*g*S2)
            f = A*h+2*p
            assert f == a*g+p and 2*f == p*(q+4)
            assert rho == F(A*a*a,h*f)
            assert gcd(f,A)==gcd(A,2*p) and gcd(f,h)==gcd(h,2*p)
            assert gcd(f,a)==gcd(a,p) and gcd(a,p)**2%gcd(a*a,f)==0
            assert 2*a*g == p*(q+2) and 4*A*A*a*a == p*p*rho*S2
            assert den*gcd(A,2*p)*gcd(a,p)**2 >= f
            pred = f*(h//gcd(h,A))
            keep = y*y*a2*g2 < 2*P*(x*a3*P)**2*m*m and z*a*h < 2*p*gcd(a,p)**2*m*m
            if L==5 and 2*(a//gcd(a,p))**2 < (m+1)**2:
                stats['NB6'] += 1
        else:
            assert t*g == q*D
            assert rho == F(p*p*S2,4*g*g*h*h) == F(A*A*S2,g*g*(q+2)**2)
            f = a*g+2*p
            assert f == A*h+p and 2*f == p*(q+4)
            assert rho == F(a*f,g*h*h)
            assert gcd(f,a)==gcd(a,2*p) and gcd(f,g)==gcd(g,2*p)
            assert gcd(f,h)==gcd(h,p) and gcd(h,p)**2%gcd(h*h,f)==0
            assert 2*A*h == p*(q+2) and 4*g*g*h*h*rho == p*p*S2
            assert den*gcd(h,a)**2*gcd(h,p)**2 >= h*h and den*gcd(g,2*p*a) >= g
            pred = h*h*(g//gcd(g,a))
            keep = y*g2 < m*P*P*x*g3 and h <= m*gcd(h,a)*gcd(h,p) and z*h < 2*p*a*m*m
        if x <= cutoff and keep:
            stats['pruned box retained'] += 1
        ext = part(den,2*p)
        assert ext == part(pred,2*p)
        def possible(d):
            return any(i*i % d == 0 for i in range(1,m+1))
        assert not possible(den)
        if possible(ext):
            stats['pass C6'] += 1
            inside = den//part(den,p)
            oddinside = part(inside,2)
            stats['odd part of p alone insufficient'] += int(possible(oddinside))
            stats['p part alone insufficient'] += int(possible(inside))
            stats['no odd p factor'] += int(oddinside==1)
            if L!=4 or len(survivors)<4:
                survivors.append((w,t,q,den,p,ext,oddinside))
    print('box', L,bound,dict(stats))
    print('examples (word, t, q, den, p, exterior, odd interior)', survivors)


def forward(L, bound):
    # x=(a+b sqrt(k))/c, b,c positive by the negative conjugate invariant.
    count = 0
    for m in range(1,bound+1):
        for k in range(m*m+1,(m+1)**2):
            a, b, c = 0, 1, 1
            w = []
            for _ in range(L+2):
                digit = (a+isqrt(k*b*b))//c
                w.append(digit)
                e = a-c*digit
                a,b,c = -digit*c*e,digit*c*b,b*b*k-e*e
                divisor = gcd(a,b,c)
                a,b,c = a//divisor,b//divisor,c//divisor
                assert b>0 and c>0
            if w[1] > bound:
                continue
            count += 1
            result = h1(tuple(w[:L]))
            assert not result or result[2]!=k, (w,result,k)
    print('forward',L,bound,count,'hits 0')


if __name__ == '__main__':
    for w in [(1,1,1),(1,1,1,1),(2,2,6,6)]:
        print('counterexample', w, h1((1,)+w))
    for config in [(4,30,3),(4,40,3),(5,20,6),(6,10,3),(7,7,3),(8,6,2)]:
        verify_box(*config)
    for config in [(5,22),(6,6),(7,5),(8,3)]:
        forward(*config)
