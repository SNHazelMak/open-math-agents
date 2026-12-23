"""Check all proxies independently by deriving minimal j/a from the Pell pair."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, prod
from collections import Counter


def factor(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 1 if p == 2 else 2
    if n > 1:
        yield n, 1


def split(n):
    c = prod(p**(e//2) for p, e in factor(n))
    return c, n//(c*c)


def check(L, bound, last):
    cnt = Counter()
    for prefix in combinations_with_replacement(range(1, bound+1), L-2):
        # Normalize a=1, compute the inner continuant backwards by acting on (1,0).
        C, V = 1, 0
        for b in reversed(prefix):
            C, V = b*(C+V), C
        A = C+V
        H = prod(prefix)
        w = A-H
        # D at index L-1 is the first coordinate of the shortened product times b_{L-2}.
        T, W = prefix[-1], 0
        for b in reversed(prefix[:-1]):
            T, W = b*(T+W), T
        B = T+W
        assert A*T-B*C == H
        for r in range(prefix[-1], last+1):
            t, rem = divmod(2*r*A*C, H)
            if rem:
                continue
            X, rem = divmod(2*A*(C*r+T), H)
            if rem:
                continue
            q = X-2
            if not r <= t < q:
                continue
            cnt["words"] += 1
            c1, u1 = split(q)
            c2, u2 = split(q+4)
            s = gcd(u1,u2)
            c, u = c1*c2*s, u1*u2//(s*s)
            assert u > 1 and X*X-u*c*c == 4
            scale = Fraction(c*A,(q+4)*C)
            j, a = scale.numerator, scale.denominator
            k = u*j*j
            AL, CL = a*(A*r+B), C*r+T
            assert k*CL*(CL*t+2*C*r) == AL*(AL*t+2*a*A*r)
            z, rem = divmod(j*H, A)
            assert not rem and 0 < z < j
            f = j-z
            assert z*w == f*H and j*w == f*A
            assert 2*AL == z*u*c and 2*j*CL == z*X and AL % a == 0
            G = gcd(a*A, j*C)
            P, Q = a*A//G, j*C//G
            D = P*P-u*Q*Q
            assert D > 0 and 4*u % D == 0
            assert (P*gcd(q+4,c),Q*gcd(q+4,c)) == (q+4,c)
            assert X*D == 2*(P*P+u*Q*Q) and c*D == 4*P*Q
            assert q*D == 4*u*Q*Q <= 4*u*f*f*C*C
            assert a*A*c == j*C*(2+X)
            assert 2*C*r < t < q and t*z == 2*j*r*C
            assert a*gcd(H,w) % P == C*gcd(z,f) % Q == 0
            if q % 2:
                cnt["odd q"] += 1
                assert (P,Q) == (c2*u2,c1)
            for p, e in factor(j):
                if p == 2 or f % p == 0:
                    continue
                cnt["eligible primes with multiplicity"] += e
                assert X % p**e == 0 and (u*c*c+4) % p == 0
                assert (X*X+u*c*c+4) % p == (2*X*c) % p == 0
                assert (P*Q) % p != 0 and G % p**e == 0
    print(L, cnt)


check(5, 12, 400)
check(7, 5, 150)
