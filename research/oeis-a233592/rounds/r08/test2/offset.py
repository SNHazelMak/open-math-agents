"""Finite exponent-two shape check at length five, parameter Z <= limit."""
from math import gcd, isqrt
import sys


def divisors(x):
    for i in range(1, isqrt(x)+1):
        if x % i == 0:
            yield i
            if i*i != x:
                yield x//i


def shapes(n, limit):
    for Z in range(1, limit+1):
        for R in range(1, Z*Z+2*n+1):
            top = (Z*Z+2*n*Z)//R
            low = isqrt((Z*Z)//3)+1
            if low > top:
                break
            for e in range(low, top+1):
                K = n*n*abs((2*e-R)*(2*Z-R))
                if K:
                    candidates = divisors(K)
                else:
                    if R == 2*e and Z*Z >= 2*e*e:
                        continue
                    assert e*R > Z*Z
                    candidates = range(1, n*(2*e-Z)*R//((e*R-Z*Z)*Z)+1)
                for j in candidates:
                    if (j*Z+2*n) % R:
                        continue
                    A = (j*Z+2*n)//R
                    L, rem = divmod(A+j, n)
                    a, m, z = e*A, e*L-1, L*Z
                    if rem or a<2 or a>=m or gcd(A,L)!=1 or z*z>=2*(m+1)*(m+2):
                        continue
                    v, rem = divmod(m*(A*Z-n), e*j)
                    if rem or v<m:
                        continue
                    yield Z, R, e, j, a, m, z, v


def progression(linear, right, modulus):
    g = gcd(linear, modulus)
    if right % g:
        return None
    m = modulus//g
    return (pow(linear//g, -1, m)*(right//g)) % m, m


def check(n, limit):
    count = congruent = maxm = 0
    for Z, R, e, j, a, m, z, v in shapes(n, limit):
        count += 1
        maxm = max(maxm, m)
        # d = h*v*e/(Z*m), h*Z = 2*e*(p+1)-R.
        step = progression(2*e*e*v, e*v*R, Z*Z*m)
        if not step:
            continue
        s, mod = step
        # D integral, p+1 = s+mod*x.
        step = progression(2*j*a*mod, 2*j*(n-a*s), z-1)
        if not step:
            continue
        x, period = step
        first = s+mod*x-1
        mod *= period
        first = a+1+(first-a-1) % mod
        for p in range(first, m+1, mod):
            h, rem = divmod(2*e*(p+1)-R, Z)
            if rem:
                continue
            d, rem = divmod(h*v*e, Z*m)
            assert not rem
            if d<v:
                continue
            N = a*(p+1)-n
            D, rem = divmod(2*N*j*Z, z-1)
            assert not rem
            congruent += 1
            if (N*N+D) % (p*p) == 0:
                print('survivor', n, Z, R, e, j, a, p, m, v, d)
    print('offset', n, 'Z <=', limit, 'shapes', count, 'maxm', maxm,
          'D integral', congruent, flush=True)


if __name__ == '__main__':
    for n in (1, 2):
        check(n, int(sys.argv[1]))
