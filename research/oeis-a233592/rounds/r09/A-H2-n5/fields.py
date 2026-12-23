"""Exact third-power field-box enumeration: py -X utf8 -B fields.py."""
from math import isqrt, prod

from flint import fmpz


def pell(u):
    m, den, a0 = 0, 1, isqrt(u)
    a = a0
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x0, x1 = x1, a*x1+x0
        y0, y1 = y1, a*y1+y0
        if x1*x1-u*y1*y1 == 1:
            break
        m = den*a-m
        den, rem = divmod(u-m*m, den)
        assert not rem
        a = (a0+m)//den
    # The least unit with half-integral coefficients cubes to this
    # integer unit if it does not already have integer coefficients.
    lo, hi = 2, 2*x1
    while lo+1 < hi:
        q = (lo+hi)//2
        if q**3-3*q < 2*x1:
            lo = q
        else:
            hi = q
    if hi**3-3*hi == 2*x1:
        c = isqrt((hi*hi-4)//u)
        if hi*hi-u*c*c == 4:
            return hi
    return 2*x1


def divisors(n):
    f = [(int(p), e) for p, e in fmpz(n).factor()]
    assert prod(p**e for p, e in f) == n
    assert all(fmpz(p).is_prime() for p, _ in f)
    ds = [1]
    for p, e in f:
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds


def main(bound):
    counts = [0]*6
    for u in range(2, 184):
        if any(u % (i*i) == 0 for i in range(2, isqrt(u)+1)):
            continue
        counts[0] += 1
        base = pell(u)
        prev, Q = 2, base
        while Q <= bound+2:
            q = Q-2
            counts[1] += 1
            assert u*isqrt(((q+4)*q)//u)**2 == q*(q+4)
            prev, Q = Q, Q*base-prev
            if q <= 1000**4 or q % 18 != 14:
                continue
            counts[2] += 1
            for w in divisors(q):
                z = w+1
                if z <= 1000 or z % 54 != 26 or not z**4 < q < 2*z**4:
                    continue
                counts[3] += 1
                h, rem = divmod(q//w-1, z*z+2*z-1)
                if rem or h % 18 != 13 or not z <= h or 50*h >= 71*z:
                    continue
                counts[4] += 1
                T = h*h+2*h*z+2*h+z+3
                R = h*(5*z-4)-z*z+10
                X = h*z*w+1
                J = h*(z*z+2*z-1)+z+3
                if (X*T) % R or (J*R) % (2*T):
                    continue
                counts[5] += 1
                print("survivor:", u, z, h, q)
    print("bound:", bound, "counts:", counts)
    assert counts[-1] == 0


if __name__ == "__main__":
    main(10**48)
