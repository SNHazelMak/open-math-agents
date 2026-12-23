"""When v2(j*theta)=-1, does the odd unit match c mod 8?"""
from math import isqrt, gcd
from fractions import Fraction as F

def sq_mul_sf(n):
    c, u, m, p = 1, 1, n, 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if m > 1:
        r = isqrt(m)
        if r * r == m:
            c *= r
        else:
            u *= m
    return c, u

def v2(fr):
    n, d = abs(fr.numerator), abs(fr.denominator)
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v, n, d  # odd parts

def main(qmax=200):
    match8 = 0
    mismatch = 0
    examples = []
    for q in range(3, qmax, 2):
        c, u = sq_mul_sf(q * (q + 4))
        if u == 1 or c * c * u != q * (q + 4):
            continue
        for j in range(1, min(c, 25)):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            phi, th = F(0), F(1)
            for i in range(8):
                coef = j * th  # coefficient of sqrt(u)
                v, n, d = v2(coef)
                if v == -1:
                    # unit = 2*coef = odd/odd
                    unit = 2 * coef
                    # reduce mod 8: odd numerator * inv odd denominator
                    un, ud = abs(unit.numerator), abs(unit.denominator)
                    # remove factors of 2 just in case
                    while un % 2 == 0:
                        un //= 2
                    while ud % 2 == 0:
                        ud //= 2
                    inv = pow(ud % 8, -1, 8)
                    umod = (un * inv) % 8
                    cmod = c % 8
                    if umod == cmod:
                        match8 += 1
                        if len(examples) < 6:
                            examples.append((q, j, i, umod, cmod, str(unit)))
                    else:
                        mismatch += 1
                dlt = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
                n1, n2 = int(phi * dlt), int(th * dlt)
                w = (n1 + isqrt(n2 * n2 * k)) // dlt
                E = th * th * k - (phi - w) ** 2
                if E == 0 or w > q + 5:
                    break
                phi, th = -w * (phi - w) / E, w * th / E
    print("match8", match8, "mismatch", mismatch, "ex", examples)

if __name__ == "__main__":
    main()
