"""Which primes appear in den(phi/theta), and do they stay inside rad(2*a*g)?"""
from math import isqrt, gcd
from fractions import Fraction as F

def primes(n):
    n = abs(n)
    ps = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.append(n)
    return ps

def orbit(k, steps=25):
    phi, th = F(0), F(1)
    out = []
    for i in range(steps):
        out.append(phi / th)
        d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1 = int(phi * d)
        n2 = int(th * d)
        s = isqrt(n2 * n2 * k)
        w = (n1 + s) // d
        E = th * th * k - (phi - w) ** 2
        if E == 0:
            break
        phi, th = -w * (phi - w) / E, w * th / E
        if th == 0:
            break
    return out

def main():
    new_prime = 0
    ok = 0
    ex = []
    # also record max v_p growth
    for k in range(2, 1500):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        base = set(primes(2 * a * g))
        for i, psi in enumerate(orbit(k, 20)):
            extra = [p for p in primes(psi.denominator) if p not in base]
            if extra:
                new_prime += 1
                if len(ex) < 10:
                    ex.append((k, i, psi, extra, sorted(base)))
                break
        else:
            ok += 1
    print("orbits_with_new_prime", new_prime, "clean", ok)
    print("examples", ex)

if __name__ == "__main__":
    main()
