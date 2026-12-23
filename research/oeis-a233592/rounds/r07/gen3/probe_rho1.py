"""How often does rho hit 1 exactly, and what is den(Q) there?"""
from math import isqrt, gcd
from fractions import Fraction as F

def first_rho1(k, steps=12):
    a = isqrt(k)
    g = k - a * a
    A, B, C = g, 2 * a * a, a * a
    gg = gcd(gcd(A, B), C)
    A, B, C = A // gg, B // gg, C // gg
    for i in range(steps):
        rho = F(B, C)  # tau/nu = B/C
        if rho == 1:
            return i, F(B * B, A * C)  # Q = tau^2/nu = B^2/(A C) since tau=B/A, nu=C/A, and B=C
        D = B * B + 4 * A * C
        w = (B + isqrt(D)) // (2 * A)
        A2 = C + B * w - A * w * w
        B2 = w * (2 * A * w - B)
        C2 = A * w * w
        g2 = gcd(gcd(abs(A2), abs(B2)), abs(C2))
        A, B, C = A2 // g2, B2 // g2, C2 // g2
    return None

def main():
    hit = 0
    miss = 0
    integral_Q = []
    dens = []
    for k in range(2, 400):
        a = isqrt(k)
        if a * a == k:
            continue
        g = k - a * a
        good = (2 * a * a) % g == 0
        r = first_rho1(k, 10)
        if r is None:
            miss += 1
        else:
            hit += 1
            i, Q = r
            if Q.denominator == 1 and not good:
                integral_Q.append((k, i, Q))
            if not good and len(dens) < 6:
                dens.append((k, i, Q))
    print("hit", hit, "miss", miss, "nongood integral Q at rho=1", integral_Q)
    print("samples", dens)

if __name__ == "__main__":
    main()
