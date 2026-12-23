"""v2 of the denominator of phi_i = rational part of x_i, on odd-q orbits.

x = phi + theta sqrt(k), updated by the exact digit map.
Hypothesis: v2(den(phi)) is always even, while an odd last digit forces
phi_{N-1} = t/2 with v2(den)=1.
"""
from math import isqrt, gcd
from fractions import Fraction as F


def v2(n):
    if n == 0:
        return 10**6
    n = abs(int(n))
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def v2f(x: F):
    if x == 0:
        return 10**6
    return v2(x.numerator) - v2(x.denominator)


def sqfree(n):
    c, u, x, p = 1, 1, n, 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        r = isqrt(x)
        if r * r == x:
            c *= r
        else:
            u *= x
    return c, u


def run(max_q=200, steps=10):
    odd_den = 0
    checked = 0
    first = None
    for q in range(5, max_q + 1, 2):
        c, u = sqfree(q * (q + 4))
        if u % 8 != 5 or c % 2 == 0:
            continue
        for j in range(1, c):
            if (j * q) % c == 0:
                continue
            k = j * j * u
            m = isqrt(k)
            # phi, theta as fractions
            phi, theta = F(0), F(1)
            for i in range(steps):
                # x = phi + theta sqrt(k); floor via the quadratic
                # A=theta.den * phi.den, better: clear to integers
                # Use b = floor(x) by comparing (x-b) sign with exact square.
                # x > b iff phi - b + theta sqrt(k) > 0.
                # If theta>0, sqrt(k) > (b-phi)/theta when b>=phi, etc.
                # Search b.
                # Upper bound: phi + theta*(m+1) + 2
                hi = int(phi + theta * (m + 1)) + 3
                lo = 0
                # largest b with phi - b + theta*sqrt(k) > 0? floor is largest b with x>=b
                # x >= b iff (phi-b)^2 >= k theta^2 when phi>=b and theta>0? No.
                # x >= b iff phi - b >= -theta sqrt(k). Always true if phi>=b.
                # If phi < b, then theta sqrt(k) >= b - phi, k theta^2 >= (b-phi)^2.
                def ge(b):
                    d = phi - b
                    if d >= 0:
                        return True
                    # theta sqrt(k) >= -d
                    return k * theta * theta >= d * d and theta > 0
                # binary search largest b with ge(b), but ge is not the floor test
                # x >= b iff ge(b). floor is largest integer <= x, i.e. largest b with x>=b.
                left, right = 0, hi
                while left < right:
                    mid = (left + right + 1) // 2
                    if ge(mid):
                        left = mid
                    else:
                        right = mid - 1
                b = left
                if b > q + 2:
                    break
                # update
                # N = (phi-b)^2 - k theta^2  (negative)
                diff = phi - b
                norm = diff * diff - k * theta * theta
                if norm == 0:
                    break
                phi2 = b * diff / norm
                theta2 = -b * theta / norm
                # record denominator 2-valuation of phi in lowest terms
                dv = v2(phi.denominator) if phi.numerator != 0 else 0
                # actually for phi=0, den=1, v2=0
                if phi == 0:
                    dv = 0
                else:
                    dv = v2(phi.denominator)
                if dv % 2 == 1:
                    odd_den += 1
                    if first is None:
                        first = (q, j, i, phi, dv, b)
                checked += 1
                phi, theta = phi2, theta2
            if j >= 3 and c > 8:
                break
    print("checked_steps", checked, "odd_den", odd_den, "first", first)


if __name__ == "__main__":
    run()
