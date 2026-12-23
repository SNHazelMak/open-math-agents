"""Generalize the L=5 middle-digit valuation to longer odd inner lengths."""
from fractions import Fraction as F
from math import gcd
import random

def vp(n, p):
    n = abs(int(n))
    if n == 0:
        return 99
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def matrix_data(digits, s, H, B=0):
    # (X Y; P Q) = (1 0; 1 1) * prod (d d; 1 0)
    X, Y, P, Q = F(1), F(0), F(1), F(1)
    for d in digits:
        # multiply on the right by (d d; 1 0)
        X, Y = X*d + Y, X*d
        P, Q = P*d + Q, P*d
    p = 1
    for d in digits:
        p *= d
    # z from z P = H p, may be rational
    z = F(H) * p / P
    W = s * X + Y
    S = s * P + Q
    lam = F(H) * (B + X / P)
    # expression lam*(lam*S + 2z)/S
    expr = lam * (lam * S + 2 * z) / S
    return z, expr, P, X, Q, Y, p

def reduced_den_val(expr, p):
    num, den = expr.numerator, expr.denominator
    g = gcd(abs(num), abs(den))
    den //= g
    # squarefree-reduced valuation: v(den) - 2*floor? we want v of reduced denominator after removing squares from the whole fraction?
    # The claim is the valuation of the rational is <= -2, i.e. v(num)-v(den) <= -2
    return vp(num, p) - vp(den, p)

def test(n_inner, trials=200):
    # n_inner odd
    fails = []
    checked = 0
    for t in range(trials):
        # digits with a high power of a fixed prime in the middle
        prime = 5
        mid = n_inner // 2
        digits = []
        for i in range(n_inner):
            if i == mid:
                digits.append(prime ** random.randint(2, 4) * random.randint(1, 3))
            elif i < mid:
                digits.append(random.randint(1, 6))
            else:
                digits.append(random.randint(digits[-1], digits[-1] + 5))
        H = random.choice([1, 2, 3, 5, 7])
        s = digits[-1] + random.randint(0, 4)
        z, expr, P, X, Q, Y, p = matrix_data(digits, s, H)
        # only test when v_prime(middle) > v_prime(z)
        vm = vp(digits[mid], prime)
        # z may have prime in denominator
        vz = vp(z.numerator, prime) - vp(z.denominator, prime)
        if vm > vz and vz < 50:
            checked += 1
            val = reduced_den_val(expr, prime)
            if val > -2:
                fails.append((digits, H, s, str(z), val, vm, vz))
                if len(fails) >= 5:
                    break
    print("n", n_inner, "checked", checked, "fails", len(fails), fails[:3])

if __name__ == "__main__":
    random.seed(1)
    test(3, 100)
    test(5, 150)
    test(7, 100)
