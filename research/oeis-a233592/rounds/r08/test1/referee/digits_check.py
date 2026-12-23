"""Independent spot-check of certificate.py's exact digit generator with 400-digit Decimal arithmetic."""
from decimal import Decimal, getcontext
from math import isqrt, gcd
import random, sys
getcontext().prec = 400


def digits_decimal(k, count):
    x = Decimal(k).sqrt()
    out = []
    for _ in range(count):
        b = int(x)
        frac = x - b
        assert Decimal('1e-300') < frac < 1 - Decimal('1e-300')
        out.append(b)
        x = b / frac
    return out


def digits_cert(k, count):
    X, Y, D = 0, 1, 1
    out = []
    for _ in range(count):
        b = (X + isqrt(k * Y * Y)) // D
        out.append(b)
        R = X - b * D
        X, Y, D = -b * D * R, b * D * Y, k * Y * Y - R * R
        g = gcd(gcd(X, Y), D)
        X, Y, D = X // g, Y // g, D // g
    return out


rng = random.Random(5)
n = 0
for _ in range(int(sys.argv[1])):
    k = rng.randrange(2, 300000)
    if isqrt(k) ** 2 == k:
        continue
    assert digits_decimal(k, 12) == digits_cert(k, 12), k
    n += 1
print("digit generators agree on", n, "radicands, 12 digits each")
