"""At events tau_i = b_i, record nu and q_hat = b^2/nu."""
import math
from fractions import Fraction

def isqrt(n):
    return int(math.isqrt(n))

def gcd3(a, b, c):
    return math.gcd(math.gcd(abs(a), abs(b)), abs(c))

def events(k, steps=30, bcap=10**12):
    A, B, C = 0, 1, 1
    bprev = 0
    ev = []
    for i in range(steps):
        if C < 0:
            A, B, C = -A, -B, -C
        s = isqrt(B * B * k)
        b = (A + s) // C
        def ok(m):
            left = m * C - A
            right = (m + 1) * C - A
            left_ok = left < 0 or left * left <= B * B * k
            right_ok = right > 0 and right * right > B * B * k
            return left_ok and right_ok
        if not ok(b):
            if ok(b + 1):
                b += 1
            elif ok(b - 1):
                b -= 1
            else:
                return ev, "floor"
        if b < bprev or b > bcap:
            return ev, "stop"
        tau = Fraction(2 * A, C)
        # nu = -x x' = (B^2 k - A^2)/C^2
        nu = Fraction(B * B * k - A * A, C * C)
        if i >= 1 and tau == b:
            qhat = Fraction(b * b, 1) / nu if nu != 0 else None
            ev.append((i, b, str(nu), str(qhat), qhat.denominator if qhat else None, C))
        if 2 * A == b * C and B * B * k == A * A + b * C * C:
            return ev, "TAIL"
        F = b * C - A
        den = B * B * k - F * F
        nA, nB, nC = b * C * F, b * C * B, den
        g = gcd3(nA, nB, nC)
        A, B, C = nA // g, nB // g, nC // g
        bprev = b
    return ev, "end"

for k in (7, 13, 14, 21, 22, 23, 29, 33):
    ev, tag = events(k)
    print(k, tag, ev[:4])
