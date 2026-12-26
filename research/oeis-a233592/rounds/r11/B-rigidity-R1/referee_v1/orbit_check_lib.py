"""Referee: independent exact checks of C4 examples and C3 identities on a genuine rational-k orbit.

Elements of Q(sqrt k) are pairs (A,B) meaning A + B sqrt(k), A,B Fractions.
"""
from fractions import Fraction as F
from math import gcd, isqrt


def floor_el(A, B, k):
    # floor(A + B sqrt k) exactly
    # approximate first
    import decimal
    decimal.getcontext().prec = 200
    approx = decimal.Decimal(A.numerator)/decimal.Decimal(A.denominator) + \
        decimal.Decimal(B.numerator)/decimal.Decimal(B.denominator) * \
        (decimal.Decimal(k.numerator)/decimal.Decimal(k.denominator)).sqrt()
    n = int(approx.to_integral_value(rounding=decimal.ROUND_FLOOR))
    # exact correction: test n <= x < n+1
    def ge(c):  # A + B sqrt k >= c ?
        lhs = c - A  # need B sqrt k >= lhs
        if B == 0:
            return 0 >= lhs
        if B > 0:
            return lhs <= 0 or B*B*k >= lhs*lhs
        return lhs <= 0 and B*B*k <= lhs*lhs
    while not ge(n):
        n -= 1
    while ge(n+1):
        n += 1
    return n


def inv(A, B, k):
    nrm = A*A-B*B*k
    return (A/nrm, -B/nrm)


def blazys(k, steps):
    A, B = F(0), F(1)
    out = []
    for _ in range(steps):
        b = floor_el(A, B, k)
        out.append(b)
        iA, iB = inv(A-b, B, k)
        A, B = b*iA, b*iB
    return out


