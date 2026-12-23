"""Closed form hunt for N(U_n)."""
from math import isqrt, gcd
from fractions import Fraction as F

def norms(k, steps=8):
    a = isqrt(k)
    # U = (A, C) meaning A + C sqrt k
    U = [(1, 0), (a, 1)]
    digits = [a]
    phi, th = F(0), F(1)
    for i in range(steps):
        d = phi.denominator * th.denominator // gcd(phi.denominator, th.denominator)
        n1 = int(phi * d)
        n2 = int(th * d)
        s = isqrt(n2 * n2 * k)
        w = (n1 + s) // d
        def ge(t):
            rhs = t - phi
            if rhs <= 0:
                return True
            return th * th * k >= rhs * rhs
        if not ge(w):
            w -= 1
        while ge(w + 1):
            w += 1
        digits.append(w)
        # U_{i+2} = w * U_{i+1} + digits[i] * U_i ? 
        # recurrence U_{n+1} = b_n U_n + b_{n-1} U_{n-1} for n>=1
        # We have U_0, U_1. Next is n=1: U_2 = b_1 U_1 + b_0 U_0
        if i == 0:
            b = w  # this is b_0 = a, already used
            # actually first digit computed is b_0, should equal a
        E = th * th * k - (phi - w) ** 2
        phi, th = -w * (phi - w) / E, w * th / E
        # after computing b_i = w at step i, build U_{i+2}? Let's rebuild from digits
    # rebuild continuants from digits b_0, b_1, ...
    b = digits
    A, C = 1, 0
    A1, C1 = b[0], 1
    rows = []
    P = 1
    for n in range(1, len(b)):
        # U_{n+1} = b_n U_n + b_{n-1} U_{n-1}
        A2 = b[n] * A1 + b[n - 1] * A
        C2 = b[n] * C1 + b[n - 1] * C
        A, C, A1, C1 = A1, C1, A2, C2
        P *= b[n - 1]
        N = A1 * A1 - C1 * C1 * k
        rows.append((n + 1, b[n], N, P, F(N, P)))
    return b[:6], rows

def main():
    for k in (2, 3, 7, 13, 45):
        print("===", k, norms(k, 6))

if __name__ == "__main__":
    main()
