"""Trace-zero words: is k ever an integer with 1 <= g <= 2a?"""
from fractions import Fraction as F
from math import isqrt, gcd

def mul(u, v, q):
    a, b = u
    c, d = v
    return (a*c - 4*b*d, a*d + b*c + b*d*(2*q+4))

def inv(u, q):
    a, b = u
    nrm = a*a + a*b*(2*q+4) + 4*b*b
    return ((a + b*(2*q+4))/nrm, -b/nrm)

def analyze(q, digits):
    y = (F(q+1), F(-1, 2))
    for b in reversed(digits):
        y1 = (y[0]+1, y[1])
        y = mul((F(b), F(0)), mul(y1, inv(y, q), q), q)
    A, B = y
    defect = A + B*(q+2)
    if defect != 0:
        return None
    lam = -B
    k = lam*lam*q*(q+4)
    return k

def main():
    found = []
    nzero = 0
    # ordered length 4, q<=16, digits < q and <= 8
    for q in range(2, 18):
        bound = min(q, 9)
        for a in range(1, bound):
            for b in range(a, bound):
                for c in range(b, bound):
                    for d in range(c, bound):
                        k = analyze(q, [a, b, c, d])
                        if k is None:
                            continue
                        nzero += 1
                        if k.denominator == 1:
                            kk = int(k)
                            aa = isqrt(kk)
                            g = kk - aa*aa
                            found.append((q, [a, b, c, d], kk, aa, g, 0 < g <= 2*aa))
    print("zeros", nzero, "integer k", found)

if __name__ == "__main__":
    main()
