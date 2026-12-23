"""Test whether R^2 divides den(rho) on the distinguished branch.

Even L: R/T = gam/p. Odd L: R/T = al'/p.
Also record m0, and whether m0 > b1, and the cofactor den/R^2 or den/R.
"""
import sys
from math import gcd
from fractions import Fraction as F

def conts(word):
    al = [1, 1]
    ga = [0, 1]
    bs = [1] + list(word)
    for j in range(1, len(word) + 1):
        al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
        ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
    return al, ga

def m0(n):
    n = abs(int(n))
    if n <= 1:
        return 1
    m = 1
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            m *= p ** ((e + 1) // 2)
        p += 1 if p == 2 else 2
    if x > 1:
        m *= x
    return m

def scan(L, B, Blast):
    fail = 0
    words = 0
    min_ratio = None
    worst = None
    # also track smallest m0 / R
    def rec(pre):
        nonlocal fail, words, min_ratio, worst
        if len(pre) == L - 1:
            al, ga = conts(pre)
            A, g, ap, gm = al[-1], ga[-1], al[-2], ga[-2]
            p = 1
            for x in pre[:-1]:
                p *= x
            b = pre[-1]
            if (2 * b * ap * gm) % p:
                return
            t = 2 * b * ap * gm // p
            if t < b:
                return
            numq = 2 * ap * g if L % 2 == 0 else 2 * A * gm
            if numq % p:
                return
            q = numq // p
            if not (b <= t < q):
                return
            words += 1
            if L % 2 == 0:
                Psi = ap * g + 2 * p
                rho = F(ap * Psi, g * gm * gm)
                raw = gm
            else:
                Phi = A * gm + 2 * p
                rho = F(A * ap * ap, gm * Phi)
                raw = ap
            G = gcd(raw, p)
            R = raw // G
            den = rho.denominator
            # does R^2 divide den? or R?
            sq = (den % (R * R) == 0)
            once = (den % R == 0)
            if L % 2 == 0 and not sq:
                fail += 1
                if fail <= 8:
                    print("FAIL even R^2", pre, "R", R, "den", den, "q", q)
            if L % 2 == 1 and not once:
                # record but odd may differ
                pass
            mu = m0(den)
            b1 = pre[0]
            ratio = F(mu, b1)
            if min_ratio is None or ratio < min_ratio:
                min_ratio = ratio
                worst = (tuple(pre), q, R, mu, den, sq, once)
            if mu <= b1 and fail < 20:
                print("HIT", pre, mu, den)
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} words={words} even-R^2-fails={fail} min m0/b1={min_ratio}")
    print(" worst", worst)

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
