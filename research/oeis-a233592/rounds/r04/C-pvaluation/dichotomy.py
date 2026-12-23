"""Even L: check the dichotomy R > b1 OR m0(den coprime to 2p) > b1.
Also print the boundary cases R <= b1.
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

def factor(n):
    n = abs(int(n))
    f = {}
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            f[p] = e
        p += 1 if p == 2 else 2
    if x > 1:
        f[x] = 1
    return f

def m0f(f):
    m = 1
    for p, e in f.items():
        m *= p ** ((e + 1) // 2)
    return m

def scan(L, B, Blast):
    words = 0
    bad = 0
    boundary = []
    def rec(pre):
        nonlocal words, bad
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
            if (2 * ap * g) % p:
                return
            q = 2 * ap * g // p
            if not (b <= t < q):
                return
            words += 1
            Psi = ap * g + 2 * p
            rho = F(ap * Psi, g * gm * gm)
            den = rho.denominator
            G = gcd(gm, p)
            R = gm // G
            b1 = pre[0]
            fd = factor(den)
            fp = factor(p)
            new = {ell: e for ell, e in fd.items() if ell != 2 and ell not in fp}
            mu_new = m0f(new)
            if R <= b1 and mu_new <= b1:
                bad += 1
                if len(boundary) < 15:
                    boundary.append((tuple(pre), q, R, mu_new, den, fd))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} words={words} dichotomy-failures={bad}")
    for b_ in boundary:
        print(" ", b_)

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
