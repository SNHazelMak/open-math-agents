"""Assert the even-length R^2 lemma and the odd-length valuation formula."""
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

def mult(ell, x):
    e = 0
    x = abs(int(x))
    while x and x % ell == 0:
        x //= ell
        e += 1
    return e

def primes_upto_factor(n):
    n = abs(int(n))
    ps = set()
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.add(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.add(n)
    return ps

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
    words = 0
    def rec(pre):
        nonlocal words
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
                # determinant sign check
                assert A * gm - ap * g == p, (pre, A * gm - ap * g, p)
                G = gcd(gm, p)
                R = gm // G
                den = rho.denominator
                assert den % (R * R) == 0, (pre, R, den)
                assert m0(den) >= R
                assert R >= 2
                if pre[0] == 1:
                    assert m0(den) > 1
                if L == 4 and pre[0] <= pre[1]:
                    assert R == pre[1] + 1
                    assert m0(den) >= pre[1] + 1 > pre[0]
            else:
                Phi = A * gm + 2 * p
                rho = F(A * ap * ap, gm * Phi)
                assert ap * g - A * gm == p
                den = rho.denominator
                pool = primes_upto_factor(den) | primes_upto_factor(q) | primes_upto_factor(q + 4) | primes_upto_factor(gm) | primes_upto_factor(ap) | {2}
                for ell in pool:
                    vd = mult(ell, den)
                    pred = 2 * (mult(ell, gm) - mult(ell, ap)) + mult(ell, q + 4) - mult(ell, q)
                    assert vd == max(0, pred), (pre, ell, vd, pred, q)
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} words={words} ALL ASSERTS OK")

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
