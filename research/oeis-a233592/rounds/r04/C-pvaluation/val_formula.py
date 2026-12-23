"""Check candidate lower bounds for v(den) against exact data.

Odd L candidate: v(den) >= 2*max(0, v(gam)-v(al'))
Even L candidate: v(den) >= 2*max(0, v(gam)-v(p))   # i.e. R^2 | den, already argued
Also record failures of stronger guesses.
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

def mult(ell, x):
    e = 0
    x = abs(x)
    while x % ell == 0 and x:
        x //= ell
        e += 1
    return e

def primes_of(n):
    n = abs(n)
    ps = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        ps.append(n)
    return ps

def scan(L, B, Blast):
    fails = 0
    words = 0
    examples = []
    def rec(pre):
        nonlocal fails, words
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
                tail = ap * g + 2 * p
                rho = F(ap * tail, g * gm * gm)
            else:
                tail = A * gm + 2 * p
                rho = F(A * ap * ap, gm * tail)
            den = rho.denominator
            # primes to test: those in den, gam, al', p, g, A, tail
            pool = set(primes_of(den) + primes_of(gm) + primes_of(ap) + primes_of(p) + primes_of(2))
            for ell in pool:
                vd = mult(ell, den)
                vg = mult(ell, gm)
                va = mult(ell, ap)
                vp = mult(ell, p)
                if L % 2 == 0:
                    pred = 2 * max(0, vg - vp)
                else:
                    pred = 2 * max(0, vg - va)
                if vd < pred:
                    fails += 1
                    if len(examples) < 10:
                        examples.append((tuple(pre), ell, vd, pred, vg, va, vp, q))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} words={words} bound-fails={fails}")
    for e in examples:
        print(" ", e)

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
