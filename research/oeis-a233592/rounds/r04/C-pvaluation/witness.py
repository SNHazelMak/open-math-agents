"""For each distinguished word, record the prime power in den that contributes most to m0,
and whether m0 > b1. Focus on words where every prime factor of den divides 2*b1
(the hardest shape) or where m0/b1 is small.
"""
import sys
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
        f[x] = f.get(x, 0) + 1
    return f

def m0f(f):
    m = 1
    for p, e in f.items():
        m *= p ** ((e + 1) // 2)
    return m

def scan(L, B, Blast):
    words = 0
    small = []
    hits = 0
    def rec(pre):
        nonlocal words, hits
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
                rho = F(ap * (ap * g + 2 * p), g * gm * gm)
            else:
                rho = F(A * ap * ap, gm * (A * gm + 2 * p))
            den = rho.denominator
            fd = factor(den)
            mu = m0f(fd)
            b1 = pre[0]
            if mu <= b1:
                hits += 1
                print("HIT", pre, q, den, mu)
            # contribution of primes dividing 2p vs others
            fp = factor(p)
            new_m = 1
            old_m = 1
            for ell, e in fd.items():
                piece = ell ** ((e + 1) // 2)
                if ell == 2 or ell in fp:
                    old_m *= piece
                else:
                    new_m *= piece
            ratio = F(mu, b1)
            if new_m <= b1 and (len(small) < 40):
                small.append((ratio, tuple(pre), q, den, fd, old_m, new_m, mu))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    small.sort()
    print(f"L={L} B={B} Blast={Blast} words={words} hits={hits} C6-survivors-capped={len(small)}")
    for s in small[:15]:
        print(" ", s[0], s[1], "q", s[2], "den", s[4], "m0_2p", s[5], "m0_new", s[6], "m0", s[7])

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
