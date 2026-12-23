"""Find distinguished words with R <= b1 and record denominator valuations."""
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

def v(ell, x):
    if x == 0:
        return 10**9
    e = 0
    while x % ell == 0:
        x //= ell
        e += 1
    return e

def scan(L, B, Blast):
    rows = []
    words = 0
    def rec(pre):
        nonlocal words
        if len(pre) == L - 2:
            # prefix b1..b_{L-2}; compute R, then vary b_{L-1}
            al, ga = conts(pre)
            # al[-1] = al_{L-1}? pre has length L-2, loop adds L-2 steps, al has index L-1. Yes al_{L-1}
            ap, gm = al[-1], ga[-1]
            p = 1
            for x in pre:
                p *= x
            raw = ap if L % 2 else gm
            G = gcd(raw, p)
            R = raw // G
            b1 = pre[0]
            if R > b1:
                return
            # vary last inner digit
            lo = pre[-1]
            for b in range(lo, Blast + 1):
                inner = pre + [b]
                al2, ga2 = conts(inner)
                A, g = al2[-1], ga2[-1]
                ap2, gm2 = al2[-2], ga2[-2]
                # ap2 should equal ap, gm2 = gm
                if (2 * b * ap * gm) % p:
                    continue
                t = 2 * b * ap * gm // p
                if t < b:
                    continue
                numq = 2 * ap * g if L % 2 == 0 else 2 * A * gm
                if numq % p:
                    continue
                q = numq // p
                if not (b <= t < q):
                    continue
                words += 1
                if L % 2 == 0:
                    Psi = ap * g + 2 * p
                    rho = F(ap * Psi, g * gm * gm)
                    tail = Psi
                else:
                    Phi = A * gm + 2 * p
                    rho = F(A * ap * ap, gm * Phi)
                    tail = Phi
                den = rho.denominator
                mu = m0(den)
                # factor den at primes dividing 2p
                primes = []
                x = 2 * p
                pp = 2
                seen = set()
                while pp * pp <= x:
                    if x % pp == 0:
                        seen.add(pp)
                        while x % pp == 0:
                            x //= pp
                    pp += 1 if pp == 2 else 2
                if x > 1:
                    seen.add(x)
                info = []
                for ell in sorted(seen):
                    info.append((ell, v(ell, den), v(ell, p), v(ell, tail), v(ell, ap), v(ell, gm), v(ell, A), v(ell, g)))
                rows.append((F(mu, b1), mu, b1, R, inner, q, den, info))
            return
        lo = pre[-1] if pre else 1
        hi = B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    rows.sort()
    print(f"L={L} B={B} Blast={Blast} hard-words={words} shown={min(12, len(rows))}")
    for r in rows[:12]:
        print(" ratio", r[0], "m0", r[1], "b1", r[2], "R", r[3], "inner", r[4], "q", r[5])
        print("   den", r[6])
        print("   (ell,vden,vp,vtail,vap,vgm,vA,vg)", r[7])
    if rows:
        print("MAX ratio among hard", rows[-1][0], "min", rows[0][0])

if __name__ == "__main__":
    L = int(sys.argv[1]); B = int(sys.argv[2]); Blast = int(sys.argv[3])
    scan(L, B, Blast)
