"""Find even-L primes where Psi cancels past v(p), the dangerous case for the denominator."""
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

def mult(ell, x):
    e = 0
    x = abs(int(x))
    while x and x % ell == 0:
        x //= ell
        e += 1
    return e

def primes_of(n):
    n = abs(int(n))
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

def scan(L, B, Blast, show=12):
    rows = []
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
            if (2 * ap * g) % p:
                return
            q = (2 * ap * g) // p
            if not (b <= t < q):
                return
            words += 1
            Psi = ap * g + 2 * p
            rho = F(ap * Psi, g * gm * gm)
            den = rho.denominator
            pool = set(primes_of(p) + primes_of(den) + [2])
            for ell in pool:
                vp, vPsi = mult(ell, p), mult(ell, Psi)
                if vPsi > vp:
                    vg, va, vA, vgg = mult(ell, gm), mult(ell, ap), mult(ell, A), mult(ell, g)
                    vd = mult(ell, den)
                    rows.append((vPsi - vp, ell, tuple(pre), q, vd, vp, vPsi, vg, va, vA, vgg, den))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    rows.sort(reverse=True)
    print(f"L={L} words={words} dangerous-prime-events={len(rows)}")
    for r in rows[:show]:
        print(" excess", r[0], "ell", r[1], "word", r[2], "q", r[3], "vden", r[4], "vp", r[5], "vPsi", r[6], "vgm", r[7], "val'", r[8], "vA", r[9], "vg", r[10])

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
