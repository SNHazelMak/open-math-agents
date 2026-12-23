"""Minimal den(rho)/b1^2 on distinguished words."""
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

def scan(L, B, Blast):
    words = 0
    best = None
    def rec(pre):
        nonlocal words, best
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
            b1 = pre[0]
            ratio = F(den, b1 * b1)
            if best is None or ratio < best[0]:
                best = (ratio, tuple(pre), q, den, b1)
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} words={words} min den/b1^2={best}")

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
