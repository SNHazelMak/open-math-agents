"""Search for distinguished words with R = 1 (even: gam|p, odd: al'|p)."""
import sys
from math import gcd

def conts(word):
    al = [1, 1]
    ga = [0, 1]
    bs = [1] + list(word)
    for j in range(1, len(word) + 1):
        al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
        ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
    return al, ga

def scan(L, B, Blast):
    n = 0
    hits = []
    def rec(pre):
        nonlocal n
        if len(pre) == L - 1:
            al, ga = conts(pre)
            A, g, ap, gm = al[-1], ga[-1], al[-2], ga[-2]
            p = 1
            for x in pre[:-1]:
                p *= x
            raw = gm if L % 2 == 0 else ap
            if raw // gcd(raw, p) != 1:
                return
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
            if b <= t < q:
                n += 1
                if len(hits) < 10:
                    hits.append((tuple(pre), t, q, raw, p))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    print(f"L={L} B={B} Blast={Blast} R=1 words={n}")
    for h in hits:
        print(" ", h)

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
