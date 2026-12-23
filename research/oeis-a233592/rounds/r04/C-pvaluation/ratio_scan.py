"""Scan distinguished words for R <= b1 and for small m0/b1.

R/T = gam/p (even L) or al'/p (odd L), lowest terms.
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
    # trial factor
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

def consider(b_inner, stats, small):
    L = len(b_inner) + 1
    al, ga = conts(b_inner)
    A, g = al[-1], ga[-1]
    ap, gm = al[-2], ga[-2]
    p = 1
    for x in b_inner[:-1]:
        p *= x
    bL = b_inner[-1]
    if (2 * bL * ap * gm) % p:
        return
    t = 2 * bL * ap * gm // p
    if t < bL:
        return
    numq = 2 * ap * g if L % 2 == 0 else 2 * A * gm
    if numq % p:
        return
    q = numq // p
    if not (bL <= t < q):
        return
    stats["words"] += 1
    if L % 2 == 0:
        raw_n, raw_d = gm, p
        Psi = ap * g + 2 * p
        rho = F(ap * Psi, g * gm * gm)
    else:
        raw_n, raw_d = ap, p
        Phi = A * gm + 2 * p
        rho = F(A * ap * ap, gm * Phi)
    G = gcd(raw_n, raw_d)
    R, T = raw_n // G, raw_d // G
    den = rho.denominator
    # skip full m0 if den is enormous and clearly > b1^2 with a prime factor > b1
    b1 = b_inner[0]
    mu = m0(den)
    if R <= b1:
        stats["R_le"] += 1
        if len(stats["R_examples"]) < 20:
            stats["R_examples"].append((b_inner[:], q, R, T, mu, den))
    if mu <= b1:
        stats["hits"] += 1
        stats["hit_examples"].append((b_inner[:], q, R, mu))
    ratio = F(mu, b1)
    if stats["min_ratio"] is None or ratio < stats["min_ratio"]:
        stats["min_ratio"] = ratio
        stats["worst"] = (b_inner[:], q, R, T, mu, den)
    if ratio <= 3 and len(small) < 30:
        small.append((ratio, b_inner[:], q, R, T, mu))

def scan_fixed_prefix(L, B, Bmid, Blast, stats, small):
    """b1..b_{L-3} <= B, b_{L-2} <= Bmid, b_{L-1} <= Blast, nondecreasing."""
    def rec(pre):
        if len(pre) == L - 1:
            consider(pre, stats, small)
            return
        lo = pre[-1] if pre else 1
        if len(pre) < L - 3:
            hi = B
        elif len(pre) == L - 3:
            hi = Bmid
        else:
            hi = Blast
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])

if __name__ == "__main__":
    L = int(sys.argv[1])
    B = int(sys.argv[2])
    Bmid = int(sys.argv[3])
    Blast = int(sys.argv[4])
    stats = {"words": 0, "R_le": 0, "hits": 0, "R_examples": [], "hit_examples": [], "min_ratio": None, "worst": None}
    small = []
    scan_fixed_prefix(L, B, Bmid, Blast, stats, small)
    print("L", L, "bounds", B, Bmid, Blast, "words", stats["words"], "R<=b1", stats["R_le"], "hits", stats["hits"])
    print("min m0/b1", stats["min_ratio"], "worst", stats["worst"])
    print("R<=b1 examples:")
    for e in stats["R_examples"]:
        print(" ", e[0], "q", e[1], "R", e[2], "T", e[3], "m0", e[4])
    print("small ratios:")
    for s in sorted(small)[:15]:
        print(" ", s)
