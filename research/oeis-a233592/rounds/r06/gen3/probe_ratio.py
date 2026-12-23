"""Minimum a_min/(2X) on condition-(i) words."""
from fractions import Fraction as F

def amin(n):
    n = abs(int(n))
    a, p, m = 1, 2, n
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            a *= p ** ((e + 1) // 2)
        p += 1 if p == 2 else 2
    if m > 1:
        a *= m
    return a

def scan(L, qmax):
    best = None
    count = 0
    below2 = []
    for q in range(2, qmax):
        D = q * (q + 4)
        def rec(prefix, lo):
            nonlocal best, count
            if len(prefix) == L:
                u, v = F(q, 2), F(1, 2)
                for b in reversed(prefix):
                    nrm = u*u - v*v*D
                    iu, iv = u/nrm, -v/nrm
                    u, v = b*(1+iu), b*iv
                if (2*u+1)**2 - 4*v*v*D == 1 and u > 0:
                    count += 1
                    n, d = u.numerator, u.denominator
                    am = amin(n)
                    ratio = F(am) / (2 * u)
                    rec_ = (ratio, q, tuple(prefix), str(u), am)
                    if best is None or ratio < best[0]:
                        best = rec_
                    if ratio < 2:
                        below2.append(rec_)
                return
            for b in range(lo, q):
                rec(prefix + [b], b)
        rec([], 1)
    return count, best, below2

for L, qmax in ((3, 60), (4, 20)):
    count, best, below2 = scan(L, qmax)
    print("L", L, "qmax", qmax, "hits", count)
    if best:
        print(" best", best[0], "q", best[1], "digs", best[2], "X", best[3], "amin", best[4])
    print(" below2", len(below2))
    for r in below2[:6]:
        print("  ", r)
