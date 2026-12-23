"""Pattern of X=n/d on condition-(i) words."""
from fractions import Fraction as F

def amin(n):
    n = abs(n)
    a = 1
    p = 2
    m = n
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

def hits(q, L):
    D = q * (q + 4)
    out = []
    def rec(prefix, lo):
        if len(prefix) == L:
            u, v = F(q, 2), F(1, 2)
            for b in reversed(prefix):
                nrm = u*u - v*v*D
                iu, iv = u/nrm, -v/nrm
                u, v = b*(1+iu), b*iv
            if (2*u+1)**2 - 4*v*v*D == 1:
                out.append((prefix, u, v))
            return
        for b in range(lo, min(q, lo+30 if L>=4 else q)):
            # full range for L=3, capped growth for L=4
            rec(prefix+[b], b)
    rec([], 1)
    return out

print("q digs X amin 2X ratio d t")
for L, qmax in ((3, 50),):
    for q in range(2, qmax):
        for digs, x, y in hits(q, L):
            n, d = x.numerator, x.denominator
            am = amin(n)
            print(q, digs, str(x), "amin", am, "2X", str(2*x), "am/2X", float(am/(2*x)), "d", d)
