"""Is max(mpf(n), mpf(d)) > 2X for every (i)-solution?"""
from fractions import Fraction as F

def chain_cond(q, digs):
    D = q * (q + 4)
    # iterative backward with Fractions
    x, y = F(q, 2), F(1, 2)
    for b in reversed(digs):
        # inv
        nrm = x*x - y*y*D
        ix, iy = x/nrm, -y/nrm
        x, y = b*(1+ix), b*iy
    cond = (2*x+1)**2 - 4*y*y*D
    return x, cond

def mpf(n):
    n = abs(int(n))
    if n <= 1:
        return 1
    best = 1
    # strip 2
    while n % 2 == 0:
        best = 2
        n //= 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            best = p
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        best = max(best, n)
    return best

def search(L, qmax, bmax):
    hits = 0
    fail = []
    smoothish = []
    for q in range(2, qmax):
        def rec(pref, lo):
            nonlocal hits
            if len(pref) == L:
                x, cond = chain_cond(q, pref)
                if cond == 1:
                    hits += 1
                    n, d = abs(x.numerator), abs(x.denominator)
                    p = max(mpf(n), mpf(d))
                    if not (p > 2 * x):
                        fail.append((q, tuple(pref), str(x), p, str(2*x)))
                    elif x >= 1 and len(smoothish) < 8:
                        smoothish.append((q, tuple(pref), str(x), p, str(2*x)))
                return
            hi = min(q, bmax)
            for b in range(lo, hi):
                rec(pref + [b], b)
        rec([], 1)
    print("L", L, "q<", qmax, "b<", bmax, "hits", hits, "FAIL", len(fail))
    print("fails", fail[:12])
    print("X>=1 samples", smoothish)

if __name__ == "__main__":
    search(3, 60, 30)
    search(4, 24, 10)
