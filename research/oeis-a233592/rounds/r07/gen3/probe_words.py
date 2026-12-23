"""Check p|den(X), p>2X on known (i)-words and a short exhaustive L=4,5 slice."""
from fractions import Fraction as F
from math import isqrt

def mul(u, v, D):
    return (u[0]*v[0] + u[1]*v[1]*D, u[0]*v[1] + u[1]*v[0])

def inv(u, D):
    n = u[0]*u[0] - u[1]*u[1]*D
    return (u[0]/n, -u[1]/n)

def chain(q, digs):
    D = q*(q+4)
    r = (F(q, 2), F(1, 2))
    for b in reversed(digs):
        ir = inv(r, D)
        r = (b*(1+ir[0]), b*ir[1])
    return r, D

def mpf(n):
    n = abs(int(n))
    if n <= 1:
        return 1
    best = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            best = p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        best = max(best, n)
    return best

def check(q, digs, label=""):
    (x, y), D = chain(q, digs)
    cond = (2*x+1)**2 - 4*y*y*D
    p = mpf(x.denominator)
    twoX = 2*x
    print(label, "q", q, "w", digs, "X", x, "cond", cond, "pmax", p, "2X", twoX, "OBSTRUCT" if p > twoX else "NO_OBSTRUCT")

def search(L, qmax, bmax):
    bad = []
    hits = 0
    for q in range(2, qmax):
        D = q*(q+4)
        def rec(pref, lo):
            nonlocal hits
            if len(pref) == L:
                (x, y), _ = chain(q, pref)
                if (2*x+1)**2 - 4*y*y*D == 1:
                    hits += 1
                    p = mpf(x.denominator)
                    if not (p > 2*x):
                        bad.append((q, tuple(pref), x, p))
                return
            for b in range(lo, min(q, bmax)):
                rec(pref+[b], b)
        rec([], 1)
    print("search L", L, "hits", hits, "no_obstruct", len(bad), bad[:10])

if __name__ == "__main__":
    check(6, [1, 1, 4], "fam")
    check(10, [1, 2, 8], "fam")
    check(18, [1, 1, 1, 12], "L4")
    check(30, [1, 1, 2, 24], "L4b")
    check(48, [1, 1, 1, 1, 30], "L5")
    check(78, [1, 1, 1, 2, 60], "L5b")
    # family (1,1,m,12m) q=12m+6
    for m in (1, 2, 5, 20):
        check(12*m+6, [1, 1, m, 12*m], f"f4-{m}")
    search(3, 40, 20)
