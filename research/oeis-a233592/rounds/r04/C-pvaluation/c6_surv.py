"""List C6 survivors: m0 of the part of den(rho) coprime to 2p is <= b1.
Print the 2-adic and p-supported contribution that must finish the job.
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

def factor(n):
    n = abs(int(n))
    f = {}
    if n <= 1:
        return f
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
        f[x] = 1
    return f

def m0_from_factor(f):
    m = 1
    for p, e in f.items():
        m *= p ** ((e + 1) // 2)
    return m

def v_of(f, p):
    return f.get(p, 0)

def scan(L, B, Blast, show=25):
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
            if p == 0 or (2 * b * ap * gm) % p:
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
                Psi = ap * g + 2 * p
                rho = F(ap * Psi, g * gm * gm)
                tail = Psi
            else:
                Phi = A * gm + 2 * p
                rho = F(A * ap * ap, gm * Phi)
                tail = Phi
            den = rho.denominator
            fd = factor(den)
            fp = factor(p)
            new = {}
            twop = {}
            for ell, e in fd.items():
                if ell == 2 or ell in fp:
                    twop[ell] = e
                else:
                    new[ell] = e
            b1 = pre[0]
            mu_new = m0_from_factor(new)
            if mu_new > b1:
                return
            mu = m0_from_factor(fd)
            raw = ap if L % 2 else gm
            G = gcd(raw, p)
            R = raw // G
            # valuation detail at each prime dividing 2p
            detail = []
            primes = set(fp) | {2} | set(twop)
            for ell in sorted(primes):
                detail.append((
                    ell,
                    fd.get(ell, 0),
                    fp.get(ell, 0),
                    # continuant vals via multiplicity
                    multiplicity(ell, tail),
                    multiplicity(ell, ap),
                    multiplicity(ell, gm),
                    multiplicity(ell, A),
                    multiplicity(ell, g),
                    multiplicity(ell, b1),
                ))
            rows.append((F(mu, b1), mu, b1, R, tuple(pre), q, den, new, twop, detail, t))
            return
        lo = pre[-1] if pre else 1
        hi = Blast if len(pre) == L - 2 else B
        for x in range(lo, hi + 1):
            rec(pre + [x])
    rec([])
    rows.sort()
    print(f"L={L} B={B} Blast={Blast} words={words} C6-survivors={len(rows)}")
    if not rows:
        return
    print("min m0/b1", rows[0][0], "max", rows[-1][0])
    hits = [r for r in rows if r[1] <= r[2]]
    print("full (ii) hits", len(hits))
    for r in rows[:show]:
        print(f" ratio {r[0]} m0 {r[1]} b1 {r[2]} R {r[3]} inner {r[4]} q {r[5]} t {r[10]}")
        print(f"   den {r[6]} new {r[7]} 2p-part {r[8]}")
        print(f"   (ell,vden,vp,vtail,vap,vgm,vA,vg,vb1) {r[9]}")

def multiplicity(ell, x):
    e = 0
    if x < 0:
        x = -x
    if x == 0:
        return 10**9
    while x % ell == 0:
        x //= ell
        e += 1
    return e

if __name__ == "__main__":
    scan(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 15)
