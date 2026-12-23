# Complete enumeration, for each j, of L=5 distinguished defect candidates.
# Bounds proved in report.md C4/C5. Exact integer arithmetic only.
# Run: py -X utf8 enum_j.py
from math import isqrt, gcd

def f1_prefixes(j):
    """Yield (b1,b2,b3) with b1<=b2<=b3, r4=j/(j-1), i.e. Nu*(j-1)=p."""
    s = j - 1
    out = []
    # b1 <= 3*s, and b1 > j*sqrt(2) so b1 >= isqrt(2*j*j)+1
    b1_lo = isqrt(2 * j * j) + 1
    b1_hi = 3 * s
    if b1_lo > b1_hi:
        return out
    for b1 in range(b1_lo, b1_hi + 1):
        if b1 <= s:
            continue
        # b2 > s*b1/(b1-s), b2 <= s*(2*b1+1)/(b1-s), b2 >= b1
        den = b1 - s
        # lower: smallest integer b2 with (b1-s)*b2 > s*b1
        b2_lo = s * b1 // den + 1
        if b2_lo < b1:
            b2_lo = b1
        # upper: (b1-s)*b2 <= s*(2*b1+1)
        b2_hi = s * (2 * b1 + 1) // den
        if b2_hi < b2_lo:
            continue
        for b2 in range(b2_lo, b2_hi + 1):
            Delta = b1 * b2 - s * (b1 + b2)
            if Delta <= 0:
                continue
            num = s * b2 * (b1 + 1)
            if num % Delta != 0:
                continue
            b3 = num // Delta
            if b3 < b2:
                continue
            # verify the identity exactly
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            if Nu * s != p:
                raise SystemExit("identity fail")
            out.append((b1, b2, b3))
    return out

def f2_prefixes(j):
    """Yield (b1,b2,b3) with r4 = j/(j-2), i.e. excess 2/(j-2). Requires j>=3."""
    out = []
    if j < 3:
        return out
    s2 = j - 2
    # 2*b1^2 <= s2*(3*b1+1), so b1 is at most the positive root, safely < (3*s2+1)/2 + something.
    # (3*s2 + sqrt(9*s2^2+8*s2))/4 < (3*s2+1)/2.
    b1_lo = isqrt(2 * j * j) + 1
    b1_hi = (3 * s2 + 1) // 2 + 1
    if b1_lo > b1_hi:
        return out
    for b1 in range(max(b1_lo, 1), b1_hi + 1):
        if 2 * b1 * b1 > s2 * (3 * b1 + 1):
            continue
        den = 2 * b1 - s2
        if den <= 0:
            continue
        # b2 > s2*b1/(2*b1-s2)
        b2_lo = s2 * b1 // den + 1
        if b2_lo < b1:
            b2_lo = b1
        b2_hi = s2 * (2 * b1 + 1) // den
        if b2_hi < b2_lo:
            continue
        for b2 in range(b2_lo, b2_hi + 1):
            Delta = 2 * b1 * b2 - s2 * (b1 + b2)
            if Delta <= 0:
                continue
            num = s2 * b2 * (b1 + 1)
            if num % Delta != 0:
                continue
            b3 = num // Delta
            if b3 < b2:
                continue
            p = b1 * b2 * b3
            Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
            if Nu * s2 != 2 * p:
                raise SystemExit(("f2 identity fail", j, b1, b2, b3, Nu, p))
            out.append((b1, b2, b3))
    return out

def test_prefix(b1, b2, b3, j, z, u):
    """Return a hit tuple or None. z = j-f must be positive."""
    if z <= 0 or j * j * u >= b1 * b1:
        return None
    p = b1 * b2 * b3
    Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
    al3 = b1 * b2 + b1 + b2
    al4 = p + Nu
    ga4 = b1 * (b2 * b3 + b2 + b3)
    # integrality of z,j vs gcd decomposition is guaranteed by the fraction equation
    # when z=j-1 (f=1) or z=j-2 (f=2). Check al4*z == j*p.
    if al4 * z != j * p:
        return "ratio-mismatch"
    m = isqrt(j * j * u)
    if b1 < m + 1:
        return None
    den = p * p * m * m - u * ga4 * ga4 * z * z
    if den <= 0:
        return None
    num = 2 * u * ga4 * p * z * z
    if num % den != 0:
        return None
    A = num // den
    extra = b3 * al3
    if A <= extra or (A - extra) % al4 != 0:
        return None
    b4 = (A - extra) // al4
    if b4 < b3:
        return None
    # distinguished t,q
    # t = 2*b4*al4*ga4/p, q+2 = 2*j*ga5/z, but check via closed forms
    ga5 = b4 * ga4 + b3 * b1 * (b2 + 1)
    # q+2 = 2*al4*ga5/p must be integer, q > t >= b4
    if (2 * al4 * ga5) % p != 0:
        return None
    q2 = (2 * al4 * ga5) // p
    if q2 % 2:
        return None
    # actually q2 should be integer already; q = q2-2
    if (2 * b4 * al4 * ga4) % p != 0:
        return None
    t = (2 * b4 * al4 * ga4) // p
    q = q2 - 2
    if not (b4 <= t < q):
        return None
    return (u, b1, b2, b3, b4, j, z, m, t, q, A)

def crosscheck(B=20, J=30):
    """Every brute prefix with b_i<=B and j<=J inside the size window is enumerated."""
    f1 = set()
    f2 = set()
    for j in range(2, J + 1):
        for t in f1_prefixes(j):
            f1.add((j,) + t)
        for t in f2_prefixes(j):
            f2.add((j,) + t)
    missed = 0
    for b1 in range(1, B + 1):
        for b2 in range(b1, B + 1):
            for b3 in range(b2, B + 1):
                p = b1 * b2 * b3
                Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
                if Nu and p % Nu == 0:
                    j = p // Nu + 1
                    if 2 <= j <= J and b1 * b1 > 2 * j * j and (j, b1, b2, b3) not in f1:
                        missed += 1
                        print("MISSED f1", j, b1, b2, b3)
                if Nu and (2 * p) % Nu == 0:
                    s2 = (2 * p) // Nu
                    j = s2 + 2
                    if 3 <= j <= J and b1 * b1 > 2 * j * j and (j, b1, b2, b3) not in f2:
                        missed += 1
                        print("MISSED f2", j, b1, b2, b3)
    print("crosscheck missed", missed, "f1set", len(f1), "f2set", len(f2))

def main():
    J = 100
    n1 = n2 = 0
    hits = []
    denpos = 0
    for j in range(2, J + 1):
        prefs = f1_prefixes(j)
        n1 += len(prefs)
        for b1, b2, b3 in prefs:
            for u in (2, 3, 5, 6, 7):
                if j * j * u >= b1 * b1:
                    continue
                # f < 3/sqrt(u): f=1, so 1 < 3/sqrt(u) always for u<9
                r = test_prefix(b1, b2, b3, j, j - 1, u)
                if r == "ratio-mismatch":
                    raise SystemExit(("f1 mismatch", j, b1, b2, b3))
                if r is not None:
                    hits.append(("f1",) + r)
                # count den>0 roughly inside test; skip
        if j >= 3:
            prefs2 = f2_prefixes(j)
            n2 += len(prefs2)
            if prefs2 and j <= 15:
                print("f2", j, prefs2)
            for b1, b2, b3 in prefs2:
                u = 2
                if j * j * u >= b1 * b1:
                    continue
                # f=2 < 3/sqrt(2)≈2.121, yes 2<2.121
                r = test_prefix(b1, b2, b3, j, j - 2, u)
                if r == "ratio-mismatch":
                    raise SystemExit(("f2 mismatch", j, b1, b2, b3))
                if r is not None:
                    hits.append(("f2",) + r)
    print("J", J, "f1 prefixes", n1, "f2 prefixes", n2, "hits", len(hits))
    for h in hits[:20]:
        print(h)

if __name__ == "__main__":
    main()
