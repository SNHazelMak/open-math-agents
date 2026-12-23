"""Local (l-adic) solvability test for length-8 distinguished completions.

Given the 7-prefix data (n,h,g0,e,z) with M7 = [[g0 n, n e + z],[g0 h, e h]],
the completion parameter is s (sigma = g0 s + e), and the integrality
conditions are
   t = 2 n g0 s / z,  q = 2 n sigma / z,  k = n (n sigma + 2z)/(sigma h^2).
local_ok(prime) decides exactly whether some s in Z_l makes all three
l-integral (case analysis proved in report.md, claim C3).
"""
from math import gcd
from sympy import factorint

def v(x, p):
    if x == 0:
        return 10**9
    c = 0
    while x % p == 0:
        x //= p; c += 1
    return c

def local_ok(p, n, h, g0, e, z):
    vz, v2, vn, vh, vg = v(z, p), (1 if p == 2 else 0), v(n, p), v(h, p), v(g0, p)
    ve = v(e, p)
    if vh > 0:
        M = v(2*z, p)+2*vh
        m1 = max(vg, vz-v2, 0)
        mod = p**min(M, m1)
        return (2*z+n*e) % mod == 0
    m1 = max(vg, vz-v2-vn, 0)
    lo = vz-v2-vn
    hi = vn+vz+v2  # covers vn=0 case: hi = vz+v2
    if ve < m1:
        return lo <= ve <= hi
    return m1 <= hi

def relevant_primes(n, h, g0, e, z):
    ps = set(factorint(2*z*h*g0).keys())
    return sorted(ps)

def local_fail(n, h, g0, e, z):
    return [p for p in relevant_primes(n, h, g0, e, z) if not local_ok(p, n, h, g0, e, z)]

def brute_local(p, n, h, g0, e, z, N):
    """Brute-force check over s mod p^N (for testing local_ok)."""
    from fractions import Fraction as Fr
    def vq(x):
        return v(x.numerator, p)-v(x.denominator, p)
    for s in range(p**N):
        sig = g0*s+e
        if sig == 0:
            continue
        t = Fr(2*n*g0*s, z); q = Fr(2*n*sig, z); k = Fr(n*(n*sig+2*z), sig*h*h)
        if (s == 0 or vq(t) >= 0) and vq(q) >= 0 and vq(k) >= 0:
            return True
    return False
