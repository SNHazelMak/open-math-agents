"""Stress-test: on non-good k, is tau_i ever an integer for i>=1?"""
import math
from fractions import Fraction

def isqrt(n):
    return int(math.isqrt(n))

def scan(k, steps, bcap):
    a = isqrt(k)
    if a * a == k:
        return "square"
    g = k - a * a
    good = (2 * a * a) % g == 0
    tau = Fraction(0)
    nu = Fraction(k)
    bprev = 0
    first_int = None
    max_b = 0
    for i in range(steps):
        disc = tau * tau + 4 * nu
        dn, dd = disc.numerator, disc.denominator
        if dn < 0:
            return ("neg", i, good)
        s = isqrt(dn * dd)
        if s * s != dn * dd:
            return ("notsq", i, good)
        val = tau + Fraction(s, dd)
        b = val.numerator // (2 * val.denominator)
        if b < bprev:
            return ("dec", i, b, good)
        max_b = b
        if b > bcap:
            return ("cap", i, b, first_int, good)
        if i >= 1 and tau.denominator == 1:
            if first_int is None:
                first_int = (i, int(tau), b, nu.denominator)
        # tail?
        if i >= 1 and tau == b and nu == b:
            return ("TAIL", i, b, good)
        den = b * b - b * tau - nu
        if den == 0:
            return ("zero", i, good)
        tau = b * (tau - 2 * b) / den
        nu = -(b * b) / den
        bprev = b
    return ("end", first_int, max_b, good)

# sanity: good k should see integer tau at i=1
print("good k=2", scan(2, 6, 10**9))
print("good k=3", scan(3, 6, 10**9))
print("good k=27", scan(27, 6, 10**9))
print("nongood k=13", scan(13, 30, 10**18))
print("nongood k=14", scan(14, 30, 10**18))

# search
found = []
n = 0
deepest_cap = 0
for k in range(2, 8000):
    a = isqrt(k)
    if a * a == k:
        continue
    g = k - a * a
    if (2 * a * a) % g == 0:
        continue
    n += 1
    r = scan(k, 40, 10**18)
    tag = r[0]
    if tag == "TAIL":
        found.append((k, r))
    elif tag == "end" and r[1] is not None:
        found.append((k, "int_tau", r[1], r[2]))
    elif tag == "cap" and r[3] is not None:
        found.append((k, "int_before_cap", r))
    elif tag == "cap":
        deepest_cap = max(deepest_cap, r[1])
    elif tag not in ("cap", "end"):
        found.append((k, r))
print("nongood", n, "anomalies", len(found), "deepest_cap_step", deepest_cap)
print("anomalies", found[:15])
