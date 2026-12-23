"""Does tau ever become integral on a non-good orbit before escape?
tau = x + x', nu = -x x'. At a q-tail, tau = q (integer).
"""
import math
from fractions import Fraction

def isqrt(n):
    return int(math.isqrt(n))

def orbit_tau(k, steps=40, qcap=10**18):
    # represent x = (A + B sqrt(k)) / C in lowest terms, but k may not be squarefree.
    # Use tau, nu directly as rationals via the recurrence, starting from integers.
    a = isqrt(k)
    if a * a == k:
        return None
    g = k - a * a
    # tau0 = 0, nu0 = k
    tau = Fraction(0)
    nu = Fraction(k)
    out = []
    b_prev = 0
    for i in range(steps):
        # x = phi + theta sqrt(k), tau = 2 phi if? 
        # x + x' = tau, x x' = -nu, so x, x' are roots of T^2 - tau T - nu = 0.
        # x = (tau + sqrt(tau^2 + 4 nu))/2
        # floor: need sqrt(tau^2 + 4 nu) = sqrt( (tau^2 + 4 nu) ) which should be sqrt(k) * something.
        disc = tau * tau + 4 * nu
        # disc should be a square times k, rational.
        # Write disc = num/den and compare to k.
        # b = floor( (tau + sqrt(disc))/2 )
        # Use integer sqrt of the rational disc.
        dn, dd = disc.numerator, disc.denominator
        # sqrt(dn/dd) = sqrt(dn*dd)/dd
        if dn < 0 or dd < 0:
            return ("neg", i, out)
        s = isqrt(dn * dd)
        if s * s != dn * dd:
            return ("notsq", i, str(disc))
        # sqrt(disc) = s / dd
        # x = (tau + s/dd)/2
        # floor(x) = floor( (tau*dd + s) / (2 dd) )
        num = tau.numerator * dd // tau.denominator + s  # tau = tn/td, but dd = disc.den
        # safer:
        sqrt_disc = Fraction(s, dd)
        x_minus = (tau + sqrt_disc)  # not yet /2
        # floor((tau+sqrt)/2) = floor(num/den)/ careful
        val = tau + sqrt_disc
        # val = p/r, floor(val/2)
        p, r = val.numerator, val.denominator
        # floor(p/(2r))
        b = p // (2 * r)
        if b < b_prev:
            return ("decrease", i, b, out)
        if b > qcap:
            return ("big", i, b, out[-3:])
        out.append((b, tau.denominator, nu.denominator, str(tau)))
        if tau.denominator == 1 and i >= 2 and nu.denominator == 1:
            # possible tail: need nu = b and tau = b? tail has tau=q, nu=q if x x' = -q so nu = q, and q=b.
            if tau == b and nu == b:
                return ("TAIL", i, b, out)
        # step
        # tau' = b (tau - 2b) / (b^2 - b tau - nu)
        # nu' = -b^2 / (b^2 - b tau - nu)
        den = b * b - b * tau - nu
        if den == 0:
            return ("zeroden", i, out)
        tau = b * (tau - 2 * b) / den
        nu = -b * b / den
        b_prev = b
    return ("unresolved", out[-1] if out else None)

def good(k):
    a = isqrt(k)
    g = k - a * a
    return g > 0 and (2 * a * a) % g == 0

hits = []
den1 = []
n = 0
for k in range(2, 5000):
    if good(k):
        continue
    a = isqrt(k)
    if a * a == k:
        continue
    n += 1
    r = orbit_tau(k, steps=25)
    if r is None:
        continue
    tag = r[0]
    if tag == "TAIL":
        hits.append((k, r[1], r[2]))
    elif tag == "unresolved":
        hits.append(("unres", k, r[1]))
    # check if any tau denominator became 1 at i>=2
    if tag in ("big", "TAIL", "unresolved", "decrease"):
        pass
    # re-scan stored
print("nongood", n, "tails_or_unres", hits[:10], "count", len(hits))

# deeper: among non-good, record minimal tau-denominator after step 2, and whether it hits 1
min_den_hist = {}
examples_den1 = []
for k in range(2, 2000):
    if good(k) or isqrt(k)**2 == k:
        continue
    r = orbit_tau(k, steps=30, qcap=10**12)
    if not isinstance(r, tuple):
        continue
    # run a version that always returns the den sequence
print("phase1 done")

def den_sequence(k, steps=20):
    a = isqrt(k)
    tau = Fraction(0)
    nu = Fraction(k)
    b_prev = 0
    dens = []
    for i in range(steps):
        disc = tau * tau + 4 * nu
        dn, dd = disc.numerator, disc.denominator
        s = isqrt(dn * dd)
        if s * s != dn * dd:
            return dens, "notsq"
        sqrt_disc = Fraction(s, dd)
        val = tau + sqrt_disc
        b = val.numerator // (2 * val.denominator)
        if b < b_prev or b > 10**12:
            dens.append((i, b, tau.denominator))
            return dens, "stop"
        dens.append((i, b, tau.denominator, nu.denominator))
        den = b * b - b * tau - nu
        tau = b * (tau - 2 * b) / den
        nu = -(b * b) / den
        b_prev = b
    return dens, "max"

den1_late = []
cleared = []  # den(tau_i)=1 for some i>=2
n = 0
for k in range(2, 3000):
    if good(k) or isqrt(k)**2 == k:
        continue
    n += 1
    dens, tag = den_sequence(k, steps=15)
    for rec in dens:
        if rec[0] >= 2 and rec[2] == 1:
            den1_late.append((k, rec, tag))
            break
print("n", n, "tau_den_1_at_i>=2", len(den1_late))
print("examples", den1_late[:12])
