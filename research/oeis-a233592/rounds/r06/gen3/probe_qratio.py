"""Unique trace-zero q as a reduced rational; test parity and lambda<=q."""
from fractions import Fraction as F
import math

def cancel_pair(num, den):
    # num, den are Polys with Fraction coeffs. Extract content.
    coeffs = [c for c in list(num.d.values()) + list(den.d.values()) if c != 0]
    if not coeffs:
        return num, den
    L = 1
    for c in coeffs:
        L = math.lcm(L, c.denominator)
    ints = [abs((c * L).numerator) for c in coeffs]
    g = 0
    for i in ints:
        g = math.gcd(g, i)
    if g == 0:
        g = 1
    def sc(p):
        return Poly({k: (v * L) / g for k, v in p.d.items()})
    return sc(num), sc(den)

class Poly:
    def __init__(self, d):
        self.d = {k: (v if isinstance(v, F) else F(v)) for k, v in d.items() if v != 0}
    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly({0: o})
        keys = set(self.d) | set(o.d)
        return Poly({k: self.d.get(k, 0) + o.d.get(k, 0) for k in keys})
    def __sub__(self, o):
        if not isinstance(o, Poly):
            o = Poly({0: o})
        return Poly({k: self.d.get(k, 0) - o.d.get(k, 0) for k in set(self.d) | set(o.d)})
    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.d.items()})
        out = {}
        for k, v in self.d.items():
            for k2, v2 in o.d.items():
                out[k + k2] = out.get(k + k2, 0) + v * v2
        return Poly(out)
    def deg(self):
        return max(self.d) if self.d else -1

def q_ratio(digits):
    """Return reduced Fraction q forced by lambda=0 after these backward digits,
    or None if the q-coefficient vanishes or degree isn't 1."""
    q = Poly({1: 1})
    S2 = q * q + q * 4
    num, den = q, Poly({0: 1})
    Ynum, Yden = Poly({0: 1}), Poly({0: 1})
    for b in digits:
        diff_num = S2 * (den * den) - (num * num)
        diff_den = den * den
        t_num = Ynum * diff_num
        t_den = diff_den * Yden * 2
        prev_num = t_num * den - num * t_den
        prev_den = t_den * den
        sum_num = prev_num * den + num * prev_den
        sum_den = prev_den * den
        Ynum = sum_den * (2 * b)
        Yden = sum_num
        num, den = cancel_pair(prev_num, prev_den)
        Ynum, Yden = cancel_pair(Ynum, Yden)
    # num should be linear: A*q + B, set to 0 => q = -B/A
    if num.deg() != 1 or 1 not in num.d:
        return ("baddeg", num.deg(), sorted(num.d))
    A = num.d.get(1, 0)
    B = num.d.get(0, 0)
    if A == 0:
        return None
    return -B / A

# depth 2 closed form q=2*d0
# exhaustive small monotone (nonincreasing backward) words
odd = []
nonpos = []
bad = []
n = 0
# depth 3 exhaustive t,U <= 25
for t in range(1, 30):
    for U in range(1, t + 1):
        n += 1
        r = q_ratio([t, U])
        if not isinstance(r, F):
            bad.append((t, U, r))
            continue
        if r <= 0:
            nonpos.append((t, U, r))
            continue
        if r.numerator % 2 == 1:
            odd.append(([t, U], r))
print("depth2-style via [t] only:")
for t in range(1, 8):
    print(" ", t, q_ratio([t]))
print("depth3 n", n, "odd", len(odd), "bad", len(bad), "nonpos", len(nonpos))
print("odd ex", odd[:5], "bad ex", bad[:3])

# depths 4 and 5, bounded monotone backward digits
odd4 = []
n4 = 0
bad4 = 0
for t in range(1, 10):
    for U in range(1, t + 1):
        for V in range(1, U + 1):
            n4 += 1
            r = q_ratio([t, U, V])
            if not isinstance(r, F):
                bad4 += 1
                continue
            if r.numerator % 2 == 1 and r > 0:
                odd4.append(([t, U, V], str(r)))
print("depth4 n", n4, "odd num", len(odd4), "baddeg", bad4, "ex", odd4[:4])

odd5 = []
n5 = 0
bad5 = 0
for t in range(1, 7):
    for U in range(1, t + 1):
        for V in range(1, U + 1):
            for W in range(1, V + 1):
                n5 += 1
                r = q_ratio([t, U, V, W])
                if not isinstance(r, F):
                    bad5 += 1
                    continue
                if isinstance(r, F) and r > 0 and r.numerator % 2 == 1:
                    odd5.append(([t, U, V, W], str(r)))
print("depth5 n", n5, "odd num", len(odd5), "baddeg", bad5, "ex", odd5[:4])
