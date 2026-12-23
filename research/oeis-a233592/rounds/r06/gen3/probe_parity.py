"""Reduced trace-zero q via polynomial Euclid. Test 2-adic parity."""
from fractions import Fraction as F
import math

class P:
    __slots__ = ("d",)
    def __init__(self, d):
        self.d = {}
        for k, v in d.items():
            v = v if isinstance(v, F) else F(v)
            if v != 0:
                self.d[k] = v
    def deg(self):
        return max(self.d) if self.d else -1
    def lc(self):
        return self.d[self.deg()] if self.d else F(0)
    def __add__(self, o):
        if not isinstance(o, P):
            o = P({0: o})
        keys = set(self.d) | set(o.d)
        return P({k: self.d.get(k, 0) + o.d.get(k, 0) for k in keys})
    def __sub__(self, o):
        if not isinstance(o, P):
            o = P({0: o})
        return P({k: self.d.get(k, 0) - o.d.get(k, 0) for k in set(self.d) | set(o.d)})
    def __mul__(self, o):
        if not isinstance(o, P):
            return P({k: v * o for k, v in self.d.items()})
        out = {}
        for k, v in self.d.items():
            for k2, v2 in o.d.items():
                out[k + k2] = out.get(k + k2, 0) + v * v2
        return P(out)
    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})
    def monic(self):
        if not self.d:
            return P({})
        c = self.lc()
        return P({k: v / c for k, v in self.d.items()})
    def shift(self, k, c):
        # self - c * x^k * other handled outside
        return self

def pgcd(a, b):
    a, b = a.monic() if a.d else a, b.monic() if b.d else b
    while b.d:
        if a.deg() < b.deg():
            a, b = b, a
        # subtract lc ratio * x^{da-db} * b
        da, db = a.deg(), b.deg()
        coef = a.lc() / b.lc()
        nd = dict(a.d)
        for k, v in b.d.items():
            kk = k + da - db
            nd[kk] = nd.get(kk, F(0)) - coef * v
            if nd[kk] == 0:
                del nd[kk]
        a, b = b, P(nd)
        if b.d:
            b = b.monic()
    return a.monic() if a.d else a

def div_exact(a, g):
    """a / g assuming g divides a. Returns quotient poly."""
    if not g.d:
        raise ZeroDivisionError
    # polynomial division
    a = P(dict(a.d))
    q = {}
    gmon = g.lc()
    while a.d and a.deg() >= g.deg():
        k = a.deg() - g.deg()
        c = a.lc() / gmon
        q[k] = c
        nd = dict(a.d)
        for j, v in g.d.items():
            kk = j + k
            nd[kk] = nd.get(kk, F(0)) - c * v
            if nd[kk] == 0:
                del nd[kk]
        a = P(nd)
    return P(q)

def q_of(digits):
    q = P({1: 1})
    S2 = q * q + q * 4
    num, den = q, P({0: 1})
    Yn, Yd = P({0: 1}), P({0: 1})
    for b in digits:
        diff_n = S2 * (den * den) - (num * num)
        t_n = Yn * diff_n
        t_d = (den * den) * Yd * 2
        prev_n = t_n * den - num * t_d
        prev_d = t_d * den
        sum_n = prev_n * den + num * prev_d
        sum_d = prev_d * den
        Yn, Yd = sum_d * (2 * b), sum_n
        g = pgcd(prev_n, prev_d)
        if g.deg() > 0:
            prev_n, prev_d = div_exact(prev_n, g), div_exact(prev_d, g)
        g2 = pgcd(Yn, Yd)
        if g2.deg() > 0:
            Yn, Yd = div_exact(Yn, g2), div_exact(Yd, g2)
        num, den = prev_n, prev_d
    if num.deg() != 1:
        return ("deg", num.deg())
    A = num.d.get(1, F(0))
    B = num.d.get(0, F(0))
    if A == 0:
        return None
    return -B / A

def scan(depth, bound):
    odd = []
    bad = 0
    n = 0
    even_int = 0
    # nonincreasing positive digits, each <= bound, length = depth
    def rec(prefix):
        nonlocal n, bad, even_int
        if len(prefix) == depth:
            n += 1
            r = q_of(prefix)
            if not isinstance(r, F):
                bad += 1
                return
            if r.denominator == 1 and r > 0 and r.numerator % 2 == 0:
                even_int += 1
            if r > 0 and r.denominator == 1 and r.numerator % 2 == 1:
                odd.append((prefix, str(r)))
            return
        lo_max = prefix[-1] if prefix else bound
        for b in range(1, lo_max + 1):
            rec(prefix + [b])
    rec([])
    return n, bad, even_int, odd

print("good-case checks", [(t, str(q_of([t, 1]))) for t in (2, 3, 5)])
print("family reverse", str(q_of([4, 1, 1, 1])), str(q_of([4, 1, 1])))
for depth, bound in ((3, 18), (4, 8), (5, 5), (6, 4)):
    n, bad, even_int, odd = scan(depth, bound)
    print(f"depth {depth} bound {bound}: n={n} bad={bad} even_int={even_int} odd_num={len(odd)} ex={odd[:3]}")
