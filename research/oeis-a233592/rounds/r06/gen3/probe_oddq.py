"""Is the trace-zero q always even? Random digits, depths 2..7."""
from fractions import Fraction as F
import math
import random

def trace_zero_q(digits):
    """digits[0]=b_{N-1}=t, digits[1]=b_{N-2}, ... backward.
    Return the rational q forced by lambda_start = 0, or None if the
    linear coefficient of q vanishes.
    We carry lambda = alpha*q + beta, with alpha,beta rational, and
    S^2 = q(q+4) = q^2+4q, so the recurrence is quadratic. Better to
    solve the polynomial condition directly by tracking numerator as
    a polynomial in q via fractions of polynomials is heavy.
    Instead evaluate the backward map symbolically with q kept, using
    that each step is a rational function, and set final lambda=0.
    Use two evaluations to interpolate if lambda is fractional linear in q?
    It is NOT linear. Use exact rational function via a simple poly class.
    """
    # Represent lambda as a rational function by clearing: use sympy-free
    # polynomial arithmetic with Fraction coefficients, dict degree->coeff.
    # From the closed recurrence it's easier to use the (u,v) chain
    # forward from unknown q... backward from alpha.
    # u,v start at q/2, 1/2. Each backward step:
    # nrm = u^2 - v^2 D, D=q(q+4)
    # u' = b(1 + u/nrm), v' = b(-v/nrm)
    # We'll use sympy for reliability on small depth only through random
    # substitution: lambda as function of q is a ratio of polynomials.
    # Fit by evaluating the numerator condition at many integer q and
    # see the gcd of (values of the cleared numerator).
    return None

# Direct: for a fixed digit tuple (backward), compute the polynomial
# numerator of lambda using integer arithmetic with q symbolic via
# a tiny poly type.

class Poly:
    def __init__(self, d):
        self.d = {k: F(v) for k, v in d.items() if v != 0}
    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly({0: o})
        keys = set(self.d) | set(o.d)
        return Poly({k: self.d.get(k, 0) + o.d.get(k, 0) for k in keys})
    def __sub__(self, o):
        return self + (o * F(-1) if not isinstance(o, Poly) else Poly({k: -v for k, v in o.d.items()}))
    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.d.items()})
        out = {}
        for k, v in self.d.items():
            for k2, v2 in o.d.items():
                out[k + k2] = out.get(k + k2, 0) + v * v2
        return Poly(out)
    def __truediv__(self, o):
        # only divide by a rational constant
        return Poly({k: v / o for k, v in self.d.items()})
    def degree(self):
        return max(self.d) if self.d else -1

def backward_num(digits):
    """Return numerator polynomial of lambda after len(digits) backward steps,
    and denominator polynomial. q is the indeterminate."""
    # lam = q, Y = 1
    # lam_prev = Y/2 * (S2 - lam^2) - lam, S2 = q^2+4q
    # Represent lam = num/den as Polys.
    q = Poly({1: 1})
    S2 = q * q + q * 4
    num, den = q, Poly({0: 1})  # lam = q/1
    Ynum, Yden = Poly({0: 1}), Poly({0: 1})
    for b in digits:
        # lam_prev = Y/2 * (S2 - lam^2) - lam
        # = (Ynum/Yden)/2 * (S2 - num^2/den^2) - num/den
        # = Ynum/(2 Yden) * (S2 den^2 - num^2)/den^2 - num/den
        # common denominator: 2 Yden den^2
        lam2_num = num * num
        lam2_den = den * den
        # S2 - lam^2 = (S2 * lam2_den - lam2_num) / lam2_den
        diff_num = S2 * lam2_den - lam2_num
        diff_den = lam2_den
        # (Y/2)*diff = Ynum * diff_num / (2 Yden * diff_den)
        t_num = Ynum * diff_num
        t_den = diff_den * Yden * 2
        # subtract lam = num/den: common den t_den * den
        # prev = t_num/t_den - num/den = (t_num * den - num * t_den) / (t_den * den)
        prev_num = t_num * den - num * t_den
        prev_den = t_den * den
        # Y_prev = 2b / (lam_prev + lam) = 2b / (prev_num/prev_den + num/den)
        # sum = (prev_num * den + num * prev_den) / (prev_den * den)
        sum_num = prev_num * den + num * prev_den
        sum_den = prev_den * den
        Ynum = sum_den * (2 * b)
        Yden = sum_num
        num, den = prev_num, prev_den
        # cancel content of integer coefficients to keep size down
        num, den = cancel_content(num, den)
        Ynum, Yden = cancel_content(Ynum, Yden)
    return num, den

def cancel_content(num, den):
    coeffs = list(num.d.values()) + list(den.d.values())
    if not coeffs:
        return num, den
    # integer content
    ints = []
    dens = []
    for c in coeffs:
        ints.append(abs(c.numerator))
        dens.append(c.denominator)
    g = 0
    for i in ints:
        g = math.gcd(g, i)
    if g == 0:
        return num, den
    # also clear a common denominator of coefficients
    from math import lcm
    L = 1
    for d in dens:
        L = math.lcm(L, d)
    def scale(p, sgn=1):
        return Poly({k: (v * L) / g for k, v in p.d.items()})
    # make leading coefficients positive-ish: if both den leading negative, flip
    return scale(num), scale(den)

def reduced_q_parity(digits, samples=12):
    """Interpolate is unnecessary: evaluate num(q)=0 is high degree.
    Instead compute num/den as a rational function and use that
    trace-zero means num(q)=0. We want whether every positive rational
    root has even numerator. Sample random positive integer digits and
    compute the rational function's numerator's content mod 2 by
    evaluating a linear solve? 
    For random digits, run the (u,v) recurrence with q symbolic is what
    backward_num does. Then set num(q)=0 and see the polynomial.
    If the polynomial is always divisible by 2 in a way that odd roots
    are impossible, check num at odd integers never zero, AND check
    whether an odd integer root exists by trying to see factors.
    Cheap test: for random digit tuples, evaluate whether num(q) can be
    0 for an odd positive integer q larger than all digits, by checking
    the ratio if degree in a special form.
    Simpler falsification: use the chain from a guessed odd q and see
    if lambda can be 0. That's condition (i), already partly searched.
    Here: compute the polynomial num and factor out powers of 2 from
    content, then test odd integer q up to a bound whether num(q)=0.
    """
    num, den = backward_num(digits)
    # content
    return num

def eval_poly(p, qv):
    s = F(0)
    qq = F(1)
    # horner by degree
    if not p.d:
        return F(0)
    deg = max(p.d)
    acc = F(0)
    for k in range(deg, -1, -1):
        acc = acc * qv + p.d.get(k, 0)
    return acc

random.seed(1)
odd_roots = []
checked = 0
for depth in range(2, 7):
    for trial in range(40):
        # monotone-capable digits: nondecreasing toward the tail, so
        # backward digits are nonincreasing: d0 >= d1 >= ... >= 1
        d0 = random.randint(1, 12)
        digs = [d0]
        for _ in range(depth - 1):
            digs.append(random.randint(1, digs[-1]))
        num, den = backward_num(digs)
        checked += 1
        # test odd q from max(digs)+1 to max(digs)+30
        top = max(digs)
        for qv in range(top + 1 if (top + 1) % 2 else top + 2, top + 40, 2):
            if eval_poly(num, qv) == 0:
                odd_roots.append((digs, qv))
print("checked digit tuples", checked, "odd integer roots", len(odd_roots))
print("examples", odd_roots[:8])

# also: for depth 3 closed form, scan all small monotone digits for odd q
odd_d3 = []
for t in range(1, 40):
    for U in range(1, t + 1):
        # q = 2 t^2 (U+1) / (2 U (t+1) + t)
        num = 2 * t * t * (U + 1)
        den = 2 * U * (t + 1) + t
        if num % den == 0:
            q = num // den
            if q % 2 == 1 and q > t:
                odd_d3.append((t, U, q))
print("depth3 odd integer q", len(odd_d3), odd_d3[:8])
