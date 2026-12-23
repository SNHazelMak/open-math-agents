"""Symbolic backward imbalance, no heavy simplify."""
import sympy as sp

q = sp.symbols("q", positive=True)
S2 = q * (q + 4)

def run(depth):
    digits = sp.symbols(f"d0:{depth}")
    lam = q
    Y = sp.Integer(1)
    print("depth", depth, flush=True)
    for i in range(depth):
        lam_prev = sp.cancel(Y * (S2 - lam**2) / 2 - lam)
        b = digits[i]
        Y_prev = sp.cancel(2 * b / (lam_prev + lam))
        lam, Y = lam_prev, Y_prev
    lam_t = sp.together(lam)
    num, den = sp.fraction(lam_t)
    print("NUM", sp.factor(num))
    print("DEN", sp.factor(den))
    print("Y", sp.factor(sp.together(Y)))
    print("---", flush=True)

for d in range(1, 5):
    run(d)
