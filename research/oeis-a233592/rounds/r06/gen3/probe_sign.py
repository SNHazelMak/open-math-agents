"""Sign and factorisation of the trace-zero numerator."""
import sympy as sp

q = sp.symbols("q", positive=True)
S2 = q * (q + 4)

def lam_num(depth):
    digits = sp.symbols(f"d0:{depth}")
    lam = q
    Y = sp.Integer(1)
    for i in range(depth):
        lam_prev = sp.cancel(Y * (S2 - lam**2) / 2 - lam)
        Y_prev = sp.cancel(2 * digits[i] / (lam_prev + lam))
        lam, Y = lam_prev, Y_prev
    num, den = sp.fraction(sp.together(lam))
    # clear content
    num = sp.factor(num)
    return digits, num, sp.factor(den)

for depth in (3, 4, 5):
    digits, num, den = lam_num(depth)
    print("DEPTH", depth)
    print("NUM", num)
    print("DEN", den)
    # collect as polynomial in q
    num_e = sp.expand(num)
    print("AS_POLY_Q", sp.collect(num_e, q))
    # try factor over integers
    print("FACTOR", sp.factor(num_e))
    print("---")
