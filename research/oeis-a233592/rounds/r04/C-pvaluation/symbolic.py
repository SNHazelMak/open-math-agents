"""Symbolic reduced denominator of rho for small odd/even lengths."""
import sympy as sp

b1, b2, b3, b4, b5, b6 = sp.symbols("b1 b2 b3 b4 b5 b6", positive=True, integer=True)

def rho_even_or_odd(bs):
    # bs = (b1,...,b_{L-1})
    al = [1, 1]
    ga = [0, 1]
    b = [1] + list(bs)
    for j in range(1, len(bs) + 1):
        al.append(b[j] * al[j] + b[j - 1] * al[j - 1])
        ga.append(b[j] * ga[j] + b[j - 1] * ga[j - 1])
    L = len(bs) + 1
    A, g, ap, gm = al[L], ga[L], al[L - 1], ga[L - 1]
    p = sp.prod(bs[:-1])
    if L % 2 == 0:
        Psi = sp.simplify(ap * g + 2 * p)
        num, den = ap * Psi, g * gm * gm
    else:
        Phi = sp.simplify(A * gm + 2 * p)
        num, den = A * ap * ap, gm * Phi
    rho = sp.cancel(sp.together(sp.Rational(1) * num / den))
    # also X = 1/(rho-1)
    X = sp.cancel(sp.together(1 / (rho - 1)))
    return rho, X, sp.factor(sp.numer(X)), sp.factor(sp.denom(X))

for label, bs in [
    ("L4", (b1, b2, b3)),
    ("L5", (b1, b2, b3, b4)),
]:
    rho, X, nX, dX = rho_even_or_odd(bs)
    print("===", label)
    print("rho", sp.factor(rho))
    print("num X", nX)
    print("den X", dX)
    print()
