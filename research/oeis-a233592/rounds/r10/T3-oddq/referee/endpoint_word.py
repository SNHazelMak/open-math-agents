"""Symbolic test of the L=5 depth-4 odd endpoint word (q = 657 mod 10080, N = 6).

A hit at x_0 = sqrt k needs 1 + 1/x_1 = sqrt(k)/m, so the rational part X(q) of
1 + 1/x_1 in Q(q)(S), S^2 = q(q+4), must vanish.  We compute X(q) exactly as a
rational function and list its integer roots in the class.

py -X utf8 -B endpoint_word.py
"""
import sys
from fractions import Fraction as F
import sympy as sp

sys.path.insert(0, ".")
import check  # noqa: E402

q = sp.symbols("q")
S2 = q * (q + 4)


def mul(a, b):
    return (sp.together(a[0] * b[0] + S2 * a[1] * b[1]), sp.together(a[0] * b[1] + a[1] * b[0]))


def inv(a):
    n = sp.together(a[0] ** 2 - S2 * a[1] ** 2)
    return (sp.together(a[0] / n), sp.together(-a[1] / n))


rows = check.tree(F(5), 10000, 4, 1)
ep = [r for r in rows if r[0] == "endpoint"][0]
s, n, digs = ep[1], ep[2], ep[4]
forms = [sp.Rational(d[0].numerator, d[0].denominator) * q + sp.Rational(d[1].numerator, d[1].denominator) for d in digs]
print("class", s, "mod", n, "true N", ep[5])
print("digits b_5..b_1:", forms)
x = (q / 2, sp.Rational(1, 2))
for b in forms:
    i = inv(x)
    x = (sp.together(b * (1 + i[0])), sp.together(b * i[1]))
i = inv(x)
X = sp.factor(sp.together(1 + i[0]))
num, den = sp.fraction(X)
print("rational part numerator degree", sp.degree(num, q))
roots = [r for r in sp.Poly(num, q).all_roots() if r.is_integer]
print("integer roots of numerator:", roots)
print("integer roots in class and >= 10000:", [r for r in roots if r >= 10000 and (r - s) % n == 0])
