"""Check the individual examples quoted in the report (C2, C4, C5, D1, D3, D4) and the D2 resultant."""
from math import gcd
from fractions import Fraction as Fr
from sympy import factorint, symbols, resultant, factor, expand
from audit import word_data, m0, v

for w in [(2, 2, 2), (5, 5, 5), (1, 1, 1, 1), (2, 2, 3, 8), (3, 4, 4, 14), (2, 2, 2, 2, 2), (2, 2, 5, 5, 5)]:
    d = word_data(w)
    if d is None:
        print(w, "NOT distinguished/ordered")
        continue
    gm, p, ap = d['gm'], d['p'], d['ap']
    R_even = gm // gcd(gm, p)
    print(w, "L", d['L'], "t", d['t'], "q", d['q'], "rho", d['rho'], "den", factorint(d['den']),
          "m0", m0(d['den']), "gam", gm, "al'", ap, "p", p, "R(gam)", R_even, "R(al')", ap // gcd(ap, p),
          "F", gm // w[0])

# D1: (1,1,1,1) v_3(den)
d = word_data((1, 1, 1, 1))
print("D1 v3(den)", v(3, d['den']), "v3(gam)", v(3, d['gm']), "v3(p)", v(3, d['p']), "v3(al')", v(3, d['ap']))
d = word_data((2, 2, 3, 8))
print("D1b rho num", d['rho'].numerator, "den", d['rho'].denominator)

# D2: resultant in b4 for L=5
b1, b2, b3, b4 = symbols('b1 b2 b3 b4', positive=True)
bs = [1, b1, b2, b3, b4]
al = [1, 1]
ga = [0, 1]
for j in range(1, 5):
    al.append(bs[j] * al[j] + bs[j - 1] * al[j - 1])
    ga.append(bs[j] * ga[j] + bs[j - 1] * ga[j - 1])
A, ap, gm = expand(al[5]), expand(al[4]), expand(ga[4])
p = b1 * b2 * b3
Phi = expand(A * gm + 2 * p)
num = expand(gm * Phi)
den = expand(A * ap ** 2 - gm * Phi)
res = factor(resultant(num, den, b4))
print("D2 resultant:", res)
F2 = (b2 + 1) * (b3 + 1) - 1
print("D2 claimed form matches:", expand(res - (-2 * b1 ** 2 * b2 * b3 * F2 * ap ** 3)) == 0)
print("gam/b1 at L=5 =", factor(gm / b1))
