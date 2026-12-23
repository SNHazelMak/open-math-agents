import sympy as sp

b1, b2, b3 = sp.symbols("b1 b2 b3", integer=True, positive=True)
p = b1 * b2 * b3
Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
al4 = sp.expand(p + Nu)
ga4 = sp.expand(b1 * (b2 * b3 + b2 + b3))
print("al4 - ga4 =", sp.factor(sp.expand(al4 - ga4)))
print("al4 + ga4 =", sp.factor(sp.expand(al4 + ga4)))
Q = sp.expand(al4 * (al4**2 - ga4**2) - 2 * p * ga4)
print("Q factored =", sp.factor(Q))
# also the exact gap E expression pieces
print("al4 =", sp.factor(al4))
print("ga4 =", sp.factor(ga4))
