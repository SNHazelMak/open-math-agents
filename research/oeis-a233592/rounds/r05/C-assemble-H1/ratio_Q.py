import sympy as sp

b1, b2, b3 = sp.symbols("b1 b2 b3", positive=True)
p = b1 * b2 * b3
Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
al4 = sp.expand(p + Nu)
ga4 = sp.expand(b1 * (b2 * b3 + b2 + b3))
Q = sp.factor(sp.expand(al4 * (al4**2 - ga4**2) - 2 * p * ga4))
ratio = sp.simplify(2 * al4**3 / Q)
print(ratio)
# compare 2*al4**3 - b1*Q
diff = sp.factor(sp.expand(b1 * Q - 2 * al4**3))
print("b1*Q - 2*al4**3 =", diff)
