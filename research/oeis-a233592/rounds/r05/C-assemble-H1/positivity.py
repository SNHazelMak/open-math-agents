# For f=1, s=j-1, p=s*Nu, al4=j*Nu.
# Lower bound E >= u*j**2*(al4**2-ga4**2) - 2*(b1-1)*al4**2 - 2*u*j*s*ga4
# Use b1-1 <= 3*s-1 (since b1 <= 3*s) to get a weaker (smaller) lower bound.
# Show that weaker bound is still positive on the fraction-equation locus, for every u>=2.
import sympy as sp

b1, b2, b3, s, u = sp.symbols("b1 b2 b3 s u", positive=True)
Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
ga4 = b1 * (b2 * b3 + b2 + b3)
j = s + 1
p = s * Nu
al4 = j * Nu
# weakened lower bound, multiplied by a positive clearing factor if needed
# E_weak = u*j**2*(al4**2 - ga4**2) - 2*(3*s - 1)*al4**2 - 2*u*j*s*ga4
E_weak = sp.expand(u * j**2 * (al4**2 - ga4**2) - 2 * (3 * s - 1) * al4**2 - 2 * u * j * s * ga4)
print("E_weak factored:")
print(sp.factor(E_weak))
# Also the sharp version with (b1-1) not replaced, for inspection
E_sharp = sp.factor(sp.expand(u * j**2 * (al4**2 - ga4**2) - 2 * (b1 - 1) * al4**2 - 2 * u * j * s * ga4))
print("E_sharp factored:")
print(E_sharp)
