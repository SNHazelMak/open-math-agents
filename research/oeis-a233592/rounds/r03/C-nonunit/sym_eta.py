"""Symbolic identity: eta in terms of v0, under condition (i) only."""
import sympy as sp

al, be, ga, de, b, q, P = sp.symbols('al be ga de b q P', positive=True)
eps = sp.symbols('eps')  # ±1

E = al * de + be * ga
theta = 2 * be * de / b
# condition (i): q*theta*(theta+E) = E**2 - P**2
rel = sp.simplify(q * theta * (theta + E) - (E**2 - P**2))
print('rel', rel)
# also det relation will be substituted: al*de - be*ga = eps*P
det = al * de - be * ga - eps * P

alpha = al * b
beta = al * b + be
# v0 = alpha + beta*omega
# N(v0) = alpha**2 + q*alpha*beta - q*beta**2
N0 = sp.simplify(alpha**2 + q * alpha * beta - q * beta**2)
print('N0', N0)

# eta = (E - q*theta)/P + (theta/P)*omega
X = (E - q * theta) / P
Y = theta / P
# (1+w)^2 = (q+1, q+2)
# rhs = eps * (1+w)^2 * eta
# const, coeff:
c1 = (q + 1) * X + q * (q + 2) * Y
c2 = (q + 2) * X + (q**2 + 3 * q + 1) * Y
rhs_c = sp.simplify(eps * c1)
rhs_w = sp.simplify(eps * c2)

# v0/v0' = v0**2 / N0
# v0**2 = (alpha + beta*w)^2 = alpha**2 + 2*alpha*beta*w + beta**2*(q*w + q)
# = alpha**2 + beta**2*q + (2*alpha*beta + beta**2*q)*w
num_c = alpha**2 + q * beta**2
num_w = 2 * alpha * beta + q * beta**2
# v0/v0' has coeffs num/N0
# We want num_c / N0 == rhs_c and num_w / N0 == rhs_w
# i.e. num == rhs * N0, after imposing det and (i).

def reduce(expr):
    expr = sp.together(expr)
    expr = sp.simplify(expr)
    # substitute be*ga = al*de - eps*P
    expr = expr.subs(be * ga, al * de - eps * P)
    expr = sp.expand(expr)
    expr = sp.simplify(expr)
    return expr

diff_c = sp.together(num_c - rhs_c * N0)
diff_w = sp.together(num_w - rhs_w * N0)
print('diff_c', reduce(diff_c))
print('diff_w', reduce(diff_w))

# Use (i) as well: solve for one variable.
# From (i), after clearing b: q*(2*be*de)*(2*be*de + E*b) = b**2 * (E**2 - P**2) wait
# q*theta*(theta+E)=E**2-P**2
# theta=2*be*de/b so q*2*be*de*(2*be*de + E*b) = b**2 (E**2-P**2)
lhs = q * 2 * be * de * (2 * be * de + E * b)
rhs = b**2 * (E**2 - P**2)
print('i-poly', sp.factor(sp.expand(lhs - rhs)))

# Express the difference as a multiple of the (i) polynomial and the det polynomial.
# Work in polynomial ring by clearing denominators already done.
diff_c_p = sp.numer(sp.together(num_c - rhs_c * N0))
diff_w_p = sp.numer(sp.together(num_w - rhs_w * N0))
i_poly = sp.expand(lhs - rhs)
det_poly = sp.expand(al * de - be * ga - eps * P)

# Try to reduce diff modulo i_poly and det_poly using a Groebner-like substitution.
# Substitute ga from det: ga = (al*de - eps*P)/be
ga_sub = (al * de - eps * P) / be
subs = {ga: ga_sub}

def cleared(expr):
    e = sp.expand(expr.subs(subs) * be**4)  # clear be denominators generously
    e = sp.simplify(e)
    return e

dc = cleared(diff_c_p)
dw = cleared(diff_w_p)
ip = sp.expand(i_poly.subs(subs) * be**2)
print('dc', dc)
print('dw', dw)
print('ip', sp.factor(ip))

# Does ip divide dc and dw?
# Use polynomial division in q or b.
R = sp.Poly(sp.expand(dc), b)
I = sp.Poly(sp.factor(ip), b)
print('dc rem', sp.div(sp.expand(dc), sp.factor(ip), domain='QQ(al,be,de,P,eps,q)'))
