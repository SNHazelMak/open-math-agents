"""Exact polynomial certificate that (i) implies v0/v0' = eps*(1+w)^2*eta.
All arithmetic is in ZZ[al,be,ga,de,b,q,P,eps] after clearing denominators.
"""
import sympy as sp

al, be, ga, de, b, q, P, eps = sp.symbols('al be ga de b q P eps')
E = al*de + be*ga
# theta = 2*be*de/b, clear b throughout
# (i) cleared: q*(2*be*de)*(2*be*de + E*b) - b**2*(E**2 - P**2) = 0
i_poly = sp.expand(q*(2*be*de)*(2*be*de + E*b) - b**2*(E**2 - P**2))
det_poly = sp.expand(al*de - be*ga - eps*P)

# v0 = (al*b) + (al*b+be)*w
# N0 * b = b*(al*b)**2 - q*be*(al*b+be)*b   so N0 = al**2*b**2 - q*be*(al*b+be)
# We compare b*P*N0_cleared * rhs against b*P * v0^2, with theta substituted.
# Target: v0^2 = N0 * eps * (1+w)^2 * eta
# eta = ((E - q*theta)/P, theta/P)
# (1+w)^2 * eta const = ((q+1)*E + q*theta)/P
# (1+w)^2 * eta coeff = ((q+2)*E + theta)/P
# Multiply target by P*b to clear theta=2*be*de/b and the P:
# P*b * v0^2 = N0 * eps * (P*b*(1+w)^2*eta)
# P*b*(1+w)^2*eta const = b*((q+1)*E) + q*(2*be*de) = b*(q+1)*E + 2*q*be*de
# P*b*(1+w)^2*eta coeff = b*(q+2)*E + 2*be*de

N0 = al**2*b**2 - q*be*(al*b + be)
alpha = al*b
beta = al*b + be
# v0^2 const, coeff
v2c = alpha**2 + q*beta**2
v2w = 2*alpha*beta + q*beta**2
rhs_c = eps * (b*(q+1)*E + 2*q*be*de)   # this is eps * P*b * const, times? 
# We want P * v2 = N0 * eps * (P*b*(1+w)^2*eta) / b
# i.e. P*b*v2 = N0 * eps * (b*((q+1)E)+2*q*be*de, ...)
lhs_c = sp.expand(P*b*v2c)
rhs_c_full = sp.expand(N0 * eps * (b*(q+1)*E + 2*q*be*de))
lhs_w = sp.expand(P*b*v2w)
rhs_w_full = sp.expand(N0 * eps * (b*(q+2)*E + 2*be*de))
dc = sp.expand(lhs_c - rhs_c_full)
dw = sp.expand(lhs_w - rhs_w_full)

# Reduce modulo det: substitute ga from det? Better: show dc and dw are in the ideal (i_poly, det_poly, eps**2-1).
R = sp.ring([al, be, ga, de, b, q, P, eps], sp.QQ, order=sp.grlex)[0]
# Use sympy reduce
gens = [i_poly, det_poly, eps**2 - 1]
G = sp.groebner(gens, al, be, ga, de, b, q, P, eps, order='lex')
print('groebner size', len(G))
rc = sp.reduced(dc, G, al, be, ga, de, b, q, P, eps)[1]
rw = sp.reduced(dw, G, al, be, ga, de, b, q, P, eps)[1]
print('remainder const', rc)
print('remainder coeff', rw)
