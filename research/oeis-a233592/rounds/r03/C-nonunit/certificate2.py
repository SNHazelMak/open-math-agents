"""Hand-checkable certificate: after det elimination, (i) divides the identity defect."""
import sympy as sp

al, be, de, b, q, P = sp.symbols('al be de b q P', positive=True)
eps = sp.symbols('eps')
ga = (al*de - eps*P)/be
E = sp.together(al*de + be*ga)
N0 = al**2*b**2 - q*be*(al*b + be)
alpha = al*b
beta = al*b + be
v2c = alpha**2 + q*beta**2
v2w = 2*alpha*beta + q*beta**2
# cleared target P*b*v2 - N0*eps*(cleared (1+w)^2 eta)
dc = sp.expand(sp.together(P*b*v2c - N0*eps*(b*(q+1)*E + 2*q*be*de)) * be)
dw = sp.expand(sp.together(P*b*v2w - N0*eps*(b*(q+2)*E + 2*(q+1)*be*de)) * be)
# (i) cleared, with ga substituted, times be to clear
i_poly = sp.expand(sp.together(
    q*(2*be*de)*(2*be*de + E*b) - b**2*(E**2 - P**2)
) * be**2)
i_poly = sp.expand(i_poly.subs(eps**2, 1))
dc = sp.expand(dc.subs(eps**2, 1))
dw = sp.expand(dw.subs(eps**2, 1))
i2 = sp.expand(-2*P*al*b**2*eps + P*b*be*eps*q + 2*al**2*b**2*de - 2*al*b*be*de*q - 2*be**2*de*q)
nf = sp.expand(-2*P*al*b**2 + P*b*be*q + 2*al**2*b**2*de*eps - 2*al*b*be*de*eps*q - 2*be**2*de*eps*q)
print('nf - eps*i2', sp.expand(nf - eps*i2))
# dc should be -be*(al*b*(q+1)+be*q)*nf * (power of be already included)
print('dc expanded degree check')
print('dc == -be*(al*b*(q+1)+be*q)*nf ?', sp.expand(dc + be*(al*b*(q+1)+be*q)*nf) == 0)
qw, rw = sp.div(dw, nf, domain='QQ[al,be,de,b,q,P,eps]')
print('dw/nf quotient', sp.factor(qw), 'rem', rw)
den = 2*N0
num = P*b*eps*(2*al*b - be*q)
for name, poly in (('dc', dc), ('dw', dw)):
    deg = sp.degree(sp.Poly(poly, de).degree(), de) if False else sp.degree(poly, de)
    expr = sp.together(poly.subs(de, num/den))
    expr = sp.simplify(expr.subs(eps**2, 1))
    print(name, 'deg', deg, 'together', expr)
