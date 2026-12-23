"""Resultant of num(X) and den(X) w.r.t. the last inner digit, L=5.
If gcd of specializations divides the resultant, den(rho) >= |num X| / |resultant|.
"""
import sympy as sp

b1, b2, b3, b4 = sp.symbols("b1 b2 b3 b4", integer=True, positive=True)
al3 = (b1 + 1) * (b2 + 1) - 1
F2 = (b2 + 1) * (b3 + 1) - 1
ap = b3 * al3 + b2 * (b1 + 1)  # al'
gm = b1 * F2
A = b4 * ap + b3 * al3
p = b1 * b2 * b3
Phi = sp.expand(A * gm + 2 * p)
numX = sp.expand(gm * Phi)  # polynomial numerator of X = den of rho before integer gcd with denX
# denX from earlier symbolic run is b2 * (a polynomial). Rebuild as al'*Psi - g*gam^2? 
# X = gam*Phi / (A*al'^2 - gam*Phi), so denX_unreduced = A*al'^2 - gam*Phi
g = b4 * gm + b3 * b1 * (b2 + 1)
# For odd L, N = A*al'^2 - gam*Phi
denX = sp.expand(A * ap * ap - gm * Phi)
print("numX degree", sp.degree(numX, b4), "denX degree", sp.degree(denX, b4))
# Make them primitive polynomials in b4
numP = sp.Poly(sp.factor(numX), b4)
denP = sp.Poly(sp.factor(denX), b4)
# content
print("num content", sp.factor(sp.content(numX, b4)))
print("den content", sp.factor(sp.content(denX, b4)))
R = sp.resultant(sp.Poly(numX, b4), sp.Poly(denX, b4), b4)
print("resultant", sp.factor(R))
