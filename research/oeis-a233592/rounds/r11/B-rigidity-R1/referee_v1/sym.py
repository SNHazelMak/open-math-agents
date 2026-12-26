"""Referee: symbolic checks of C1 and C2 identities (sympy, exact)."""
from sympy import symbols, expand, simplify, factor, Rational

# ---- C1 ----
As, Bs, Cs, Ds, s, t, Q = symbols('As Bs Cs Ds s t Q', positive=True)
A, B, C, D = As*s+Bs, As*s, Cs*s+Ds, Cs*s
E, G, H = A*D+B*C, 2*B*D, 2*A*C
Es, Hs = As*Ds+Bs*Cs, 2*As*Cs
assert expand(E-(Hs*s**2+Es*s)) == 0 and expand(G-Hs*s**2) == 0
assert expand((A*D-B*C)-s*(Bs*Cs-As*Ds)) == 0
assert expand(E**2-(A*D-B*C)**2-H*G) == 0
X, y, b, p, L = symbols('X y b p L')
# trace eq Q(Et+G)=Ht^2 <=> X^2-1=Qy(X+y), with E=dX, G=d t y, H=(E^2-d^2)/G
d = symbols('d', positive=True)
lhs = Q*(d*X*t+d*t*y)*(d*t*y) - (d**2*X**2-d**2)*t**2
assert expand(lhs - d**2*t**2*(Q*y*(X+y)-(X**2-1))) == 0
# with y=b/p, L=pX: L^2 = p^2+Qb(L+b)
expr = (p*X)**2 - p**2 - Q*b*(p*X+b)
assert expand(expr - p**2*((X**2-1) - Q*(b/p)*(X+b/p))) == 0
# R = L - Qb : R^2-p^2 = Qb(b-R) given L^2 = p^2+Qb(L+b)
Lsym = symbols('Lsym')
R = Lsym-Q*b
rel = Lsym**2 - p**2 - Q*b*(Lsym+b)
assert expand((R**2-p**2-Q*b*(b-R)) - rel) == 0
assert expand((Lsym+b)*R - (p**2+b*Lsym) - rel) == 0  # (L+b)R = p^2+bL mod rel
print('C1 identities OK')

# ---- C2 ----
J, D_, c, l, u, w, s_, r, k0, eps = symbols('J D c l u w s r k0 eps')
# parametrisation: D=c l, J^2-1=c u, s w = u+l, B=J+s r, H=J w+r u, z=J B+D,
# t l = s(BH-w), x=(Q+2)J-B, Q+2=t+z+1
subsD = {}
Bv = J+s_*r
Hv = J*w+r*u
zv = J*Bv+D_
tv = s_*(Bv*Hv-w)/l
xv = (tv+zv+1)*J-Bv
# use s=(u+l)/w, c u = J^2-1, D = c l : choose free (J,c,l,w,r) with u=(J^2-1)/c
uv = (J**2-1)/c
Dv = c*l
sv = (uv+l)/w
sub = {u: uv, D_: Dv, s_: sv}
e1 = (s_*Hv - (Bv*u+J*l)).subs(sub)
assert simplify(e1) == 0
e2 = (l*xv - (zv*s_*Hv - J*u)).subs(sub)
assert simplify(e2) == 0
# (2.3): with k0 H = J u + eps l and h = J - r k0: h(J^2-1) = c J w k0 - eps D
# solve k0 eq for eps: eps = (k0 H - J u)/l
epsv = (k0*Hv - J*u)/l
h = J - r*k0
e3 = (h*(J**2-1) - (c*J*w*k0 - epsv*D_)).subs(sub)
assert simplify(e3) == 0
print('C2 identities (2.2),(2.3) OK')

# (2.5)-related: P=m/2, v=m+1=H gives (x+1)/H = H^2+3H+1
m = symbols('m')
P = m/2; v = m+1
U = (P+1)*(m+1)-1; V = v*(m+1)+m
x = 1+2*U*V/m
assert simplify((x+1)/v - (v**2+3*v+1)) == 0
# x - A0 and A0+1
A0 = 2*U+1
mm, PP, vv = symbols('mm PP vv')
U2 = (PP+1)*(mm+1)-1; V2 = vv*(mm+1)+mm
assert expand(mm*((1+2*U2*V2/mm)-(2*U2+1)) - 2*U2*vv*(mm+1)) == 0
assert expand(2*U2+2 - 2*(PP+1)*(mm+1)) == 0
print('C2 (2.5) and x-A0 identities OK')
