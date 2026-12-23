"""Referee: independent symbolic checks of C1, C2, C3 (K formula), C4, C5.
Arithmetic in Q(w), w^2 = q w + q, elements as pairs (x, y) = x + y w."""
import sympy as sp

al, be, de, b, P = sp.symbols('al be de b P', positive=True)

def mul(u, v, q):
    a1, b1 = u; a2, b2 = v
    return (a1*a2 + q*b1*b2, a1*b2 + a2*b1 + q*b1*b2)

def norm(u, q):
    x, y = u
    return x*x + q*x*y - q*y*y

for eps in (1, -1):
    ga = (al*de - eps*P)/be
    E = al*de + be*ga
    # (i): q (E b + 2 be de) = 2 al ga b^2  -> solve for q
    q = sp.together(2*al*ga*b**2/(E*b + 2*be*de))
    th = 2*be*de/b
    eta = ((E - q*th)/P, th/P)
    assert sp.simplify(norm(eta, q) - 1) == 0, 'norm eta'
    v0 = (al*b, al*b + be)
    v1 = (ga*b, ga*b + de)
    lhs = mul(v0, v0, q)
    one_w = (1, 1)
    rhs = mul(mul(one_w, one_w, q), eta, q)
    Nv0 = norm(v0, q)
    rhs = (eps*Nv0*rhs[0], eps*Nv0*rhs[1])
    print('eps', eps, 'C1 identity:', sp.simplify(lhs[0]-rhs[0]) == 0, sp.simplify(lhs[1]-rhs[1]) == 0)
    Lam = al*b + 2*be
    K = ga*b + 2*de
    print('  C2 N(v0):', sp.simplify(Nv0 - eps*P*q*Lam/(2*ga)) == 0,
          ' N(v1):', sp.simplify(norm(v1, q) + eps*P*q*K/(2*al)) == 0)
    rho = al*Lam/(ga*K)
    print('  rho = -N(v0)/N(v1):', sp.simplify(rho + Nv0/norm(v1, q)) == 0)

# C3 K-formula on general branch: given E = P M, theta = P B, det = eps P
A, B, qq = sp.symbols('A B q', positive=True)
for eps in (1, -1):
    M = A + qq*B
    # al de + be ga = P M, al de - be ga = eps P
    alde = P*(M + eps)/2
    bega = P*(M - eps)/2
    bb = 2*be*de/(P*B)
    ga = bega/be
    al_ = alde/de
    K = ga*bb + 2*de
    Phim = A + (qq+2)*B - eps
    print('C3 eps', eps, 'K=de*Phi-/B:', sp.simplify(K - de*Phim/B) == 0,
          ' al*b=be(M+eps)/B:', sp.simplify(al_*bb - be*(M+eps)/B) == 0)

# C5 family, symbolic
m = sp.symbols('m', positive=True, integer=True)
pref = [1, m, m, 2*m+3, 2*m+3]
a_, b_, c_, d_ = 1, 1, 1, 0
for x in pref:
    a_, b_, c_, d_ = a_*x + b_, a_*x, c_*x + d_, c_*x
PP = sp.prod(pref)
EE = sp.expand(a_*d_ + b_*c_)
qf = 4*(m+1)*(m+3)
t = 2*(m+1)*(2*m+5)
print('C5 det = +P:', sp.expand(a_*d_ - b_*c_ - PP) == 0)
print('C5 E/P = q^2+3q+1:', sp.simplify(EE/PP - (qf**2 + 3*qf + 1)) == 0)
print('C5 t = 2 be de/(P(q+2)):', sp.simplify(2*b_*d_/(PP*(qf+2)) - t) == 0)
print('C5 (i) direct:', sp.simplify(qf*(EE*t + 2*b_*d_) - 2*a_*c_*t**2) == 0)
Lam = a_*t + 2*b_; K = c_*t + 2*d_
rho = sp.factor(sp.simplify(a_*Lam/(c_*K)))
print('C5 rho:', rho, sp.simplify(rho - (m+1)*(2*m+5)**2/((m+2)**2*(m+3))) == 0)
print('C5 t-(2m+3):', sp.expand(t-(2*m+3)), ' q-t:', sp.factor(sp.expand(qf - t)))
