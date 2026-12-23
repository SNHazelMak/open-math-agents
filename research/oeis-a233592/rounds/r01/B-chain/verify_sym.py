# Symbolic verification of the B-chain identities (sympy).
import sympy as sp
al,be,ga,de,b,q,u1,u2 = sp.symbols('al be ga de b q u1 u2')
T = lambda u: (al*u+be)/(ga*u+de)
E = al*de+be*ga; K = ga*b+2*de; Lam = al*b+2*be
# (1) trace condition with u1+u2=b, u1*u2=-b^2/q
num = sp.together(T(u1)+T(u2)).as_numer_denom()[0]
num = sp.expand(num)
# num = 2 al ga u1 u2 + E (u1+u2) + 2 be de  (check)
assert sp.expand(num - (2*al*ga*u1*u2 + E*(u1+u2) + 2*be*de)) == 0
# (2) K*Lam identity
assert sp.expand(K*Lam - (al*ga*b**2 + 2*(E*b+2*be*de))) == 0
# (3) z1^2 = -T(u1)T(u2) = al*Lam/(ga*K) when q(Eb+2 be de)=2 al ga b^2
qq = 2*al*ga*b**2/(E*b+2*be*de)
P = -(al**2*(-b**2/qq) + al*be*b + be**2)/(ga**2*(-b**2/qq) + ga*de*b + de**2)
assert sp.simplify(P - al*Lam/(ga*K)) == 0
# (4) k/a^2 = al^2 b^2 (q+4)/(q K^2) under (i)
assert sp.simplify(al*Lam/(ga*K) - al**2*b**2*(qq+4)/(qq*K**2)) == 0
# (5) L=4 matrices
s,m,n = sp.symbols('s m n', positive=True)
J = sp.Matrix([[1,1],[1,0]]); M = lambda x: sp.Matrix([[x,x],[1,0]])
T4 = J*M(s)*M(m)*M(n)
A,B,C,D = [sp.expand(x) for x in T4]
A1 = s*m+m+s; B1 = n*m+n+m
assert sp.expand(A-(n*A1+m*(s+1)))==0 and sp.expand(B-n*A1)==0
assert sp.expand(C-s*B1)==0 and sp.expand(D-s*n*(m+1))==0
assert sp.expand(A*D-B*C - s*m*n)==0
bd = 2*B*D/(s*m*n)
Kd = C*bd+2*D; Ld = A*bd+2*B
rho = sp.simplify(A*Ld/(C*Kd))
assert sp.simplify(rho - A1*(A1*B1+2*m)/(s**2*(m+1)**2*B1)) == 0
qd = sp.simplify(2*A*C*bd**2/((A*D+B*C)*bd+2*B*D))
assert sp.simplify(qd - 2*A1*B1/m) == 0 and sp.simplify(bd - 2*n*(m+1)*A1/m) == 0
# residue mod (m+1): substitute m = -1
assert sp.expand((A1*(A1*B1+2*m)).subs(m,-1)) == 1
print('all identities verified')
