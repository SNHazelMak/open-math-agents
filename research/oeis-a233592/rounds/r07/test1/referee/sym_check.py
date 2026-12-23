"""Referee: symbolic checks of the algebraic identities in C2, C4-C8, C10."""
from sympy import symbols, simplify, together

ok = []


def check(name, expr):
    e = simplify(together(expr))
    ok.append((name, e == 0))
    print(name, "OK" if e == 0 else f"FAIL: {e}")


# ---- C6 contact parametrisation: free H, w, mu, g ----
H, w, mu, g = symbols('H w mu g', positive=True)
lam = w - mu
q = (H**2 - w**2)/(mu*lam)
t = q - g
z = g + 1
Q = q + 2
J = (w + g*mu)/H
B = (w + t*lam)/H
D = z - J*B
check("C6 H=B mu+J lam", H - (B*mu + J*lam))
check("C6 D mu=(J^2-1) lam", D*mu - (J**2 - 1)*lam)
check("C6 qD=g^2-(J-B)^2", q*D - (g**2 - (J - B)**2))
check("C6 K_{L-1}=QJB-J^2-B^2=q+tg", Q*J*B - J**2 - B**2 - (q + t*g))
Bm1 = Q*J - B
check("C10 J B_{l-1}", J*Bm1 - (z + (z**2 - J**2)*mu/lam))
K = B*H - w
check("C8 t lam = K", t*lam - K)
B0 = Q*J - B
check("C8 lam(zB0-J)=H(z^2-J^2)", lam*(z*B0 - J) - H*(z**2 - J**2))
cs = D/lam
check("C8 csK", cs*K - ((J**2 - 1)*B**2 + J*D*B - (J**2 - 1 + D)))
check("C8 csw=J^2-1+D", cs*w - (J**2 - 1 + D))
Jf, Bf, Df = symbols('J B D')
zf = Jf*Bf + Df
csKf = (Jf**2 - 1)*Bf**2 + Jf*Df*Bf - (Jf**2 - 1 + Df)
check("C8 elimination", (Jf**2 - 1)*(zf**2 - Jf**2) - Jf**2*csKf - Df*((Jf**2 - 2)*zf + Jf**2 + Df))

E, R = symbols('E R', positive=True)
qE = E + 1/E - 2
SE = E - 1/E
Vn = lambda n: (E**n + E**(1 - n)*R**2)/(R*(E + 1))
muH = (Vn(0) - Vn(1))/qE
check("C6 mu/H", muH - (R - 1/R)/SE)
lamH = Vn(1) - muH
check("C6 lam/H", lamH - (E/R - R/E)/SE)
check("C6 R=(E mu+lam)/H", R - (E*muH + lamH))

qq, tt, dd = symbols('q t d', positive=True)
gg = qq - tt
zz = gg + 1
QQ = qq + 2
VL = {-1: QQ - 1, 0: 1, 1: 1, 2: QQ - 1}
Brow = {n: (gg*VL[n] + tt*VL[n + 1])/qq for n in (-1, 0, 1)}
check("C2 B_e=1", Brow[0] - 1)
check("C2 B_{e-1}=z", Brow[-1] - zz)
check("C2 B_{e+1}=t+1", Brow[1] - (tt + 1))
Arow = {n: Brow[n] + (dd/tt)*(Brow[n + 1] - zz*Brow[n]) for n in (-1, 0)}
check("C5 A_e", Arow[0] - (1 + dd - dd*gg/tt))
check("C5 A_{e-1}", Arow[-1] - (zz - (zz + 1)*dd*gg/tt))
A0 = QQ*Arow[-1] - Arow[0]
hh = tt - dd*zz
check("C5 e=2: A_0=1+hz+hg(g+3)/t", A0 - (1 + hh*zz + hh*gg*(gg + 3)/tt))
check("C2 W_{L-1,0}", QQ*Brow[-1] - Brow[0] - (QQ*zz - 1))

p, m, v, a = symbols('p m v a', positive=True)
l_ = m + 1
U = (p + 1)*l_ - 1
V = v*l_ + m
T = v*U + m*(p + 1)
check("C4 lT=UV+m", l_*T - (U*V + m))
Rr = V/m
z4 = symbols('z', positive=True)
t4 = (2*(U*Rr + 1))/z4 - z4 - 1
g4 = z4 - 1
q4 = t4 + g4
d4 = t4*v*l_/(z4*V)
check("C4 h=t/R", (t4 - d4*z4) - t4/Rr)
check("C4 f=g(z+2)/R", (2*U - (t4/Rr)*z4) - g4*(z4 + 2)/Rr)
check("C4 kp^2l^2 product", (U - g4/Rr)*(U + (z4 + 1)/Rr) - z4**2*q4*(q4 + 4)/(4*Rr**2))
Bv = a*z4/l_
Jv = a*g4/Rr
nv = (a + Jv)/l_
check("C4 pM", a*(U - g4/Rr)/l_ - (a*(p + 1) - nv))
check("C4 vJ=m(B-n)", v*Jv - m*(Bv - nv))

print("ALL OK" if all(x for _, x in ok) else "SOME FAILED")
