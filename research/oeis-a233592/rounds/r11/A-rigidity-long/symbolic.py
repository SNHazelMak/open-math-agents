"""Polynomial/rational identities used in the proof, checked over Q."""

import sympy as sy


count = 0


def eq(lhs, rhs=0):
    global count
    p = sy.cancel(lhs-rhs)
    assert p == 0, sy.factor(p)
    count += 1


X, Y, U, V, e, t, p, q, z, L, H, x = sy.symbols("X Y U V e t p q z L H x")
N = 2*X*Y*e
L0 = N+X*V+Y*U
A, B, C, D = (X*e+U)*t, X*e, (Y*e+V)*t, Y*e
eq(A*D+B*C+2*B*D, e*(L0*t+N))
eq(L0**2-(X*V-Y*U)**2, 4*X*Y*(X*e+U)*(Y*e+V))
eq(N*(L0*t+N)*x-(L0**2-(X*V-Y*U)**2)*t*t,
   2*X*Y*(x*(A*D+B*C+2*B*D)-2*A*C))
eq(sy.Matrix([[t,1],[t,0]]).det(), -t)
r = L-p*q*z
eq(r**2-H**2-q*z*(q-p*r), L**2-H**2-q*z*(L*p+q))
eq(L*r-q*q*z-H**2, L**2-H**2-q*z*(L*p+q))
sig = (Y*U-X*V)/H
Z = L0/H
y = N/(H*t)
eq((Z+sig)*H, 2*Y*(X*e+U))
eq((Z-sig)*H, 2*X*(Y*e+V))
eq((Z+sig+2*y)*H*t, 2*Y*(A+2*B))
eq((Z-sig+2*y)*H*t, 2*X*(C+2*D))
eq(A*(A+2*B)/(C*(C+2*D)),
   (X/Y)**2*(Z+sig)*(Z+sig+2*y)/((Z-sig)*(Z-sig+2*y)))
eq(4*X*Y*U*V, (X*V+Y*U)**2-(X*V-Y*U)**2)

I, J, Ip, Jp, b, s = sy.symbols("I J Ip Jp b s")
U1, V1 = b*(I+J), b*(Ip+Jp)
X1, Y1 = U1+I, V1+Ip
F0 = ((I+J)*Ip+(Ip+Jp)*I)/s
P0 = 2*(I+J)*(Ip+Jp)/s
E = 2*I*Ip/s
eq((X1*V1+Y1*U1)/(b*s), b*P0+F0)
eq(2*X1*Y1/(b*s), b*P0+2*F0+E/b)
eq(2*U1*V1/(b*s), b*P0)
eq(F0**2-P0*E, ((I+J)*Ip-(Ip+Jp)*I)**2/s**2)
eq(2*F0-P0, ((I-J)*(Ip+Jp)+(Ip-Jp)*(I+J))/s)

R, y, g = sy.symbols("R y g")
x0, u0 = t+g, g+1
K, S, T = R+g*y, R+t*(R-y), t*y
pol = R*R-1+x0*y*(R-y)
eq((K+T-R)**2-x0*((K+T)*R-1), -x0*pol)
eq(K*(R-y)+S*y-1, pol)
eq((S-u0*K)*y+K**2-1, pol)
eq((K-S)**2-g*g-x0*(K*S-u0), -(x0+g*t)*pol)
eq((K*S-u0)*y-(K*K-1)*(y-R), K*pol)
eq((K*S-u0)*x0-(K-S)**2+g*g, (x0+g*t)*pol)
eq(K*R-1-y*(K-S), pol)
eq((K-S)*(R-y)-(1-S*R), pol)
eq((R/y-1)*x0+(R/y)**2-1/y**2, pol/y**2)
eq(u0*x0*K-((u0-1/x0)*x0*(K+F0)), K-(u0*x0-1)*F0)

K, S, F, u, W, P = sy.symbols("K S F u W P")
gx = u-1
numx = (K-S)**2-gx**2
xx = numx/(K*S-u)
tt = xx-gx
ee = (K-F)*tt/(u*K-S)
eq(numx.subs(K, u/S)*S**2, (S*S-1)*(S*S-u*u))
eq(xx.subs(S, 1), K+u-2)
eq(xx.subs(S, u), (K+1)/u-2)
eq(ee.subs(S, 1), (K-F)*(K-1)/(u*K-1))
eq(ee.subs(S, u), (K-F)*((K+1)/u-u-1)/(u*(K-1)))
eq((K-F)-u*ee.subs(S, 1), (K-F)*(u-1)/(u*K-1))
tw = (K*K-1)*(1-S*S)/W+K*S-1
eq(tt.subs(u, K*S-W), tw)
eq(u*K-S, K*(u-S*K+W)+S*K*K-W*K-S)
eq(tw-(K/S-1), (S*K*K-W*K-S)*(1-S*S)/(W*S))
eq((K-F)*(K-S)/S-(S*K*K-W*K-S)/S**2,
   ((W-S*(F+S))*K+F*S*S+S)/S**2)
bp = (x+2)*S-K
eq(K*bp-S*S-x-(u-1)*(x-u+1), x*(K*S-u)-numx)
eq((S-bp)**2-gx**2-x*(S*bp-u), numx-x*(K*S-u))
eq((K*K-1)/(u*K-u), (K+1)/u)
eq((u*(x+2)-1)-(u-1)*(x+2), x+1)
eq((u*(x+2)-1)+(x-u+1)*(x+2), x*x+3*x+1)

# Small remainder, including the divisibility reductions.
ym = (K*R-1)/(K-S)
eq(R-ym, (1-S*R)/(K-S))
eq((S-R)*ym/(R-ym), (S-R)*(K*R-1)/(1-S*R))
j, w, f, Bs, c = sy.symbols("j w f Bs c")
kap = b*Bs+f
D = kap*w-b*s*s
Zm = s*s*f*f-(Bs*w-s*s)**2
eq(((K-R)/ym).subs({K:kap/s, R:w/(s*b), S:j/s}),
   (b*kap-w)*(kap-j)/D)
eq(w*(kap-j)-D, b*s*s-j*w)
eq(w*(b*kap-w)-b*D, b*b*s*s-w*w)
eq((b*b*s*s-w*w)*(Bs*w-s*s)**2-w*w*Zm, s*s*D*(D-2*f*w))
em = (S-R)*(K*R-1)/(1-S*R)*(K-F)/(K*K-1)
eq(em.subs({K:kap/s, R:w/(s*b), S:(b*s*s-c)/(s*w), F:f/s}),
   Bs*(s*s*b*b-b*c-w*w)*D/(w*c*(kap*kap-s*s)))
alpha, beta = (F-1)/P, (F+1)/P
eps = (beta*beta-alpha*alpha)/alpha
eq(eps, 4*beta*F/(F**2-1))
eq((s*s*b*b-b*c-w*w).subs({b:-alpha, c:s*s*eps, w:s*beta}), 0)
exc = {K:P*b+F, R:beta/b, S:(b-eps)/beta}
eq(em.subs(exc), ((F-1)*P*b/(F+1)-F-1)/4)
eq(((K-R)/ym).subs(exc).subs(b, (4*e+F+1)*beta/(F-1)),
   2*(F*F+2*F*e+F+2*e+2)*(F*F+4*F*e+F+4*e+2)/((F-1)**2*(F+1)))

# Normalized powers and short words.
Z = sy.Symbol("Z")
for sign in (-1, 1):
    correction = (Z+sign)*(Z+sign+2*y)/((Z-sign)*(Z-sign+2*y))
    eq(correction.subs({Z:x+1,y:1}), ((x+4)/x)**sign)
    eq(correction.subs({Z:x*x+3*x+1,y:x+2}), ((x+2)**2/(x*(x+4)))**sign)


def reg(ds):
    AA, BB, CC, DD = 1, 0, 0, 1
    for z0 in ds:
        AA, BB, CC, DD = (AA+BB)*z0, AA, (CC+DD)*z0, CC
    return AA, BB, CC, DD


def short(ds):
    A0, B0, C0, D0 = reg(ds)
    h0 = sy.prod(ds)
    Xs, Ys = A0+B0, C0+D0
    Ks = (Xs*C0+Ys*A0)/h0
    Ps = 2*Xs*Ys/h0
    AA, BB, CC, DD = reg(ds+[e,e*Ps])
    return Xs, Ys, Ks, Ps, AA*(AA+2*BB)/(CC*(CC+2*DD))


a, l = sy.symbols("a l")
X3, Y3, K3, P3, _ = short([a])
eq(K3, 2*a+1)
eq(P3, 2*(a+1))
X4, Y4, K4, P4, ratio4 = short([a,b])
Vs = (b+1)*e+b
eq(K4, 2*(a+1)*(b+1)-1)
eq(P4, 2*X4*(b+1)/b)
eq(K4+e*P4-1, 2*X4*Vs/b)
eq(ratio4, X4*(X4*Vs+2*b)/(a*a*(b+1)**2*Vs))
eq((X4*(X4*Vs+2*b)).subs(b,-1),1)
X5, Y5, K5, P5, ratio5 = short([a,l,b])
U5, _, V5, _ = reg([a,l,b])
X0 = (a+1)*l+a
eq(K5, 2*X0+1+2*X0*(l+1)*b/l)
eq(K5+1, 2*X5*V5/(a*l*b))
eq(V5,a*(l+1)*b)
eq(P5,K5+2*X0+1+2*(a+1)*l/b)
eq(ratio5, (e*X5+U5)*X5**2/(Y5*(X5*(e*Y5+V5)+a*l*b)))
mat = sy.Matrix([[1,0],[1,1]])
for z0 in (a,l,b):
    mat *= sy.Matrix([[z0,z0],[1,0]])
for i, entry in enumerate([Y5, V5, X5, U5]):
    eq(mat[i],entry)
eq((K5+1).subs({a:1,b:l}), 2*(2*l+1)*(l+2)+2)
print("symbolic identities:", count)
