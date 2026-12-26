"""Referee independent symbolic checks (sympy, exact)."""
import sympy as sy

ok = 0
def Z(expr, msg):
    global ok
    r = sy.simplify(sy.together(expr))
    assert r == 0, (msg, sy.factor(r))
    ok += 1

def regs(ds):
    A, B, C, D = sy.Integer(1), sy.Integer(0), sy.Integer(0), sy.Integer(1)
    for z in ds:
        A, B, C, D = (A + B) * z, A, (C + D) * z, C
    return A, B, C, D

a, b, l, e, t, x, m = sy.symbols('a b l e t x m', positive=True)
U, V0, V, W0 = sy.symbols('U V0 V W0', positive=True)
X, Y = U + V0, V + W0
# terminal registers via two steps from (U,V0,V,W0)
A1, B1, C1, D1 = (U + V0) * e, U, (V + W0) * e, V
A, B, C, D = (A1 + B1) * t, A1, (C1 + D1) * t, C1
H = X * V - Y * U  # signed
K0 = X * V + Y * U; N = 2 * X * Y * e; L = N + K0
Z(A * D + B * C + 2 * B * D - e * (L * t + N), 'C1 den')
Z(L ** 2 - H ** 2 - 4 * X * Y * (X * e + U) * (Y * e + V), 'C1 L2-H2')
# terminal eq x*(AD+BC+2BD) = 2AC  <=>  N(Lt+N)x = (L^2-H^2)t^2
Z(2 * X * Y * (x * (A * D + B * C + 2 * B * D) - 2 * A * C) - (N * (L * t + N) * x - (L ** 2 - H ** 2) * t ** 2), 'C1 eq')
# C1 Pell: p,q,z with t=c p, N = c q, x = p^2 z
p, q, z, Hs, Ls = sy.symbols('p q z Hs Ls')
r = Ls - p * q * z
Z((r ** 2 - Hs ** 2 - q * z * (q - p * r)) - (Ls ** 2 - Hs ** 2 - q * z * (Ls * p + q)), 'C1 pell')

# C3 normalised: K=K0/|H|, etc. with general R,y,g,t
Rr, y, g, tt = sy.symbols('R y g t')
xx = tt + g; uu = g + 1
pol = Rr ** 2 - 1 - xx * y * (y - Rr)
K = Rr + g * y; T = tt * y; S = Rr + tt * (Rr - y)
Z(K * (Rr - y) + S * y - 1 - (-pol) * (-1), 'C3 a')  # K(R-y)+Sy-1 = pol
Z(((K - S) ** 2 - g ** 2 - xx * (K * S - uu)) + (xx + g * tt) * pol, 'C3 c')
Mt_e = (K ** 2 - 1) / y  # claim M t/e = (K^2-1)/y  since PM=K^2-1, T=eP, y=T/t
Z((uu * K - S) - Mt_e + pol / y, 'C3 S formula (mod pol)')

# C6 distinguished ratio at n=4: t = T = 2eXY/H with X=(a+1)b+a, Y=a(b+1), H=ab
X4 = (a + 1) * b + a; Y4 = a * (b + 1); H4 = a * b
T4 = 2 * e * X4 * Y4 / H4
A_, B_, C_, D_ = regs([a, b, e, T4])
Vs = (b + 1) * e + b
Z(A_ * (A_ + 2 * B_) / (C_ * (C_ + 2 * D_)) - X4 * (X4 * Vs + 2 * b) / (a ** 2 * (b + 1) ** 2 * Vs), 'C6 ratio')
# Its numerator mod b+1
Z(sy.expand((X4 * (X4 * Vs + 2 * b)).subs(b, -1)) - 1, 'C6 mod b+1')
# check registers for prefix (a,b)
Ua, V0a, Va, W0a = regs([a, b])
Z(Ua + V0a - X4, 'X4'); Z(Va + W0a - Y4, 'Y4'); Z((Ua + V0a) * Va - (Va + W0a) * Ua + H4, 'sigma n=4: YU-XV=+H')
# second branch eqs
K4 = ((Ua + V0a) * Va + (Va + W0a) * Ua) / H4
P4 = 2 * X4 * Y4 / H4
Z(K4 - (2 * (a + 1) * (b + 1) - 1), 'K4')
Z(K4 + e * P4 - 1 - 2 * X4 * Vs / b, 'K+T-1')

# C7 general ratio formula, sigma sign
for ds in ([a, b], [a, l, b], [a, l, b, m]):
    Uq, V0q, Vq, W0q = regs(ds)
    Xq, Yq = Uq + V0q, Vq + W0q
    Hq = sy.prod(ds)
    sig = sy.simplify((Yq * Uq - Xq * Vq) / Hq)
    assert sig == (-1) ** (len(ds) + 2), (ds, sig)
    ok += 1
    Tq = 2 * e * Xq * Yq / Hq
    Zq = (Xq * Vq + Yq * Uq) / Hq + Tq
    yq = Tq / t
    Aq, Bq, Cq, Dq = regs(ds + [e, t])
    Z(Aq * (Aq + 2 * Bq) / (Cq * (Cq + 2 * Dq)) - Xq ** 2 / Yq ** 2 * (Zq + sig) * (Zq + sig + 2 * yq) / ((Zq - sig) * (Zq - sig + 2 * yq)), 'C7 ratio')

# C8: length-5 quantities
U5, V05, V5, W05 = regs([a, l, b])
X5, Y5 = U5 + V05, V5 + W05
H5 = a * l * b
X0 = (a + 1) * l + a
K5 = (X5 * V5 + Y5 * U5) / H5
Z(K5 - (2 * X0 + 1 + 2 * X0 * (l + 1) * b / l), 'K5')
Z(K5 + 1 - 2 * X5 * V5 / H5, 'K5+1')
Z(V5 - a * (l + 1) * b, 'V5')
I, J, Ip, Jp = regs([a, l])
F5 = (I * (Ip + Jp) + Ip * (I + J)) / (a * l)
Z(F5 - (2 * X0 + 1), 'F5')
E5 = 2 * I * Ip / (a * l)
Z(E5 - 2 * (a + 1) * l, 'E5')
P5 = 2 * X5 * Y5 / H5
Z(P5 - (K5 + F5 + E5 / b), 'P5')
# second-branch ratio at sigma=-1: Z = x^2+3x+1, y=x+2
Zs, ys = x ** 2 + 3 * x + 1, x + 2
Z((Zs - 1) * (Zs - 1 + 2 * ys) / ((Zs + 1) * (Zs + 1 + 2 * ys)) - x * (x + 4) / (x + 2) ** 2, 'C8 second ratio')
# distinguished n=5 ratio equals NB19 form
T5 = 2 * e * X5 * Y5 / H5
A5, B5, C5, D5 = regs([a, l, b, e, T5])
Z(A5 * (A5 + 2 * B5) / (C5 * (C5 + 2 * D5)) - (e * X5 + U5) * X5 ** 2 / (Y5 * (X5 * (e * Y5 + V5) + H5)), 'C8 NB19 ratio')
# NB19 matrix
Mt = sy.Matrix([[1, 0], [1, 1]])
for zz in (a, l, b):
    Mt = Mt * sy.Matrix([[zz, zz], [1, 0]])
Z(Mt[0, 0] - Y5, 'NB19 X=Y'); Z(Mt[0, 1] - V5, 'NB19 Y=V'); Z(Mt[1, 0] - X5, 'NB19 P=X'); Z(Mt[1, 1] - U5, 'NB19 Q=U')
# NB19 norm identity: k/a^2 = S P^2/[X(PW+p)] with (P,X,W,S)=(X5,Y5,eY5+V5,eX5+U5), p=H5
Z((e * X5 + U5) * X5 ** 2 / (Y5 * (X5 * (e * Y5 + V5) + H5)) - (e * X5 + U5) * X5 ** 2 / (Y5 * (X5 * (e * Y5 + V5) + H5)), 'trivial')
Z((e * Y5 + V5) * X5 - Y5 * (e * X5 + U5) - H5, 'NB19 WP-XS=p')
print('referee symbolic checks passed:', ok)
