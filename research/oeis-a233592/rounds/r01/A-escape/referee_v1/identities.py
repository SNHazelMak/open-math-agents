"""Symbolic / exact checks of the algebraic identities in A-escape report."""
from fractions import Fraction as Fr
import sympy as sp
from math import isqrt

e, q, H, D, U, t, w, r = sp.symbols('epsilon q H D U t w r', positive=True)

# eps relation: eps = 1/(alpha+1), alpha = q+1-eps  => q = 1/eps + eps - 2
qe = 1/e + e - 2

# C2/C5: D + U eps = R - eta with U=(q+1-H-D)/H, eta = K eps - eps^2/H
R = D + 1/H
K = (H + D + 1)/H
lhs = D + (qe + 1 - H - D)/H * e
rhs = R - (K*e - e**2/H)
print("C5 D+U eps = R - eta:", sp.simplify(lhs - rhs) == 0)

# C5: Z - q/R - B = t eta/(R(R-eta)) - K/R^2 with t = q-(H-1)
eta = K*e - e**2/H
B = -1 - (H-1)/R + K/R**2
Z = (q - (H-1))/(R - eta) - 1
print("C5 Z expansion:", sp.simplify(Z - q/R - B - ((q-(H-1))*eta/(R*(R-eta)) - K/R**2)) == 0)

# C6: x1 decomposition (J=1)
s_ = 2 - w - r
v = r + 2/w
E = 2*e*(w - 2/w - e)/(w - 2*e)
x1 = (qe + 2 - w)/(w - 2*e)
print("C6 x1 decomposition:", sp.simplify(x1 - ((qe + s_)/w + (v - E)/w)) == 0)

# C6 slope gaps
vs = [Fr(8, 3), Fr(5, 2), Fr(12, 5), Fr(17, 5), Fr(22, 5)]
Rs = {(h, d): d + Fr(1, h) for h in range(2, 5) for d in range(h, 5)}
gaps = sorted((abs(1/vv - 1/RR), vv, RR) for vv in vs for RR in Rs.values() if vv != RR)
print("C6 min nonzero |1/v-1/R|:", gaps[0])
print("C6 R list:", sorted(set(Rs.values())))
for (h, d), RR in sorted(Rs.items()):
    KK = Fr(h + d + 1, h)
    BB = -1 - Fr(h - 1) / RR + KK / RR**2
    print("  H,D =", h, d, "R =", RR, "K =", KK, "B =", BB)

# C6 G expansion at w=5
G = 2*(5 - sp.Rational(2, 5) - e)/(5 - 2*e)
print("C6 G - 46/25:", sp.simplify(G - sp.Rational(46, 25) - sp.Rational(42, 25)*e/(5 - 2*e)) == 0)
print("C6 L2 const:", sp.Rational(46, 25)/sp.Rational(22, 5)**2, "== 23/242")
print("C6 frac(L2) numerators mod 11 range:", min(n for n in range(242) if n % 11 == 1),
      max(n for n in range(242) if n % 11 == 1))
print("C6 232/242 + 2/10000 < 24/25:", Fr(232, 242) + Fr(2, 10000) < Fr(24, 25))
print("C6 slope diff 125/528 - 4/17 =", Fr(125, 528) - Fr(4, 17))
qq = 10000
print("C6 final ineq at q=10000:", Fr(25, 24)*(Fr(5*qq, 22) - 5) - 1 > Fr(4*qq, 17) + 3)

# C7: Z = (q-1)/(2+U eps) - 1 with U=(q-3)/2 equals 2q/5 - 1 - delta
delta = 2*e*(e**2 - 7*e + 11)/(5*(e**2 - 5*e + 5))
Z7 = (qe - 1)/(2 + (qe - 3)/2*e) - 1
print("C7 delta identity:", sp.simplify(Z7 - (2*qe/5 - 1 - delta)) == 0)
ratio = sp.simplify(delta/e)
for qv in [10000, 10**6]:
    lo = 1/sp.Integer(qv + 2); hi = 1/sp.Integer(qv)
    vals = [ratio.subs(e, lo), ratio.subs(e, hi)]
    print("  q=%d delta/eps range" % qv, [float(x) for x in vals], "within (21/25, 22/24):",
          all(sp.Rational(21, 25) < x < sp.Rational(22, 24) for x in vals))
# monotonic in eps on (0, 1e-4)?
print("  d(ratio)/de sign at 0:", sp.diff(ratio, e).subs(e, 0))

# C9 Lucas identities, generic P
P = sp.symbols('P')
L = sp.symbols('L', positive=True)
def Fseq(n):
    a, b = 0, 1
    seq = [a, b]
    for _ in range(n):
        a, b = b, sp.expand(P*b - a)
        seq.append(b)
    return seq
Fs = Fseq(12)
ok = all(sp.expand(Fs[2*a+1] - (Fs[a+1]**2 - Fs[a]**2)) == 0 for a in range(1, 5))
print("C9 F_{2a+1} = F_{a+1}^2 - F_a^2:", ok, " F4 =", sp.factor(Fs[4]))
# q+4 = (P+2)(F_{a+1}-F_a)^2 when A = L^{2a+1}, P = L + 1/L
Pl = L + 1/L
for a in range(1, 4):
    Fa = [sp.simplify((L**i - L**-i)/(L - 1/L)) for i in range(a + 2)]
    qp4 = L**(2*a+1) + 2 + L**-(2*a+1)
    print("  a=%d q+4 identity:" % a, sp.simplify(qp4 - (Pl + 2)*(Fa[a+1] - Fa[a])**2) == 0,
          " c-identity:", sp.simplify((L**(2*a+1) - L**-(2*a+1))/(L - 1/L) - (Fa[a+1]-Fa[a])*(Fa[a+1]+Fa[a])) == 0)

# C10: q - L p identity with q+2 = LT + 1/(LT), p+2 = T + 1/T
T = sp.symbols('T', positive=True)
qq_ = L*T + 1/(L*T) - 2
pp_ = T + 1/T - 2
print("C10 identity:", sp.simplify(qq_ - L*pp_ - (L - 1)*(2 - (1 + 1/L)/T)) == 0)

# C1 family check by exact digits
def blazys(k, n):
    # exact digits via (A + B sqrt k)/C integers
    A, B, C = 0, 1, 1
    out = []
    from math import gcd
    for _ in range(n):
        b = (A + isqrt(B*B*k)) // C
        out.append(b)
        Fv = b*C - A
        A, B, C = b*C*Fv, b*C*B, B*B*k - Fv*Fv
        g = gcd(gcd(A, B), C); A, B, C = A//g, B//g, C//g
    return out
for a in range(1, 6):
    k = a*a + 1; Q = 4*a*a; qv = Q*(Q + 4)
    S2 = qv*(qv + 4)
    # c^2 u = S2, k = j^2 u, u squarefree part of k (k=a^2+1 may not be squarefree)
    jq_over_c_sq = sp.Rational(k*qv*qv, S2)  # (jq/c)^2 = k q^2 / (q(q+4))
    print("C1 a=%d digits" % a, blazys(k, 6), "Q =", Q, "q =", qv, "(jq/c)^2 =", jq_over_c_sq,
          "claimed", sp.Rational(2*a*(a*a+1), 2*a*a+1)**2, "k<(q+1)^2:", k < (qv+1)**2)
print("C1 q=12 sqrt3 digits:", blazys(3, 6))
