# Referee independent checks for C-assemble-H1 (round 5).
# Run from this folder: py -X utf8 -B indep.py
from fractions import Fraction as F
from math import isqrt, gcd
import itertools, random
import sympy as sp

def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for w in word:
        A, B, C, D = A*w + B, A*w, C*w + D, C*w
    return A, B, C, D

def aux(b1, b2, b3, b4):
    al = [1, 1]; ga = [0, 1]; dg = [1, b1, b2, b3, b4]
    for i in range(1, 5):
        al.append(dg[i]*al[i] + dg[i-1]*al[i-1]); ga.append(dg[i]*ga[i] + dg[i-1]*ga[i-1])
    return al, ga

# (a) forced-A formula on FORMAL distinguished words (rational k, t, q)
print("(a) forced-A identity  al5*(m^2 al4^2 - k ga4^2) = 2 k p ga4  on formal distinguished words")
random.seed(1)
bad = 0; tested = 0
for _ in range(3000):
    m = random.randint(1, 30)
    bs = sorted(random.randint(1, 40) for _ in range(4))
    w = [m] + bs
    A, B, C, D = mat(w)
    E = A*D + B*C; G = 2*B*D; H = 2*A*C; dl = abs(A*D - B*C)
    t = F(G, dl); q = H*t/(E + dl)
    k = F(A*(A*t + 2*B), C*(C*t + 2*D))
    al, ga = aux(*bs)
    p = bs[0]*bs[1]*bs[2]
    tested += 1
    if al[5]*(m*m*al[4]**2 - k*ga[4]**2) != 2*k*p*ga[4]:
        bad += 1
    # also (2 m al4 al5 / p)^2 == k q (q+4)
    if (F(2*m*al[4]*al[5], p))**2 != k*q*(q+4):
        bad += 1
print("   tested", tested, "failures", bad)

# alpha formula alpha = 2 r D/(B - r D) symbolic in Q(sqrt k) for a few formal words
print("(a') alpha = 2rD/(B-rD) satisfies y^2 = q y + q (formal words)")
fails = 0
for _ in range(30):
    m = random.randint(1, 9); bs = sorted(random.randint(1, 9) for _ in range(4))
    A, B, C, D = mat([m] + bs)
    E = A*D + B*C; G = 2*B*D; H = 2*A*C; dl = abs(A*D - B*C)
    t = sp.Rational(G, dl); q = H*t/(E + dl)
    k = sp.Rational(A*(A*t + 2*B), C*(C*t + 2*D))
    r = sp.sqrt(k)
    y = 2*r*D/(B - r*D)
    if sp.simplify(sp.radsimp(y**2 - q*y - q)) != 0:
        fails += 1
print("   failures", fails)

# (b) direct forward orbits of sqrt(j^2 u), j<=J, u in {2,3,5,6,7}: any first hit at index >= 3?
def orbit_first_hit(k, maxidx):
    # x = (P + Q sqrt k)/R exact; fixed test x^2 = b x + b
    P, Q, R = 0, 1, 1
    s = isqrt(k)
    digits = []
    for i in range(maxidx + 1):
        # floor((P + sqrt(Q^2 k))/R), Q>0, R>0
        b = (P + isqrt(Q*Q*k)) // R
        digits.append(b)
        # check fixed: x^2 - b x - b == 0 where x=(P+Q r)/R
        # x^2 = (P^2 + Q^2 k + 2PQ r)/R^2
        c0 = P*P + Q*Q*k - b*P*R - b*R*R
        c1 = 2*P*Q - b*Q*R
        if c0 == 0 and c1 == 0:
            return i, digits
        # x' = b/(x - b) = b R/(P - bR + Q r) = bR (P-bR - Q r)/((P-bR)^2 - Q^2 k)
        e = P - b*R
        den = e*e - Q*Q*k
        nP, nQ, nR = b*R*e, -b*R*Q, den
        if nR < 0:
            nP, nQ, nR = -nP, -nQ, -nR
        g = gcd(gcd(abs(nP), abs(nQ)), nR)
        P, Q, R = nP//g, nQ//g, nR//g
    return None, digits

J = 1000
late = 0; at2 = 0; none = 0
for j in range(2, J + 1):
    for u in (2, 3, 5, 6, 7):
        k = j*j*u
        h, dg = orbit_first_hit(k, 10)
        if h is None:
            none += 1
        elif h == 2:
            at2 += 1
        else:
            late += 1; print("   LATE", k, h, dg)
print("(b) radicands j^2u, 2<=j<=%d: first hit at 2: %d, none to index 10: %d, late: %d" % (J, at2, none, late))

# (c) C3: d<=2m-1 => floor(x1) >= m+1, m<=3000
viol = 0
for m in range(1, 3001):
    for d in range(1, 2*m):
        k = m*m + d
        b1 = (m*m + isqrt(m*m*k)) // d
        if b1 < m + 1:
            viol += 1
print("(c) C3 violations for m<=3000:", viol)

# (d) C6 table
print("(d) C6 table")
for (b1, b2, b3, u) in [(5,5,12,2), (5,6,9,2), (6,6,7,2), (6,6,7,3)]:
    j, z = 3, 2
    p = b1*b2*b3; Nu = b2*(b1+1) + b3*(b1+b2); ga4 = b1*(b2*b3 + b2 + b3)
    assert Nu*(j-1) == p
    m = isqrt(j*j*u); Dn = p*p*m*m - u*ga4*ga4*z*z; N = 2*u*ga4*p*z*z
    print("  ", (b1,b2,b3), u, m, Dn, N, N % Dn)
# j=3 defect-1 complete list by brute force within proved bound b1<=6
sols = []
for b1 in range(1, 7):
    for b2 in range(b1, 200):
        for b3 in range(b2, 2000):
            if (b2*(b1+1) + b3*(b1+b2))*2 == b1*b2*b3:
                sols.append((b1, b2, b3))
print("   j=3 defect-1 solutions with b1<=6, b2<200, b3<2000:", sols)

# (e) C8 identity
t = sp.symbols('t', positive=True)
b1 = b2 = 3*t; b3 = 3*t + 1; j = 2*t + 2
p = b1*b2*b3; Nu = b2*(b1+1) + b3*(b1+b2)
print("(e) C8 identity Nu(j-2)-2p =", sp.expand(Nu*(j-2) - 2*p))
print("    smallest t with 9t^2 > 2(2t+2)^2:", min(tt for tt in range(1, 100) if 9*tt*tt > 2*(2*tt+2)**2))
