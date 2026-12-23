"""Referee checks for C-ecf-theory claims C1-C7, C9 (exact arithmetic in Q(sqrt D)).
Usage: py -X utf8 checks.py
"""
from fractions import Fraction as F
from math import gcd, isqrt


class QS:
    """X + Y sqrt(D), exact."""
    def __init__(s, X, Y, D):
        s.X, s.Y, s.D = F(X), F(Y), D

    def conj(s):
        return QS(s.X, -s.Y, s.D)

    def __add__(s, o):
        if isinstance(o, QS):
            return QS(s.X + o.X, s.Y + o.Y, s.D)
        return QS(s.X + o, s.Y, s.D)

    def __sub__(s, o):
        if isinstance(o, QS):
            return QS(s.X - o.X, s.Y - o.Y, s.D)
        return QS(s.X - o, s.Y, s.D)

    def __mul__(s, o):
        if isinstance(o, QS):
            return QS(s.X * o.X + s.Y * o.Y * s.D, s.X * o.Y + s.Y * o.X, s.D)
        return QS(s.X * o, s.Y * o, s.D)

    def inv(s):
        N = s.X * s.X - s.Y * s.Y * s.D
        return QS(s.X / N, -s.Y / N, s.D)

    def norm(s):
        return s.X * s.X - s.Y * s.Y * s.D

    def sign_minus(s, n):
        u = s.X - n
        Y = s.Y
        if Y == 0:
            return (u > 0) - (u < 0)
        if u >= 0 and Y > 0:
            return 1
        if u <= 0 and Y < 0:
            return -1
        v = u * u - Y * Y * s.D
        if Y > 0:
            return 1 if v < 0 else -1
        return 1 if v > 0 else -1

    def floor(s):
        n = int(s.X + s.Y * isqrt(s.D)) - 3
        while s.sign_minus(n + 1) >= 0:
            n += 1
        while s.sign_minus(n) < 0:
            n -= 1
        return n

    def eq(s, o):
        return s.X == o.X and s.Y == o.Y


def step(x):
    b = x.floor()
    return b, (x - b).inv() * b


def prim_form(x):
    tau = x.X * 2
    nu = -x.norm()
    A = tau.denominator * nu.denominator // gcd(tau.denominator, nu.denominator)
    return (A, int(A * tau), int(A * nu))


def fail(msg):
    print("FAIL", msg)


# C1: forward map formula & discriminant on random reduced forms
import random
random.seed(1)
bad = 0
for _ in range(3000):
    A, B, C = random.randint(1, 60), random.randint(1, 60), random.randint(1, 60)
    if gcd(gcd(A, B), C) != 1 or not (A < B + C and C < A + B):
        continue
    D0 = B * B + 4 * A * C
    if isqrt(D0) ** 2 == D0:
        continue
    x = QS(F(B, 2 * A), F(1, 2 * A), D0)
    w, xn = step(x)
    A1, B1, C1 = C + B * w - A * w * w, w * (2 * A * w - B), A * w * w
    e = gcd(gcd(A1, B1), C1)
    if prim_form(xn) != (A1 // e, B1 // e, C1 // e):
        bad += 1
    if (B1 // e) ** 2 + 4 * (A1 // e) * (C1 // e) != D0 * w * w // (e * e):
        bad += 1
    # theta = 1 + rho x
    th = (x * x.conj().inv()) * (-1)
    if not th.eq(x * F(B, C) + 1):
        bad += 1
print("C1 forward/disc/theta mismatches:", bad)
# |x'|<1/2 does not imply rho=2: form (1,3,1)
x = QS(F(3, 2), F(1, 2), 13)
print("C1.4 counterexample (1,3,1): x'=", float(x.X - x.Y * 13 ** 0.5), "rho=B/C=3")

# C3: one-step and two-step preimages
bad = 0
for q in range(1, 120):
    D = q * (q + 4)
    al = QS(F(q, 2), F(1, 2), D)
    for t in range(1, q + 1):
        y = al * F(t, q)
        b, z = step(y)
        if b != t or not z.eq(al):
            bad += 1
        g = gcd(q, t * t)
        if prim_form(y) != (q // g, q * t // g, t * t // g):
            bad += 1
    for t in range(1, q):
        y = al * F(t, q)
        U = 0
        while True:
            U += 1
            x = (al - (q - t)) * F(U, t)
            ok = x.floor() == U and step(x)[1].eq(y) and x.conj().sign_minus(-1) > 0
            # predicted: t > q/2 and U < 2t/(S+q-2t)  <=> U(S+q-2t) < 2t
            pred = (2 * t > q) and (QS(q - 2 * t, 1, D) * U).sign_minus(2 * t) < 0
            if ok != pred:
                bad += 1
            if U > t + 2:
                break
            if ok:
                tau, nu = x.X * 2, -x.norm()
                if tau / nu != F(t * (2 * t - q), U * (q * (t + 1) - t * t)):
                    bad += 1
                if not U < t:
                    bad += 1
print("C3 mismatches:", bad)

# C4: b(b-a)/(ab+a+b) never a positive integer, b>a>=1
hits = [(a, b) for b in range(2, 2500) for a in range(1, b) if (b * (b - a)) % (a * b + a + b) == 0]
print("C4 integer hits b<2500:", hits[:5], len(hits))

# C5: x_1 form and good case <=> x_2 = alpha_{2 b1}
bad = 0
for k in range(2, 6000):
    a = isqrt(k)
    if a * a == k:
        continue
    g = k - a * a
    x0 = QS(0, 1, k)
    b0, x1 = step(x0)
    d = gcd(a * a, g)
    if prim_form(x1) != (g // d, 2 * a * a // d, a * a // d):
        bad += 1
    b1, x2 = step(x1)
    A = g // d
    hit = x2.norm() == -2 * b1 and x2.X * 2 == 2 * b1  # x2 = alpha_q with q = 2 b1: trace q, norm -q
    if hit != (2 % A == 0) or (2 % A == 0) != ((2 * a * a) % g == 0):
        bad += 1
print("C5 mismatches k<6000:", bad)

# C6: embedding criterion
bad = 0
for A in range(1, 40):
    for C in range(1, 200):
        if gcd(A, C) != 1:
            continue
        ok = any((a * a) % C == 0 for a in range(1, 2 * C // A + 1))
        if ok:
            a = min(a for a in range(1, 2 * C // A + 1) if (a * a) % C == 0)
            k = a * a + A * a * a // C
            if isqrt(k) ** 2 == k or isqrt(k) != a:
                bad += 1
                continue
            _, x1 = step(QS(0, 1, k))
            if prim_form(x1) != (A, 2 * C, C):
                bad += 1
            if A * A > 4 * C:
                bad += 1
print("C6 mismatches:", bad)

# C7: family (6m+1,4m+6,2m+3)
bad = 0
for m in range(1, 400):
    A, B, C = 6 * m + 1, 4 * m + 6, 2 * m + 3
    D0 = B * B + 4 * A * C
    x = QS(F(B, 2 * A), F(1, 2 * A), D0)
    digs = []
    for _ in range(5):
        b, x = step(x)
        digs.append(b)
    q = 4 * m + 2
    if digs != [1, m, 4 * m, q, q]:
        bad += 1
    if any((a * a) % C == 0 for a in range(1, 2 * C // A + 1)):
        bad += 1
print("C7 mismatches m<400:", bad)

# C9: k=41093
k = 41093
x = QS(0, 1, k)
digs = []
for _ in range(7):
    b, x = step(x)
    digs.append(b)
print("C9 digits:", digs, "q=1417; 41093 =", 13 * 29 * 109, "q(q+4)=49*u:", 1417 * 1421 == 49 * 41093)

# C2 remark: floor bound not implied by conjugate bound beyond distance 2 (q=3)
q = 3
D = q * (q + 4)
al = QS(F(q, 2), F(1, 2), D)
y = (al - 1) * F(1, 2)  # distance-2 node (t=2,U=1)
assert step(y)[1].eq(al * F(2, 3))
x = (y.inv() + 1) * 2  # I_2(y)
print("I_2(y): reduced?", x.sign_minus(1) > 0, x.conj().sign_minus(-1) > 0 and x.conj().sign_minus(0) < 0,
      "floor", x.floor())
digs = []
z = x
for _ in range(12):
    b, z = step(z)
    digs.append(b)
print("orbit digits of I_2(y):", digs)
