"""Referee checks for T3-oddq session 2. Exact arithmetic only.

py -X utf8 -B check.py
"""
import sys
from fractions import Fraction as F
from math import gcd, isqrt
import random

sys.path.insert(0, r"..\s2")
import parity_tree as pt  # noqa: E402  (reused only for shape/coset/prod/sub)


def v2(n):
    n = abs(n)
    assert n
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def sqfree(n):
    c, u, x, p = 1, 1, n, 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        u *= x
    return c, u


# ---------- P1 ----------
def check_p1():
    rnd = random.Random(1)
    n = 0
    for _ in range(20000):
        u = 8 * rnd.randrange(0, 500) + 5
        A = rnd.randrange(-10**6, 10**6)
        C = rnd.randrange(-10**6, 10**6)
        N = A * A - u * C * C
        if N:
            assert v2(N) % 2 == 0, (u, A, C)
            n += 1
    for q in range(1, 20001, 2):
        c, u = sqfree(q * (q + 4))
        assert c % 2 == 1 and u % 8 == 5
    print("P1 ok", n)


# ---------- P2: continuant norm identity on real orbits ----------
class QS:
    """a + b*sqrt(k), rationals."""

    def __init__(self, a, b, k):
        self.a, self.b, self.k = F(a), F(b), k

    def __add__(s, o):
        return QS(s.a + o.a, s.b + o.b, s.k)

    def __mul__(s, o):
        return QS(s.a * o.a + s.k * s.b * o.b, s.a * o.b + s.b * o.a, s.k)

    def inv(s):
        n = s.a * s.a - s.k * s.b * s.b
        return QS(s.a / n, -s.b / n, s.k)

    def norm(s):
        return s.a * s.a - s.k * s.b * s.b

    def floor(s):
        # floor(a + b sqrt k) exactly
        # a + b sqrt k = (P + Q sqrt k)/D with integers
        D = s.a.denominator * s.b.denominator // gcd(s.a.denominator, s.b.denominator)
        P = int(s.a * D)
        Q = int(s.b * D)
        # floor((P + Q sqrt k)/D)
        if Q >= 0:
            r = isqrt(Q * Q * s.k)
        else:
            r = -isqrt(Q * Q * s.k) - 1
            if r * r == Q * Q * s.k:
                r += 1
        # r = floor(Q sqrt k) (k nonsquare)
        return (P + r) // D


def check_p2():
    cnt = 0
    for k in range(2, 400):
        if isqrt(k) ** 2 == k:
            continue
        x = QS(0, 1, k)
        U_prev, U = None, QS(1, 0, k)
        P = 1
        nuprod = F(1)
        digits = []
        for n in range(12):
            b = x.floor()
            digits.append(b)
            # y_n = -conj(x_n)
            y = QS(-x.a, x.b, k)
            Unew = U * (QS(b, 0, k) + y)
            frac = x + QS(-b, 0, k)
            xn = QS(b, 0, k) * frac.inv()
            P *= b
            nu = -(xn.norm())  # nu = -x x'
            nuprod *= nu
            U = Unew
            # identity N(U_{n+1}) = (-1)^{n+1} P^2 / prod_{i=1}^{n+1} nu_i
            assert U.norm() == (-1) ** (n + 1) * F(P * P) / nuprod, (k, n)
            assert U.a.denominator == 1 and U.b.denominator == 1
            cnt += 1
            x = xn
            if b > 10**8:
                break
    print("P2 continuant-norm identity ok on", cnt, "steps")
    # good tails: |N(U_N)| = 2 P j / c
    for k, N in [(2, 2), (5, 2), (3, 2), (6, 2), (8, 2), (11, 2)]:
        x = QS(0, 1, k)
        U = QS(1, 0, k)
        P = 1
        bs = []
        for n in range(N):
            b = x.floor()
            bs.append(b)
            y = QS(-x.a, x.b, k)
            U = U * (QS(b, 0, k) + y)
            x = QS(b, 0, k) * (x + QS(-b, 0, k)).inv()
            P *= b
        q = x.floor()
        c, u = sqfree(q * (q + 4))
        j2 = F(k, u)
        j = isqrt(j2.numerator)
        if j * j * u != k:
            print(" skip", k)
            continue
        print(" good tail k", k, "digits", bs, "q", q, "N(U_N)", U.norm(), "2Pj/c", F(2 * P * j, c))


# ---------- P5 / P6 / P7 ----------
def check_p5_p7():
    fails = 0
    for q in range(1, 40001, 2):
        c, u = sqfree(q * (q + 4))
        for r in range(-30, 31):
            if q + r == 0:
                continue
            if (r * (r - 4)) % gcd(c, q + r):
                fails += 1
    print("P5 fails", fails)
    # P7: q = 5 mod 10 -> gcd(c,q-1)=1 ; q = 23 mod 30 -> gcd(c,q-1)=1 and 5 does not divide c
    triv = 0
    for q in range(5, 200001, 10):
        c, u = sqfree(q * (q + 4))
        assert gcd(c, q - 1) == 1
    for q in range(23, 200001, 30):
        c, u = sqfree(q * (q + 4))
        assert gcd(c, q - 1) == 1
        assert c % 5 != 0
        assert (q * (q + 4)) % 5 != 0  # 5 never divides c here, hit or no hit
        triv += 1
    print("P7 ok; 5 does not divide q(q+4) for all", triv, "q = 23 mod 30 (trivial)")


# ---------- Cap tree with digit forms (replicates caps.py rule) ----------
def tree(L, cutoff, depth, par):
    t = F(1, cutoff)
    B = cutoff / L - 2
    out = []

    def visit(s, n, p, r, path, digs):
        a, b, el, eu = pt.shape(p, r, t)
        assert a > 0
        if len(path) == depth:
            out.append(("interior", s, n, path, digs))
            return
        for end in ([False, True] if len(path) >= 2 else [False]):
            f = 2 if end else 1
            lo = B / (f * B + 1) - eu
            hi = max(a * L / f, (a * cutoff + b + eu) / (f * B + 1)) - el
            if not path:
                lo = max(lo, F(2))
            for h, ss, nn in pt.coset(a, b, s, n, lo, hi):
                u = pt.prod(pt.affine(a, b - h), r)
                v = pt.sub(p, u)
                dig = (a, b - h)
                if not end:
                    visit(ss, nn, u, v[1:], path + (h,), digs + (dig,))
                else:
                    A, C, EL, EU = pt.shape(u, v[1:], t)
                    for z, sss, nnn in pt.coset(A / 2, (C - 1) / 2, ss, nn, (-EU - 1 / (B + 1)) / 2, -EL / 2):
                        q0 = cutoff + (sss - cutoff) % nnn
                        _, _, ELL, EUU = pt.shape(u, v[1:], F(1, q0))
                        if not -EUU - 1 / (q0 / L - 1) <= 2 * z <= -ELL:
                            continue
                        b1 = (A / 2, (C - 1) / 2 - z)
                        # depth p = len(path) interior steps, endpoint node is Z_3 = Z_{N-p}
                        out.append(("endpoint", sss, nnn, path + (h, 2 * z), digs + (dig, b1), len(path) + 3))

    visit(par, 2, [F(1), F(-1)], [F(1)], (), ())
    return out


def ev(d, q):
    v = d[0] * q + d[1]
    assert v.denominator == 1
    return v.numerator


def suffix_parities(rows, qmax_steps=400):
    res = []
    for row in rows:
        s, n, digs = row[1], row[2], row[4]
        q = s + n * ((10000 - s + n - 1) // n) if s < 10000 else s
        pars = set()
        for _ in range(qmax_steps):
            vals = [ev(d, q) for d in digs]
            if all(vals):
                pars.add(sum(v2(x) for x in vals) % 2)
            q += n
        res.append((row[0], s, n, sorted(pars)))
    return res


def check_trees():
    r4 = tree(F(4), 10000, 4, 1)
    print("L=4 depth4 odd:", len(r4), "endpoints", sum(r[0] == "endpoint" for r in r4))
    for x in suffix_parities(r4):
        print("  suffix parity", x)
    # P8 sentence: 5 mod 10, k even => v2(q-1)=2 ?
    bad = [k for k in range(0, 40, 2) if v2(10 * k + 4) != 2]
    print("  P8 '5 mod 10, k even => v2(t)=2' counterexamples k =", bad[:5])
    r5 = tree(F(5), 10000, 4, 1)
    print("L=5 depth4 odd:", len(r5), "endpoints", sum(r[0] == "endpoint" for r in r5))
    sp = suffix_parities(r5, 200)
    print("  constant-parity nodes:", [x for x in sp if len(x[3]) < 2])
    for r in r5:
        if r[0] == "endpoint":
            print("  ENDPOINT", r[1], "mod", r[2], "path", r[3], "true N =", r[5],
                  "digit count incl b1 =", len(r[4]))
            return r
    return None


# ---------- realizability of the endpoint word ----------
class QR:
    """X + Y*S, S = sqrt(q(q+4)), rationals."""

    def __init__(self, X, Y, D):
        self.X, self.Y, self.D = F(X), F(Y), D

    def __add__(s, o):
        return QR(s.X + o.X, s.Y + o.Y, s.D)

    def __mul__(s, o):
        return QR(s.X * o.X + s.D * s.Y * o.Y, s.X * o.Y + s.Y * o.X, s.D)

    def inv(s):
        n = s.X * s.X - s.D * s.Y * s.Y
        return QR(s.X / n, -s.Y / n, s.D)


def realize(ep, count=300):
    s, n, digs = ep[1], ep[2], ep[4]
    # digs: b_{N-1}, b_{N-2}, ..., b_2 (endpoint h), b_1
    q = s + n * ((10000 - s + n - 1) // n)
    nonzero = 0
    mono_bad = 0
    for _ in range(count):
        D = q * (q + 4)
        bs = [ev(d, q) for d in digs]  # backward order
        if any(bs[i] < bs[i + 1] for i in range(len(bs) - 1)):
            mono_bad += 1
        x = QR(F(q, 2), F(1, 2), D)  # alpha
        for b in bs:
            x = QR(b, 0, D) * (QR(1, 0, D) + x.inv())
        one_plus = QR(1, 0, D) + x.inv()
        if one_plus.X != 0:
            nonzero += 1
        q += n
    print("  endpoint word: q tested", count, "nondecreasing failures", mono_bad,
          "rational part of 1+1/x_1 nonzero in", nonzero)


if __name__ == "__main__":
    check_p1()
    check_p2()
    check_p5_p7()
    ep = check_trees()
    if ep:
        realize(ep)
    print("REFEREE_CHECKS_DONE")
