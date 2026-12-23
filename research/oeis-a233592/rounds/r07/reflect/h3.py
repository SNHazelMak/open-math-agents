import sys
from math import isqrt, gcd
from fractions import Fraction as Fr
from lib import orbit, isgood, sqf, sqrtfr
# H3 identities on real orbits, with q chosen in the same quadratic field.
K = int(sys.argv[1]); IMAX = int(sys.argv[2]); QMAX = int(sys.argv[3])
fieldq = {}


def findq(u):
    for c in range(1, QMAX):
        X2 = u * c * c + 4
        X = isqrt(X2)
        if X * X == X2 and X >= 3:
            return (X - 2, c)
    return None


def lcm(a, b):
    return a * b // gcd(a, b)


stats = dict(orbits=0, rec=0, recfail=0, recfail_alt=0, den=0, denfail=0, fac=0, facfail=0, crossings=0)
ex = []
for k in range(2, K + 1):
    a = isqrt(k)
    if a * a == k or isgood(k):
        continue
    u = sqf(k)
    j = isqrt(k // u)
    if u not in fieldq: fieldq[u] = findq(u)
    for (q, c) in ([fieldq[u]] if fieldq[u] else []):
        stats['orbits'] += 1
        Q = q + 2
        orb = orbit(k, IMAX + 2)
        bs = [o[1] for o in orb]
        M = []
        for (A, B, C), b, e in orb:
            M.append(Fr(B) / (2 * sqrtfr(Fr(B * B + 4 * A * C, 4 * k))))
        U = [(Fr(1), Fr(0)), (Fr(a), Fr(1))]
        for n in range(1, IMAX + 1):
            U.append((bs[n] * U[n][0] + bs[n - 1] * U[n - 1][0], bs[n] * U[n][1] + bs[n - 1] * U[n - 1][1]))

        def mul(x, y):
            return (x[0] * y[0] + k * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
        Einv = (Fr(Q, 2), -Fr(c, 2 * j))
        assert mul(Einv, (Fr(Q, 2), Fr(c, 2 * j))) == (1, 0)
        P = [1]
        for b in bs:
            P.append(P[-1] * b)
        NN = 5
        W = {}
        for i in range(1, IMAX + 1):
            base = mul(U[i], U[i - 1])
            cur = base
            for n in range(0, NN):
                W[i, n] = cur[1] / P[i - 1]
                cur = mul(cur, Einv)
            # negative n
            Epos = (Fr(Q, 2), Fr(c, 2 * j))
            cur = mul(base, Epos)
            W[i, -1] = cur[1] / P[i - 1]
        for i in range(2, IMAX):
            for n in range(-1, NN):
                stats['rec'] += 1
                lhs = (W[i, n] - W[i - 1, n]) * (W[i + 1, n] - W[i, n])
                if lhs != bs[i] * (W[i, n] ** 2 - 1):
                    stats['recfail'] += 1
                    if lhs != bs[i - 1] * (W[i, n] ** 2 - 1):
                        stats['recfail_alt'] += 1
                    if len(ex) < 4:
                        ex.append(('rec', k, q, i, n, lhs, bs[i] * (W[i, n] ** 2 - 1)))
        for i in range(1, IMAX + 1):
            s = (Q - Fr(c, j) * M[i]) / 2
            H = lcm(W[i, 0].denominator, s.denominator)
            rowden = lcm(W[i, 0].denominator, W[i, 1].denominator)
            stats['den'] += 1
            if H != rowden:
                stats['denfail'] += 1
                if len(ex) < 8:
                    ex.append(('den', k, q, i, H, rowden))
            for n in range(0, NN - 1):
                stats['fac'] += 1
                if 0 < W[i, n] < 1:
                    stats['crossings'] += 1
                lhs = (Q - 2 * s) ** 2 - (W[i, n + 1] - W[i, n - 1]) ** 2
                if lhs != q * (q + 4) * (1 - W[i, n] ** 2):
                    stats['facfail'] += 1
                    if len(ex) < 12:
                        ex.append(('fac', k, q, i, n))
print(stats)
for e in ex:
    print(e)

