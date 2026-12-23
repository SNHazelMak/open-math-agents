# Exact verification of the identities used in report.md (H4 dictionary, event lemmas).
# Usage: python verify.py KMAX IMAX
import sys
from math import gcd, isqrt
from fractions import Fraction as F
from collections import Counter
from scan import orbit

KMAX = int(sys.argv[1]); IMAX = int(sys.argv[2])
viol = Counter(); checks = Counter(); gaps = Counter(); firstev = Counter(); minUV = {}
for k in range(2, KMAX + 1):
    a = isqrt(k)
    if a * a == k: continue
    g0 = k - a * a
    good = (2 * a * a) % g0 == 0
    orb = orbit(k, IMAX)
    ev = []
    for (i, A, B, C, b, D, M, U, V) in orb:
        tau = F(B, A); nu = F(C, A)
        if i >= 1:
            # P1: integral trace iff tau == b
            checks['P1'] += 1
            if (tau.denominator == 1) != (tau == b): viol['P1'] += 1
            if tau == b: ev.append(i)
        if i + 1 < len(orb):
            A1, B1, C1 = orb[i + 1][1:4]
            # I1: U_{i+1} | V_i ; V_i == den tau_{i+1}
            checks['I1'] += 1
            if V % orb[i + 1][7] != 0 or F(B1, A1).denominator != V: viol['I1'] += 1
            # I2: U_i | den R_{i+1}, R_{i+1} = M^2/(A D) = tau_{i+1}^2/nu_{i+1}
            R1 = F(M * M, A * D)
            checks['I2'] += 1
            if R1 != F(B1 * B1, A1 * C1) or R1.denominator % U != 0: viol['I2'] += 1
        if not good and i >= 1:
            minUV[i] = min(minUV.get(i, 10 ** 9), U * V)
    if good: continue
    # event lemmas
    for j in ev:
        if j + 1 < len(orb):
            (_, A, B, C, b, D, M, U, V) = orb[j]
            Q = F(b * b * A, C)
            A1, B1, C1 = orb[j + 1][1:4]
            checks['E1'] += 1
            # x_{j+1} = alpha_Q : tau=nu=Q ; U_{j+1} = V_j = den Q ; U_j = 1
            if not (F(B1, A1) == Q and F(C1, A1) == Q and orb[j + 1][7] == Q.denominator == V and U == 1):
                viol['E1'] += 1
            if Q.denominator == 1: viol['TAIL'] += 1
            if j >= 1:
                Up = orb[j - 1][7]
                checks['E2'] += 1
                if Q.denominator % Up != 0: viol['E2'] += 1
    for x, y in zip(ev, ev[1:]):
        gaps[y - x] += 1
        if y - x == 2:
            checks['P6'] += 1
            Qx = F(orb[x][4] ** 2 * orb[x][1], orb[x][3]); Qy = F(orb[y][4] ** 2 * orb[y][1], orb[y][3])
            if Qy.denominator % Qx.denominator != 0: viol['P6'] += 1
    if ev: firstev[ev[0]] += 1
print('checks', dict(checks))
print('violations', dict(viol))
print('event gaps', dict(gaps))
print('first event index', dict(sorted(firstev.items())))
print('min U*V by index (nongood)', sorted(minUV.items()))
