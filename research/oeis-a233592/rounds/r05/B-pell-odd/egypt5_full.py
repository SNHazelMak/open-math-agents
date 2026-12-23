# For L=5 Egyptian+window+Pell solutions (egypt5 logic), test the remaining conditions of C4 (v) and the exact
# H1 distinguished equations with b_4 from C2: t = 2BD/P_L, q = 2AD/P_L, radicand k C(Ct+2D) = A(At+2B), k = j^2 u.
# usage: py -X utf8 egypt5_full.py U F ZMAX
from math import isqrt, gcd
from fractions import Fraction as Fr
import sys

def mats(word):
    A, B, C, D = 1, 0, 0, 1
    for w in word:
        A, B = A * w + B, A * w
        C, D = C * w + D, C * w
    return A, B, C, D

U, F, ZMAX = map(int, sys.argv[1:4])
cnt = dict(pell=0, b4int=0, b4ord=0, tint=0, H1=0, rad=0)
rows = []
for z in range(1, ZMAX + 1):
    j = z + F
    a = isqrt(j * j * U)
    b1 = a + 1
    while F * b1 * b1 <= z * (3 * b1 + 1):
        m = F * b1 - z
        if m > 0:
            b2 = max(b1, z * b1 // m + 1)
            while True:
                den = m * b2 - z * b1
                if den <= 0:
                    b2 += 1; continue
                num = z * b2 * (b1 + 1)
                if num < b2 * den:
                    break
                if num % den == 0:
                    b3 = num // den
                    w = b2 * b3 + b2 + b3
                    w5 = b1 * b2 + b1 * b3 + b2 * b3 + b2
                    N5 = a * a * w5 * w5 - U * F * F * b1 * b1 * w * w
                    if N5 > 0 and (4 * U * F * F * b1 * b1 * w * w) % N5 == 0:
                        cnt['pell'] += 1
                        q = 4 * U * F * F * b1 * b1 * w * w // N5
                        rho = Fr(j, z)
                        b4 = (Fr(z * (q + 2), 2 * j) - b1 * b3 * (b2 + 1)) / (b1 * w)
                        rec = [z, j, a, (b1, b2, b3), q, b4]
                        if b4.denominator == 1:
                            cnt['b4int'] += 1
                            b4 = int(b4)
                            if b4 >= b3:
                                cnt['b4ord'] += 1
                                t = 2 * rho * b4 * b1 * w
                                if t.denominator == 1:
                                    cnt['tint'] += 1
                                    t = int(t)
                                    A, B, C, D = mats([a, b1, b2, b3, b4])
                                    PL = a * b1 * b2 * b3 * b4
                                    ok = (2 * B * D) % PL == 0 and (2 * A * D) % PL == 0 and \
                                        2 * B * D // PL == t and 2 * A * D // PL == q
                                    if ok:
                                        cnt['H1'] += 1
                                    k = j * j * U
                                    if k * C * (C * t + 2 * D) == A * (A * t + 2 * B):
                                        cnt['rad'] += 1
                                    rec += [t, ok]
                        rows.append(rec)
                b2 += 1
        b1 += 1
print('U', U, 'F', F, 'ZMAX', ZMAX, cnt)
for r in rows[:30]:
    print(r)
