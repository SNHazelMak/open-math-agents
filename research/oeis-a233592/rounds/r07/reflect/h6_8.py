import sys
from math import gcd, isqrt
from functools import reduce
# H6: rho=2 nodes (B=2C) at backward depth>=2 from alpha_q have A^2 > 4C except (4,10,5) at q=16.
# H8: pruning: child with A^2/B >= 2 and B >= C => every (valid) parent has A^2/B >= 2.
Q1 = int(sys.argv[1]); Q2 = int(sys.argv[2]); DEP = int(sys.argv[3])


def red(F):
    g = reduce(gcd, F)
    return tuple(v // g for v in F)


def floorx(F):
    A, B, C = F
    r = isqrt(B * B + 4 * A * C)
    return (B + r) // (2 * A)


def msq(C):
    m = 1; d = 2
    while d * d <= C:
        while C % (d * d) == 0:
            C //= d * d; m *= d
        d += 1
    return m


nodes = 0; rho2 = 0; small = []; h8viol = []; h8tests = 0
mincrit = None
for q in range(Q1, Q2 + 1):
    D = q * q + 4 * q
    if isqrt(D) ** 2 == D:
        continue
    stack = [((1, q, q), q, 0, ())]
    while stack:
        F, maxb, d, word = stack.pop()
        if d >= DEP:
            continue
        fx = floorx(F)
        A, B, C = F
        childok = (A * A >= 2 * B and B >= C and d >= 1)
        for b in range(1, min(maxb, fx) + 1):
            if d == 0 and b == q:
                continue
            P = red((C, b * (2 * C - B), b * b * (A + B - C)))
            if P[0] + P[1] - P[2] <= 0:
                continue
            nodes += 1
            w = (b,) + word
            if childok:
                h8tests += 1
                if P[0] * P[0] < 2 * P[1]:
                    if len(h8viol) < 10:
                        h8viol.append((q, word, F, b, P))
            if P[1] == 2 * P[2] and d + 1 >= 2:
                rho2 += 1
                A2, B2, C2 = P
                m = msq(C2)
                crit = (A2, 2 * m)
                if mincrit is None or A2 * mincrit[1] < mincrit[0] * 2 * m:
                    mincrit = (A2, 2 * m, q, w, P)
                if A2 * A2 <= 4 * C2:
                    small.append((q, w, P, 'A<=2m(C)!!' if A2 <= 2 * m else ''))
            stack.append((P, b, d + 1, w))
print('q', Q1, Q2, 'depth', DEP, 'nodes', nodes, 'rho2 nodes depth>=2', rho2)
print('A^2<=4C rho2 nodes:', small[:20], len(small))
print('min A/(2m(C)):', mincrit)
print('H8 pruning tests', h8tests, 'violations', len(h8viol))
for v in h8viol:
    print('  ', v)
