import sys
from fractions import Fraction as Fr
from math import gcd
# H14: n odd >=5 inner word I, (X Y;P Q) = (1 0;1 1) prod [[d,d],[1,0]], p = prod d
# 0<z<H<=d_1, zP = H p, lambda = H(B + X/P), S = sP+Q, F = lambda(lambda S + 2z)/S.
# Claim: squarefree den(F) => d_mid | z  (impossible as d_mid >= H > z). So any squarefree den(F) refutes.
n = int(sys.argv[1]); CAP = int(sys.argv[2]); SRANGE = int(sys.argv[3]); BMAX = int(sys.argv[4])


def sqfree(m):
    d = 2
    while d * d <= m:
        if m % (d * d) == 0:
            return False
        d += 1
    return True


tuples = 0; tested = 0; hits = []


def rec(I):
    global tuples, tested
    if len(I) == n:
        X, Y, P, Q = 1, 0, 1, 1
        p = 1
        for d in I:
            X, Y, P, Q = X * d + Y, X * d, P * d + Q, P * d
            p *= d
        for H in range(1, I[0] + 1):
            if (H * p) % P:
                continue
            z = H * p // P
            if not (0 < z < H):
                continue
            tuples += 1
            for s in range(I[-1], I[-1] + SRANGE):
                S = s * P + Q
                for B in range(0, BMAX + 1):
                    lam = H * (B + Fr(X, P))
                    F = lam * (lam * S + 2 * z) / S
                    tested += 1
                    if sqfree(F.denominator):
                        if len(hits) < 10:
                            hits.append((I, H, z, s, B, F, 'mid', I[n // 2]))
        return
    lo = I[-1] if I else 1
    for x in range(lo, CAP + 1):
        rec(I + [x])


rec([])
print('n', n, 'cap', CAP, '(I,H,z) tuples', tuples, 'F tested', tested, 'squarefree-den hits', len(hits))
for h in hits:
    print(h)
