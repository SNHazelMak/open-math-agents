import sys
from math import isqrt, gcd
from fractions import Fraction as Fr
from lib import orbit, isgood, sqrtfr
# H2: M_i = phi_i/theta_i ; identity (M_{i-1}+M_i)(M_i+M_{i+1}) = b_i (k - M_i^2)
# d_i = den M_i ; R_i = d_i/gcd(d_{i-1},d_i) ; D_i = d_i/gcd(d_i,d_{i+1})
# claim: gcd(R_i, D_h) | K_{i,h}, K = bottom coord of T_{b_h}...T_{b_i}(1,1)^t, T_b=[[0,b],[1,b]]
K = int(sys.argv[1]); IMAX = int(sys.argv[2])
fails = 0; tests = 0; nontriv = 0; idfail = 0
ex = []
for k in range(2, K + 1):
    a = isqrt(k)
    if a * a == k or isgood(k):
        continue
    orb = orbit(k, IMAX + 2)
    M = []
    for (A, B, C), b, e in orb:
        rho = sqrtfr(Fr(B * B + 4 * A * C, 4 * k))
        M.append(Fr(B) / (2 * rho))
    bs = [o[1] for o in orb]
    assert M[0] == 0 and M[1] == a
    for i in range(1, IMAX + 1):
        if (M[i - 1] + M[i]) * (M[i] + M[i + 1]) != bs[i] * (k - M[i] ** 2):
            idfail += 1
    d = [m.denominator for m in M]
    for i in range(1, IMAX + 1):
        Ri = d[i] // gcd(d[i - 1], d[i])
        if Ri == 1:
            continue
        v = (1, 1)
        for h in range(i, IMAX + 1):
            b = bs[h]
            v = (b * v[1], v[0] + b * v[1])
            Dh = d[h] // gcd(d[h], d[h + 1])
            g = gcd(Ri, Dh)
            tests += 1
            if g > 1:
                nontriv += 1
            if v[1] % g:
                fails += 1
                if len(ex) < 10:
                    ex.append((k, i, h, Ri, Dh, v[1], bs[:h + 1]))
print('identity failures', idfail, 'pair tests', tests, 'nontrivial gcd', nontriv, 'fails', fails)
for e in ex:
    print(e)
