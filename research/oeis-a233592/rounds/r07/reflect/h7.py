import sys
from math import isqrt
from lib import orbit, primes, vp
# H7 claims: (a) level law l(i+1)-l(i) = v_p(b_i) - v_p(e_{i+1}) with l=v_p(f_i) [i.e. Delta_{i+1}=b^2 Delta_i/e^2]
# (b) p | e_{i+1}, p odd, p !| b_i  ==>  p | B_i and p^2 | C_i
K = int(sys.argv[1]); N = int(sys.argv[2])
tests = 0; fa = 0; fb = 0; ex = []
for k in range(2, K + 1):
    a = isqrt(k)
    if a * a == k:
        continue
    orb = orbit(k, N + 1)
    for i in range(N):
        (A, B, C), b, e = orb[i]
        (A2, B2, C2), _, _ = orb[i + 1]
        if (B2 * B2 + 4 * A2 * C2) * e * e != b * b * (B * B + 4 * A * C):
            fa += 1
        for p in primes(e):
            if p == 2 or b % p == 0:
                continue
            tests += 1
            if not (B % p == 0 and C % (p * p) == 0):
                fb += 1
                if len(ex) < 5:
                    ex.append((k, i, (A, B, C), b, e, p))
print('level-law failures', fa, 'content tests', tests, 'claim(b) failures', fb)
for x in ex:
    print(x)
