# Which orbits have integral formal trace of beta_{i} = U_i^2/N(U_i) at an even index i, outside the good case?
# usage: py -X utf8 qint_nongood.py U J IMAX
from math import isqrt, gcd
import sys
from scan_odd import orbit

U = int(sys.argv[1]); J = int(sys.argv[2]); IMAX = int(sys.argv[3])
cnt = 0; ex = []
for j in range(1, J + 1):
    k = j * j * U
    a = isqrt(k); g = k - a * a
    good = (2 * a * a) % g == 0
    if good:
        continue
    ob = orbit(k, IMAX + 1)
    b = [o[0] for o in ob]
    A, B, C, D = 1, 0, 0, 1
    for i in range(IMAX):
        A, B = A * b[i] + B, A * b[i]
        C, D = C * b[i] + D, C * b[i]
        n = i + 1
        Dl = A * A - k * C * C
        if (4 * k * C * C) % abs(Dl) == 0:
            cnt += 1
            if len(ex) < 30:
                ex.append((j, n, b[:n + 2], 4 * k * C * C // Dl))
print('U', U, 'J', J, 'nongood integral-trace events', cnt)
for e in ex:
    print(e)
