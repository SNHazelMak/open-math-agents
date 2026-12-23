# For odd L and small u, examine the real defect f_real = j(1 - P_{L-1}/A_{L-1}) along orbits of sqrt(j^2 u).
# usage: py -X utf8 defect_dist.py U J L
from math import isqrt, gcd
from fractions import Fraction as Fr
import sys
from scan_odd import orbit

U = int(sys.argv[1]); J = int(sys.argv[2]); L = int(sys.argv[3])
best = []
ge1 = 0
for j in range(1, J + 1):
    k = j * j * U
    ob = orbit(k, L + 1)
    b = [o[0] for o in ob]
    A, B = 1, 0
    P = 1
    for i in range(L - 1):
        A, B = A * b[i] + B, A * b[i]
        P *= b[i]
    f = Fr(j * (A - P), A)
    if f >= 1:
        ge1 += 1
        best.append((float(f), j, b[:L]))
best.sort(reverse=True)
print('U', U, 'L', L, 'J', J, '#f>=1:', ge1)
for x in best[:15]:
    print(x)
