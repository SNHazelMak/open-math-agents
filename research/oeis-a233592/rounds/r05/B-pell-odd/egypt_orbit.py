# On genuine orbits of sqrt(j^2 u), L=5: how often does the digit-only Egyptian condition w5 | f b1 b2 b3 hold
# (for f=1,2), and when it does, what is z' = f b1b2b3/w5 compared with the true z-candidate j - f ?
# usage: py -X utf8 egypt_orbit.py U J
from math import isqrt, gcd
import sys
from scan_odd import orbit
U, J = map(int, sys.argv[1:3])
hits = []
for j in range(1, J + 1):
    b = [o[0] for o in orbit(j * j * U, 4)]
    a, b1, b2, b3 = b
    w5 = b1 * b2 + b1 * b3 + b2 * b3 + b2
    P = b1 * b2 * b3
    for f in (1, 2):
        if (f * P) % w5 == 0:
            hits.append((j, f, b, f * P // w5, j - f))
            break
print('U', U, 'J', J, 'orbits with w5 | f b1b2b3 (f<=2):', len(hits))
for h in hits[:25]:
    print(h)
