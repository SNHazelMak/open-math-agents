"""Forward exact scan: for every nonsquare k in [K0, K1), follow the Blazys orbit of sqrt k
(primitive integer triple (A,B,C), x root of A x^2 = B x + C) until the digit exceeds DMAX or STEPS steps,
and report every index i with x_i = omega_{b_i} (i.e. (A,B,C) = (1,b,b)).
usage: py -X utf8 fwd_scan.py K0 K1 [log10 DMAX] [STEPS]
"""
import sys, time
from math import gcd, isqrt

K0, K1 = int(sys.argv[1]), int(sys.argv[2])
DMAX = 10**int(sys.argv[3]) if len(sys.argv) > 3 else 10**40
STEPS = int(sys.argv[4]) if len(sys.argv) > 4 else 400
t0 = time.time()
hist = {}
late = []
maxsteps = 0
for k in range(K0, K1):
    r = isqrt(k)
    if r*r == k:
        continue
    A, B, C = 1, 0, k
    hit = None
    for i in range(STEPS):
        b = (B + isqrt(B*B + 4*A*C))//(2*A)
        if A == 1 and B == b and C == b:
            hit = i
            break
        if b > DMAX:
            break
        nA = B*b + C - A*b*b
        nB = b*(2*A*b - B)
        nC = A*b*b
        g = gcd(gcd(nA, nB), nC)
        A, B, C = nA//g, nB//g, nC//g
    else:
        maxsteps += 1
    hist[hit] = hist.get(hit, 0) + 1
    if hit is not None and hit != 2:
        late.append((k, hit))
print('k range', K0, K1, 'DMAX 10^%d' % len(str(DMAX)) , 'steps cap', STEPS)
print('first-hit index histogram', {str(k): v for k, v in hist.items()})
print('orbits that hit the step cap before DMAX:', maxsteps)
print('hits at index != 2:', late)
print('time %.1f s' % (time.time()-t0))
