"""S-basis orbit tests for H9 (odd conductor lock), H11 (2-adic lock), H12 (unit gap).
Candidate: q, q(q+4)=c^2 u, 1<=j<c, x_0 = (j/c) S, S = sqrt(q(q+4)).  x = (p + s S)/d lowest terms, d>0.
Usage: py sbasis.py qmax steps
"""
import sys
from math import gcd, isqrt
import sympy

def v(n, p):
    if n == 0: return 99
    e = 0
    while n % p == 0:
        n //= p; e += 1
    return e

def norm(p, s, d):
    g = gcd(gcd(p, s), d)
    if d < 0: g = -g
    return p//g, s//g, d//g

def floor_x(p, s, d, S2):
    # floor((p + s sqrt S2)/d), d>0
    t = isqrt(s*s*S2)
    return (p+t)//d if s > 0 else (p-t-1)//d

qmax = int(sys.argv[1]); steps = int(sys.argv[2])
v9 = []; v11 = []; v12 = []; n9 = n11 = n12 = 0; n12cleared = 0
for q in range(1, qmax+1):
    S2 = q*(q+4)
    f = sympy.factorint(S2)
    c = 1
    for p_, e in f.items(): c *= p_**(e//2)
    if c == 1: continue
    oddp = [p_ for p_ in sympy.factorint(c) if p_ % 2]
    for j in range(1, c):
        if (j*q) % c == 0: continue  # good / integral case
        obs = [p_ for p_ in oddp if v(c, p_) > v(j, p_)]
        two = (q % 2 == 0 and v(c, 2) > v(j, 2))
        if not obs and not two: continue
        x = norm(0, j, c)
        digs = []
        for i in range(steps+1):
            p, s, d = x
            for pr in obs:
                if all(b % pr for b in digs):
                    n9 += 1
                    if not (v(s, pr) == 0 and v(d, pr) >= 1 and v(p, pr) >= 1):
                        v9.append((q, j, c, pr, i, digs[:], x))
                if v(p, pr) == 0 and v(s, pr) == 0 and v(d, pr) == 0:
                    n12cleared += 1
                    if min(v(2*s-d, pr), v(2*p-q*d, pr)) > 0:
                        v12.append((q, j, c, pr, i, digs[:], x))
            if two and all(b % 2 for b in digs):
                n11 += 1
                if not (v(s, 2) == 0 and v(d, 2) >= v(c, 2)-v(j, 2)):
                    v11.append((q, j, c, i, digs[:], x))
            if i == steps: break
            b = floor_x(p, s, d, S2)
            digs.append(b)
            if b > q: break
            # b/(x-b) = b d / ((p-bd) + sS)
            pp = p-b*d
            x = norm(b*d*pp, -b*d*s, pp*pp-s*s*S2)
print('H9 checks', n9, 'viol', len(v9)); [print(' ', r) for r in v9[:8]]
print('H11 checks', n11, 'viol', len(v11)); [print(' ', r) for r in v11[:8]]
print('H12 cleared states', n12cleared, 'viol', len(v12)); [print(' ', r) for r in v12[:8]]
