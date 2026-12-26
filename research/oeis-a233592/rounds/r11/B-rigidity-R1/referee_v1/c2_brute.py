"""Referee brute force of the C2 parameter case analysis (exact integers).

Enumerate NB22 C8 parameters: J>=2, 1<=D<=J, c | gcd(J^2-1,D), l=D/c, u=(J^2-1)/c,
w | u+l, s=(u+l)/w > J*l, r>=1; B=J+s r, H=J w+r u, z=J B+D, t=s(BH-w)/l (must be integral),
Q=t+z-1, x=(Q+2)J-B.  C2 claims: x = 1 mod H never happens; x = -1 mod H only with w=1,
and then s/(J l) <= 2 (so v=H) and (x+1)/H > H^2+3H+1.
"""
import sys
from math import gcd

Jmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rmax = int(sys.argv[2]) if len(sys.argv) > 2 else 60
cnt = 0; plus = []; minus = []; minus_bad = []
for J in range(2, Jmax+1):
    K = J*J-1
    for D in range(1, J+1):
        for c in range(1, D+1):
            if K % c or D % c:
                continue
            l, u = D//c, K//c
            n = u+l
            for w in range(1, n+1):
                if n % w:
                    continue
                s = n//w
                if s <= J*l:
                    continue
                for r in range(1, rmax+1):
                    B = J+s*r; H = J*w+r*u; z = J*B+D
                    num = s*(B*H-w)
                    if num % l:
                        continue
                    t = num//l; Q = t+z-1; x = (Q+2)*J-B
                    cnt += 1
                    if (x-1) % H == 0:
                        plus.append((J, D, c, w, r))
                    if (x+1) % H == 0:
                        minus.append((J, D, c, w, r))
                        ok = (w == 1 and s <= 2*J*l and (x+1)//H > H*H+3*H+1)
                        if not ok:
                            minus_bad.append((J, D, c, w, r, s, l, H, x))
print('tuples', cnt)
print('eps=+1 hits', len(plus), plus[:10])
print('eps=-1 hits', len(minus), minus[:10])
print('eps=-1 violating proof shape', len(minus_bad), minus_bad[:10])
