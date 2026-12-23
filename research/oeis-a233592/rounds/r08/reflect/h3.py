"""H3: bilinear Euclidean certificates for NB19 odd inner lists.
Usage: py h3.py n cap
"""
import sys
sys.path.insert(0, r'..\..\r06\test1')
from math import gcd, prod
from checks import matrix, local, generate

def euclid_vecs(U, J):
    out = []
    r0, r1 = J, U % J
    c0, c1 = 0, 1
    if r1 == 0: return [(1, 0)]
    out.append((c1, r1))
    while r1:
        qq = r0//r1
        r0, r1 = r1, r0-qq*r1
        c0, c1 = c1, c0-qq*c1
        out.append((c1, r1))
    res = []
    for a, x in out:
        if a < 0: a, x = -a, -x
        if a > 0: res.append((a, x))
    return res

def crt(a1, m1, a2, m2):
    # gcd(m1,m2)=1
    if m2 == 1: return a1 % m1
    t = ((a2-a1)*pow(m1, -1, m2)) % m2
    return (a1+m1*t) % (m1*m2)

def certify(h, M, N, N0, v, Dst, H, z, d1):
    for m in sorted({1, H//gcd(H, z), M}):
        if M % m: continue
        J = h*m
        R = crt(N0 % h, h, (2*N0) % m, m)
        for t in range(1, 2*d1+1):
            if gcd(t, J) != 1: continue
            ti = pow(t, -1, J) if J > 1 else 0
            V1 = euclid_vecs((t*N) % J, J) if J > 1 else [(1, 0)]
            V2 = euclid_vecs((ti*R) % J, J) if J > 1 else [(1, 0)]
            for a, x in V1:
                for b, y in V2:
                    ab = a*b; vxy = v*x*y
                    if -J < ab+vxy and Dst*ab+vxy < J:
                        if vxy % ab == 0 and 1 <= -vxy//ab <= Dst: continue
                        return (m, t)
    return None

n = int(sys.argv[1]); cap = int(sys.argv[2])
lists = 0; params = 0; cert = 0; fails = []; twist = {}
for I, H, z in generate(n, cap):
    if not local(I, H, z): continue
    lists += 1
    x, y, P, Q = matrix(I)
    h = P//gcd(H*x, P)
    N0 = H*x*h//P
    r, l = P//h, Q//h
    G = H*gcd(x, y); M = G//gcd(G, z)
    d1, dn = I[0], I[-1]
    choices = [(B, 1) for B in range(H, d1+1)]
    v = 2
    while v*H*H < d1*d1:
        choices.append((0, v)); v += 1
    for B, v in choices:
        N = N0+H*B*h
        Dst = (2*v*z*N)//(dn*r+l)
        if Dst < 1: continue
        params += 1
        c = certify(h, M, N, N0, v, Dst, H, z, d1)
        if c is None: fails.append((I, H, z, B, v, Dst, h, M))
        else:
            cert += 1; twist[c[1]] = twist.get(c[1], 0)+1
print('n', n, 'cap', cap, 'local lists', lists, 'params with D*>=1', params, 'certified', cert, 'fails', len(fails))
print('twists', sorted(twist.items())[:20])
for f in fails[:10]: print(' FAIL', f)
