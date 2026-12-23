"""Exact data for the C7 dead end (and the second, size-killed example)."""
from math import gcd
from egypt8 import matrix
from local import local_ok
from sympy import factorint

def Pc(ws):
    n = len(ws); tot = 0
    for mask in range(1 << n):
        if mask & (mask >> 1):
            continue
        pr = 1
        for i in range(n):
            if not (mask >> i) & 1:
                pr *= ws[i]
        tot += pr
    return tot

for w in [(7, 11, 12, 17, 52, 466, 949), (4, 5, 6, 15, 24, 37, 71)]:
    A, B, C, D = matrix(w)
    pi = 1
    for b in w:
        pi *= b
    assert pi % C == 0
    z = pi//C; g = gcd(A, C); N = A//g; h = C//g; e = D//h
    assert D % h == 0 and B == N*e+z
    R0 = (-N*N) % (h*h)
    d5 = w[-1]
    print(w, 'z', z, 'g', factorint(g), 'N', N, 'h', h, factorint(h), 'e', e)
    print('  local ok at every prime dividing 2zhg:', all(local_ok(p, N, h, g, e, z) for p in factorint(2*z*h*g)))
    print('  crude size g*d5+e <= 2zN:', g*d5+e <= 2*z*N, ' 2zN/(g d5+e) =', 2*z*N/(g*d5+e))
    print('  R0 =', R0, ' R0 <= 2zN/(g d5+e):', R0*(g*d5+e) <= 2*z*N)
    # adjacent content test gcd(b_i,b_{i+1}) | z
    print('  adjacent content ok:', all(z % gcd(x, y) == 0 for x, y in zip(w, w[1:])))
    # vertex tests (r08-test1 C3) on the inner list I=(d1..d5), d0=d6=1
    I = list(w[2:]); ext = [1]+I+[1]
    ok = True
    for v in range(1, 6):
        if z % gcd(ext[v], ext[v-1]*ext[v+1]):
            ok = False
        left = I[:max(0, v-2)]; right = I[v+1:]
        if (z*Pc(left)*Pc(right)) % ext[v]:
            ok = False
    print('  vertex tests ok:', ok)

    # r08-test1 C12 (4), even length, v=1, H=a, b=d4, w=d5, sigma=gcd(b,z), P_*=P(d1,d2,d3)
    from fractions import Fraction as Fr
    a_, B_ = w[0], w[1]; b, ww = I[3], I[4]; sg = gcd(b, z); Ps = Pc(I[:3])
    rhs = Fr(z*z, b*sg)+Fr(2*a_*(B_+1)*z*Ps, sg*ww*ww)
    print('  r08 C12 inequality 1 < rhs holds:', 1 < rhs, float(rhs))
