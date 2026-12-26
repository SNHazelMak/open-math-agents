"""Exhaustive monotone words in the indicated rectangular boxes, in integers."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd, prod


def registers(ds):
    A, B, C, D = 1, 0, 0, 1
    for z in ds:
        A, B, C, D = (A+B)*z, A, (C+D)*z, C
    return A, B, C, D


def check(ds, x):
    n = len(ds)
    a, e, t = ds[0], ds[-2], ds[-1]
    A, B, C, D = registers(ds)
    U, V0, V, W0 = registers(ds[:-2])
    X, Y = U+V0, V+W0
    H = prod(ds[:-2])
    assert Y*U-X*V == (-1)**n*H
    K0, N = X*V+Y*U, 2*X*Y*e
    L = N+K0
    assert A*D+B*C+2*B*D == e*(L*t+N)
    assert x*(A*D+B*C+2*B*D) == 2*A*C
    assert L*L-H*H == 4*X*Y*(X*e+U)*(Y*e+V)
    assert N*(L*t+N)*x == (L*L-H*H)*t*t
    c = gcd(t, N)
    p, q = t//c, N//c
    assert not x % (p*p)
    z = x//(p*p)
    r = L-p*q*z
    assert L*L == H*H+q*z*(L*p+q)
    assert r*r-H*H == q*z*(q-p*r) and not (r-K0) % q and r > 0
    assert (r == H) == (H*t == N)
    assert (r > H) == (q > p*r)
    if n == 3:
        assert t == Q(N, H)
        return "first"

    b = ds[-3]
    I, J, Ip, Jp = registers(ds[:-3])
    s = prod(ds[:-3])
    K, P, M = Q(K0, H), Q(2*X*Y, H), Q(2*U*V, H)
    F = K-M
    T, R, g = e*P, Q(r, H), x-t
    y, u = T/t, g+1
    S = R+t*(R-y)
    W = K*S-u
    P0 = Q(2*(I+J)*(Ip+Jp), s)
    E = Q(2*I*Ip, s)
    d, v = K.denominator, (K+T).denominator
    assert H == b*s and P*M == K*K-1
    assert F == Q((I+J)*Ip+(Ip+Jp)*I, s) > 2*s
    assert P == K+F+E/b and M == b*P0 and P0 <= 2*F
    assert (2*b+1)*F >= K > 2*b*s and K*R > 2
    assert R == K-g*y and R*R-1 == x*y*(y-R)
    assert (K+T-R)**2 == x*((K+T)*R-1)
    assert R/y > 1-Q(1,x) and t > u*e and x >= u*(e+1)
    assert K*(R-y)+S*y == 1 and S == u*K-M*t/e
    assert (K-S)**2-g*g == x*W and S > 0
    assert W == (K*K-1)*(1-R/y) and e == (K-F)*t/(u*K-S)
    assert s % d == H % v == 0
    assert (d*S).denominator == (v*R).denominator == 1
    Z, sig = K+T, (-1)**n
    ratio = Q(A*(A+2*B), C*(C+2*D))
    assert ratio == Q(X*X,Y*Y)*(Z+sig)*(Z+sig+2*y)/((Z-sig)*(Z-sig+2*y))
    hits = [m for m in range(1, a+1) if (ratio*m*m).denominator == 1]
    assert not hits, (ds, x, hits)
    if R == 1:
        assert y == 1 and d == 1 and T == t
        assert ratio == Q(X*X,Y*Y)*Q(x+4,x)**sig
        assert 0 < abs(ratio*Y*Y-X*X) <= Q(4*X*X, x)
        label = "first"
    else:
        assert t == (K*K-1)*(1-S*S)/W+K*S-1
        label = "second" if R == x+1 else "other"
        if R > 1:
            assert S < K/x+u/K and S < P0+F+1
            assert u < 2*s*(P0+F) or 0 < W < 2*s*(P0+F)
            assert e+1 < d*d*(d*K-1)
        else:
            assert e < d*v
            assert y == (K*R-1)/(K-S) > R/2
            assert T == (S-R)*(K*R-1)/(1-S*R) < K/(1-S*R)
            j, w, kap, Bs, f = map(int, (s*S, b*s*R, s*K, s*P0, s*F))
            c = s*s*b-j*w
            assert 0 < c < s*s
            D0, Z0 = kap*w-b*s*s, s*s*f*f-(Bs*w-s*s)**2
            assert g*D0 == (b*kap-w)*(kap-j)
            assert not c**3*Z0 % D0
            assert e*w*c*(kap*kap-s*s) == Bs*(s*s*b*b-b*c-w*w)*D0
            if Z0:
                assert j*Bs < 2*s*s*c**3*(s*s*f*f+Bs*Bs)
                if b >= 2:
                    assert abs(W) < 4*S*(P0+F)
            else:
                assert w == s*(F+1)/P0 and c != 4*s*w*F/(F*F-1)
    if d == F.denominator == 1 and v <= e and K+1 <= 2*(e+1)**2:
        assert R == y == 1 or (R == x+1 and y == x+2)
        if R != 1:
            Bp = (x+2)*S-K
            assert K*Bp == S*S+u*t+g and (S-Bp)**2-g*g == x*(S*Bp-u)
            assert S == u and Bp == 1 and K+1 == u*(x+2) > 4*(e+1)
    if n == 4:
        assert K == 2*(a+1)*(b+1)-1 and F == 2*a+1 and not b % v
        Vs = (b+1)*e+b
        if R == 1:
            assert ratio == Q(X*(X*Vs+2*b), a*a*(b+1)**2*Vs)
        else:
            assert 2*X*Vs == b*x*(x+3) and t*b*(x+2) == 2*e*X*(b+1)
            assert ds+(x,) in ((8,8,15,50,52), (33,33,34,280,287))
    if n == 5:
        l = ds[1]
        assert (d == 1) == (2*a*b % l == 0)
        if d == 1 and K+1 <= 2*(e+1)**2 and a*a*(K+1) < (l+1)**2*(e+1):
            assert R == 1 or all((m*u) % (l+1) for m in range(1, a+1))
        if R == 1:
            assert ratio == Q((e*X+U)*X**2, Y*(X*(e*Y+V)+H))
        if R == x+1:
            assert ratio == Q(X*X,Y*Y)*Q(x*(x+4),(x+2)**2)
            assert K+1 == Q(2*X*V,H) == u*(x+2)
    assert R >= 1, (ds, x, R)  # Observation confined to these boxes.
    return label


def box(n, cap, last):
    counts = Counter()
    for ds in combinations_with_replacement(range(1, cap+1), n-1):
        A, B, C, D = registers(ds)
        num = 2*(A+B)*(C+D)
        slope = (A+B)*C+(C+D)*A
        base = 2*A*C
        counts["tested"] += last-ds[-1]+1
        for t in range(ds[-1], last+1):
            x, rem = divmod(num*t*t, slope*t+base)
            if rem or x <= t:
                continue
            label = check(ds+(t,), x)
            counts[label] += 1
            if x % 2 == 0 and (A+B-C-D)*t > 2*C:
                counts["even_gap"] += 1
    print(n, cap, last, dict(counts), flush=True)


if __name__ == "__main__":
    for n, cap in [(3,30), (4,36), (5,22), (6,12), (7,8), (8,6)]:
        box(n, cap, 500)
    assert check((8,8,15,50),52) == check((33,33,34,280),287) == "second"
    A, B, C, D = registers((8,8,15,50))
    assert A-C == 6400 and 2*D == 2160 and Q(A*(A+2*B),C*(C+2*D)) == Q(225,182)
    Nr, Kr, t, x = 2*80*9*15//8, 161, 50, 52
    pp, qp = t//gcd(t,Nr), Nr//gcd(t,Nr)
    zp, rp = x//(pp*pp), Nr+Kr-x*qp//pp
    assert (Nr,pp,qp,zp,rp) == (2700,1,54,52,53)
    assert rp**2-1 == qp*zp*(qp-pp*rp) and (Kr-rp) % qp == 0
    assert qp+rp <= Kr and Nr < pp*rp**2
    for l in range(2,10001):
        K1 = 2*(2*l+1)*(l+2)+2
        assert K1 <= 2*(3*l+1)**2 and K1 < (l+1)**2*(3*l+1)
    for a in range(2,1001):
        for l in (2*a*a, 2*a*a+1, 3*a*a):
            e = (a+1)*(l+2)
            K1 = 2*((a+1)*l+a)*(l+2)+2
            assert K1 <= 2*(e+1)**2 and a*a*K1 < (l+1)**2*(e+1)
