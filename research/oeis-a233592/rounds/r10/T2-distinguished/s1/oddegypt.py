"""Odd-length (L=7) distinguished Egyptian enumeration for fixed (u,f).

Inner word I=(c,d,e,b,w), strictly increasing, c > H sqrt(u), with
    H/z = P(I)/T(I),  z = H - f      (NB19 C1 / r08-test1 C3, odd L)
Then apply the r08-test1 C3 local tests (adjacent content and vertex tests).
Usage: py -X utf8 oddegypt.py u f HMAX [HMIN]
"""
from fractions import Fraction as Fr
from math import gcd, isqrt
from sys import argv
from sympy import factorint


def R(ws):
    Rp, Rc = Fr(1), Fr(1)
    for i, d in enumerate(ws):
        if i == 0:
            Rp, Rc = Rc, Rc + Fr(1, d)
        else:
            Rp, Rc = Rc, Rc + Rp / d
    return Rc


def P(ws):
    x, y = 1, 0
    for d in reversed(ws):
        x, y = d * x + d * y, x
    return x + y


def mergef(*ns):
    F = {}
    for n in ns:
        for p, e in factorint(n).items():
            F[p] = F.get(p, 0) + e
    return F


def divs_from(F):
    ds = [1]
    for p, e in F.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def local_ok(I, z):
    n = len(I)
    D = [1] + list(I) + [1]
    for v in range(1, n + 1):
        if z % gcd(D[v], D[v - 1] * D[v + 1]):
            return False
        left = I[:max(v - 2, 0)]
        right = I[v + 1:]
        if (z * P(left) * P(right)) % D[v]:
            return False
    return True


def egypt(u, f, H):
    z = H - f
    if z <= 0:
        return []
    Tt = Fr(H, z)
    cmin = isqrt(u * H * H) + 1
    sols = []
    c = cmin
    while R([c + i for i in range(5)]) >= Tt:
        if R([c]) < Tt:
            d = c + 1
            while R([c] + [d + i for i in range(4)]) >= Tt:
                if R([c, d]) < Tt:
                    e = d + 1
                    while R([c, d] + [e + i for i in range(3)]) >= Tt:
                        R3 = R([c, d, e])
                        if R3 < Tt:
                            al, be = R([c, d]), R3
                            r = Tt - R3
                            rn, rd = r.numerator, r.denominator
                            an, ad = al.numerator, al.denominator
                            bn, bd = be.numerator, be.denominator
                            Nn = rd * rd * an * bn
                            for X4 in divs_from(mergef(rd, rd, an, bn)):
                                num = X4 + an * rd
                                if num % (rn * ad):
                                    continue
                                b = num // (rn * ad)
                                if b <= e:
                                    continue
                                num5 = Nn // X4 + bn * rd
                                if num5 % (rn * bd):
                                    continue
                                w = num5 // (rn * bd)
                                if w <= b:
                                    continue
                                I = (c, d, e, b, w)
                                assert R(I) == Tt
                                sols.append(I)
                        e += 1
                d += 1
        c += 1
    return sols


if __name__ == '__main__':
    u, f, hmax = int(argv[1]), int(argv[2]), int(argv[3])
    hmin = int(argv[4]) if len(argv) > 4 else f + 1
    tot = surv = 0
    S = []
    for H in range(hmin, hmax + 1):
        sols = egypt(u, f, H)
        tot += len(sols)
        for I in sols:
            if local_ok(I, H - f):
                surv += 1
                S.append((H, I))
    print('u', u, 'f', f, 'H<=', hmax, 'egyptian', tot, 'local survivors', surv, S[:20])
