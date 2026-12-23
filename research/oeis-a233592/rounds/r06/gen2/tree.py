# backward tree from alpha_q; find rho=2 nodes (candidate x_1) at depth>=2
from fractions import Fraction as F
from math import isqrt, gcd, sqrt
import sys

def sqfree_split(n):
    c = 1; u = n; p = 2
    while p * p <= u:
        while u % (p * p) == 0:
            u //= p * p; c *= p
        p += 1
    return c, u

def run(Q, DEPTH):
    out = []
    for q in range(1, Q + 1):
        D = q * q + 4 * q
        c0, u0 = sqfree_split(D)
        Sf = sqrt(D)
        # node: (u, v, digit_of_node, depth, digits list)
        stack = [(F(q, 2), F(1, 2), q, 0, ())]
        while stack:
            u, v, dig, d, digs = stack.pop()
            x = float(u) + float(v) * Sf
            if d >= DEPTH:
                continue
            top = dig - 1 if d == 0 else dig
            for b in range(1, min(top, int(x - 1e-12)) + 1):
                if b >= x:
                    break
                n = u * u - v * v * D
                iu, iv = u / n, -v / n
                nu_, nv_ = b * (1 + iu), b * iv
                xn = float(nu_) + float(nv_) * Sf
                yn = -(float(nu_) - float(nv_) * Sf)
                N_ = nu_ * nu_ - nv_ * nv_ * D
                tau, nu = 2 * nu_, -N_
                ndigs = (b,) + digs
                if tau == 2 * nu and d + 1 >= 1:
                    # candidate x_1; R = S x/(1+x)
                    # x/(1+x) = x(1+x')/N(1+x)
                    den = (1 + nu_) ** 2 - nv_ ** 2 * D
                    # x(1+x') = (nu_+nv_S)(1+nu_-nv_S)
                    ru = nu_ * (1 + nu_) - nv_ * nv_ * D
                    rv = nv_ * (1 + nu_) - nu_ * nv_
                    # S*(ru+rv S)/den = rv D/den + ru S/den ; need ru==0
                    R = (rv * D / den) if ru == 0 else None
                    out.append((q, d + 1, ndigs, xn, yn, R, c0, u0))
                if 0.5 < yn < 1:
                    stack.append((nu_, nv_, b, d + 1, ndigs))
    return out

if __name__ == '__main__':
    Q = int(sys.argv[1]); DEP = int(sys.argv[2])
    res = run(Q, DEP)
    for r in res:
        q, d, digs, xn, yn, R, c0, u0 = r
        if d < 2:
            continue
        p, rr = R.numerator, R.denominator
        G = gcd(p, c0)
        print(q, d, digs, round(xn, 3), round(yn, 3), 'R=', R, 'c=', c0, 'u=', u0, 'G=', G, 'r=', rr, 'need G>~2r', G > 2 * rr)
