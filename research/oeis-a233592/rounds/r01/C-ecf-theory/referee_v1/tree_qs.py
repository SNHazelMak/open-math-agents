"""Independent referee enumeration of the backward Blazys tree of alpha_q.

Numbers are represented exactly as X + Y*S, S = sqrt(q(q+4)), X, Y Fractions.
Preimage of y under digit U is x = U + U/y. A preimage is legal iff floor(x) = U
(computed exactly), so that the forward map really sends x to y; reducedness is
then automatic, but is also checked. No form calculus is used.

Usage: py -X utf8 tree_qs.py QMAX DMAX
Prints: number of rho=2 nodes at distance >= 2, those with A^2 <= 4C, embeddable ones,
min A^2/(4C), and checks of the 'floor bound implied by conjugate bound' remark (C1.7).
"""
import sys
from fractions import Fraction as F
from math import gcd, isqrt


def cmp_int(X, Y, D, n):
    # sign of X + Y sqrt(D) - n
    u = X - n
    # sign of u + Y s
    if Y == 0:
        return (u > 0) - (u < 0)
    if u >= 0 and Y > 0:
        return 1
    if u <= 0 and Y < 0:
        return -1
    # opposite signs
    v = u * u - Y * Y * D
    if Y > 0:  # u<0
        return 1 if v < 0 else -1
    else:  # u>0, Y<0
        return 1 if v > 0 else -1


def floor_qs(X, Y, D):
    approx = X + Y * isqrt(D)  # rough
    n = int(approx) - 3
    while cmp_int(X, Y, D, n + 1) >= 0:
        n += 1
    while cmp_int(X, Y, D, n) < 0:
        n -= 1
    return n


def inv(X, Y, D):
    N = X * X - Y * Y * D
    return X / N, -Y / N


def run(qmax, dmax):
    deep = []
    floor_viol = []  # (q, depth, y, U) with conj bound satisfied but floor fails
    for q in range(1, qmax + 1):
        D = q * (q + 4)
        root = (F(q, 2), F(1, 2))
        stack = [(0, root)]
        while stack:
            depth, (X, Y) = stack.pop()
            tau = 2 * X
            nu = -(X * X - Y * Y * D)
            if depth >= 2 and tau / nu == 2:
                A = (tau.denominator * nu.denominator) // gcd(tau.denominator, nu.denominator)
                C = A * nu
                assert C.denominator == 1
                C = int(C)
                assert A * tau == 2 * C
                deep.append((q, depth, A, C))
            if depth >= dmax:
                continue
            w = floor_qs(X, Y, D)
            iX, iY = inv(X, Y, D)
            # conjugate of y: X - Y S ; s = -(X - Y S)
            U = 0
            while True:
                U += 1
                xX, xY = U + U * iX, U * iY
                # conjugate bound U < -y'/(1+y') <=> x' > -1 (and x'<0); monotone in U
                cX, cY = xX, -xY
                conj_ok = cmp_int(cX, cY, D, -1) > 0 and cmp_int(cX, cY, D, 0) < 0
                if U > w and not conj_ok:
                    break
                fl = floor_qs(xX, xY, D)
                if conj_ok and fl != U:
                    floor_viol.append((q, depth, U, w))
                if fl != U or not conj_ok:
                    continue
                if depth == 0 and U == q:
                    continue  # alpha itself
                assert cmp_int(xX, xY, D, 1) > 0
                stack.append((depth + 1, (xX, xY)))
    print("rho=2 nodes at distance>=2:", len(deep))
    from collections import Counter
    print("by distance:", sorted(Counter(d for _, d, _, _ in deep).items()))
    small = [r for r in deep if r[2] ** 2 <= 4 * r[3]]
    print("A^2<=4C:", small)
    emb = []
    for (q, d, A, C) in deep:
        for a in range(1, (2 * C) // A + 1):
            if (a * a) % C == 0:
                emb.append((q, d, A, C, a))
    print("embeddable:", emb)
    rat = sorted((F(A * A, 4 * C), q, d, A, C) for q, d, A, C in deep)
    print("smallest A^2/4C:", [(float(r[0]),) + r[1:] for r in rat[:4]])
    print("conj-bound-ok but floor-wrong cases:", len(floor_viol), floor_viol[:10])


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]))
