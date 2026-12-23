"""Referee: independent enumeration to validate the author's generator and spacing test (C7, C8)."""
import sys
from itertools import combinations_with_replacement
from math import gcd, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import checks  # author's module (only generate() is compared)


def mat(I):
    x, y, P, Q = 1, 0, 1, 1
    for d in I:
        x, y, P, Q = d*x+y, d*x, d*P+Q, d*P
    return x, y, P, Q


def direct(n, cap, dmax):
    found = set()
    for pre in combinations_with_replacement(range(2, cap+1), n-1):
        for w in range(pre[-1], dmax+1):
            I = pre + (w,)
            X, Y, P, Q = mat(I)
            p = prod(I)
            H0 = P//gcd(P, p)
            for H in range(H0, I[0]+1, H0):
                found.add((I, H))
    return found


def spacing_ok(I, H, n):
    X, Y, P, Q = mat(I)
    p = prod(I)
    z = H*p//P
    # reduced denominator of H X / P
    g = gcd(H*X, P)
    N0, h = H*X//g, P//g
    S0 = I[-1]*P + Q
    viol = 0
    tuples = 0
    cands = [(B, 1) for B in range(H, I[0]+1)]
    f = H - z
    v = 2
    while v*H*H < I[0]**2 and v*f*f < n*n:
        cands.append((0, v)); v += 1
    for B, v in cands:
        tuples += 1
        N = N0 + B*H*h
        m = h*h
        res = (-v*N*N) % m
        if res == 0:
            res = m
        if res*S0 <= 2*v*z*N*h:
            viol += 1
    return tuples, viol


if __name__ == "__main__":
    n, cap, dmax = map(int, sys.argv[1:4])
    mine = direct(n, cap, dmax)
    theirs = {(I, H) for I, H, z in checks.generate(n, cap) if I[-1] <= dmax}
    print("n", n, "cap", cap, "dmax", dmax, "direct", len(mine), "author", len(theirs),
          "equal", mine == theirs, flush=True)
    tot = vio = 0
    for I, H in mine:
        t, v = spacing_ok(I, H, n)
        tot += t; vio += v
    print("independent spacing: tuples", tot, "violations", vio)
    # C8 examples
    I = (9, 9, 10); H = B = 8
    X, Y, P, Q = mat(I); z = H*prod(I)//P
    from fractions import Fraction as Fr
    lam = Fr(H*(B*P+X), P); N, h = lam.numerator, lam.denominator
    r = (-N*N) % (h*h)
    print("C8 n=3:", "z", z, "N", N, "h", h, "lift", r, r*(I[-1]*P+Q), 2*z*N*h)
    I = (6, 15, 28, 37, 51); H, B = 4, 5
    X, Y, P, Q = mat(I); z = Fr(H*prod(I), P)
    lam = Fr(H*(B*P+X), P); N, h = lam.numerator, lam.denominator
    print("C8 n=5:", (X, Y, P, Q), "z", z, "N0", N - H*B*h, "h", h,
          "D mod h", (-(N - H*B*h)**2) % h, "size bound", 2*z*N*h/(I[-1]*P+Q))
