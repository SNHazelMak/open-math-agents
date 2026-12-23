"""Exact verification of the algebraic claims C1-C2, C4, C6 on all rational terminal words in a box.
Usage: python verify.py L cap
"""
import sys
from math import gcd, prod
from fractions import Fraction as Fr
from multiprocessing import Pool
from fold import tails, mat
import sympy


def strip(n, M):
    g = gcd(n, M)
    while g > 1:
        n //= g
        g = gcd(n, M)
    return n


def check(prefix, t, r):
    q = r['q']
    A, B, C, D, F, G = (r[k] for k in 'ABCDFG')
    I, J, R, T, X, Y, U, V = (r[k] for k in 'IJRTXYUV')
    P = prod(prefix)
    E = A * D + B * C
    W = t * E + 2 * B * D
    # C1
    assert F * G == t * t * A * C + 2 * W and (q + 4) * W == 2 * F * G and q * W == 2 * t * t * A * C
    assert abs(A * G - C * F) == 2 * P
    A2, B2, C2, D2 = mat(prefix[1:])
    b1 = prefix[0]
    assert (A, B, C, D) == (b1 * C2, b1 * D2, b1 * C2 + A2, b1 * D2 + B2)
    F2, G2 = t * A2 + 2 * B2, t * C2 + 2 * D2
    assert F == b1 * G2 and G == b1 * G2 + F2
    assert (P // prefix[-1]) % I == 0 and (gcd(t, 2) * P) % J == 0
    assert (b1 * gcd(F2, G2)) % J == 0 and (b1 * gcd(A2, C2)) % I == 0
    # C2
    m = 2 * P // (I * J)
    assert abs(R * R * X * V - T * T * Y * U) == m and gcd(R, m) == 1 and gcd(T, m) == 1
    assert gcd(X * U, Y * V) == 1
    assert W % (R * T) == 0
    Wp = W // (R * T)
    assert q * Wp == 2 * t * t * I * I * X * Y and (q + 4) * Wp == 2 * J * J * U * V
    assert strip(Wp, 2 * P * t) == 1  # C6
    # C4
    b, d, f, g = A // I, C // I, F // J, G // J
    Rp, Tp = gcd(b, f), gcd(d, g)
    rho = Fr(U * V, X * Y)
    assert rho == Fr(f * g, b * d) == Fr(I * I * (q + 4) * t * t, J * J * q)
    assert X * U * Y * V == rho.numerator * rho.denominator * (Rp * Tp) ** 2
    Delta = gcd(A, C) * gcd(F, G) * gcd(A, F) * gcd(C, G)
    assert (2 * P) % max(1, int(sympy.prod(sympy.primefactors(Delta)))) == 0
    N, Dn = ((q + 4) * t * t) // gcd((q + 4) * t * t, q), q // gcd((q + 4) * t * t, q)
    assert strip(U * V, Delta) == strip(N, Delta) and strip(X * Y, Delta) == strip(Dn, Delta)
    for p in sympy.primefactors(X * Y * U * V):
        if Delta % p:
            assert (X * V) % p == 0 and (U * Y) % p != 0 or (U * Y) % p == 0 and (X * V) % p != 0


def work(args):
    L, cap, b1 = args
    cnt = 0

    def rec(prefix):
        nonlocal cnt
        if len(prefix) == L - 1:
            for t, r in tails(prefix):
                check(prefix, t, r)
                cnt += 1
            return
        for x in range(prefix[-1], cap + 1):
            rec(prefix + [x])

    rec([b1])
    return cnt


if __name__ == '__main__':
    L, cap = int(sys.argv[1]), int(sys.argv[2])
    with Pool(6) as pool:
        tot = sum(pool.map(work, [(L, cap, b) for b in range(1, cap + 1)], chunksize=1))
    print(f'L={L} cap={cap}: all C1/C2/C4/C6 assertions passed on {tot} rational terminal words')
