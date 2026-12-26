"""Referee check: for every monotone prefix (d_0..d_{n-2}) in a box, enumerate ALL last digits t
(unbounded) with integer x = 2AC/(AD+BC+2BD) > t, via Lt+N | (L^2-H^2) N^2.
Independent register code; exact integers/Fractions only.
Usage: py -X utf8 alltail.py n cap
"""
import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd, prod
from collections import Counter
from sympy import factorint


def regs(ds):
    A, B, C, D = 1, 0, 0, 1
    for z in ds:
        A, B, C, D = (A + B) * z, A, (C + D) * z, C
    return A, B, C, D


def divisors_from(fac):
    ds = [1]
    for p, k in fac.items():
        ds = [d * p ** i for d in ds for i in range(k + 1)]
    return ds


def run(n, cap):
    cnt = Counter()
    for pre in combinations_with_replacement(range(1, cap + 1), n - 1):
        e = pre[-1]
        U, V0, V, W0 = regs(pre[:-1])
        X, Y = U + V0, V + W0
        H = prod(pre[:-1])
        K0 = X * V + Y * U
        N = 2 * X * Y * e
        L = N + K0
        fac = Counter()
        for f in (4, X, Y, X * e + U, Y * e + V, N, N):
            for p, k in factorint(f).items():
                fac[p] += k
        for dl in divisors_from(fac):
            if dl <= N or (dl - N) % L:
                continue
            t = (dl - N) // L
            if t < e:
                continue
            ds = pre + (t,)
            A, B, C, D = regs(ds)
            den = A * D + B * C + 2 * B * D
            if (2 * A * C) % den:
                continue
            x = 2 * A * C // den
            if x <= t:
                continue
            cnt['sol'] += 1
            # C1 normalisations
            K = Q(K0, H); T = e * Q(2 * X * Y, H); y = T / t
            g = x - t; u = g + 1
            R = K + T - x * y
            assert R > 0 and R * R - 1 == x * y * (y - R)
            if n >= 4:
                assert t > u * e, ('C3', ds, x)
                S = R + t * (R - y)
                assert S > 0
            Mq = Q(2 * U * V, H); F = K - Mq
            v = (K + T).denominator
            if n >= 4 and K.denominator == 1 and F.denominator == 1 and v <= e and K <= 2 * (e + 1) ** 2 - 1:
                cnt['C5hyp'] += 1
                assert (R == 1 and y == 1) or (R == x + 1 and y == x + 2), ('C5', ds, x)
            lab = 'R=1' if R == 1 else ('R=x+1' if R == x + 1 else ('R<1' if R < 1 else 'other>1'))
            cnt[lab] += 1
            if lab != 'R=1' and n == 4:
                print('n=4 nondist', ds, x, lab)
            if lab in ('R<1', 'other>1'):
                print('other', ds, x, lab, R)
            if n >= 4:
                num, dd = A * (A + 2 * B), C * (C + 2 * D)
                hits = [m for m in range(1, pre[0] + 1) if (m * m * num) % dd == 0]
                if hits:
                    cnt['radhit'] += 1
                    print('RADICAND HIT', ds, x, hits, 'even' if x % 2 == 0 else 'odd', C + 2 * D < A)
    print(n, cap, dict(cnt), flush=True)


if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]))
