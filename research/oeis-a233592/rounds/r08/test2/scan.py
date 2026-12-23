"""Exact adjacent-height test. Run in this directory with python -B scan.py."""
import sys
from math import gcd, isqrt, lcm
from fractions import Fraction


def dense(limit):
    yield from range(2, limit+1)


def fields(limit):
    for k in (2, 3, 5, 6, 7, 10, 11, 13, 15, 17, 21, 29, 33, 247, 857):
        for j in range(1, limit+1):
            yield k*j*j


def edges(limit):
    for a in range(17, limit+1):
        for gap in (3, 4, 5, 6, 7, 8, 9, 13, 16, 2*a-1, 2*a-2, 2*a-3,
                    2*a-4, a+1, a-1):
            yield a*a+gap


def scan(mode, limit, depth):
    best, equal, hits, total, n, exceptions = {}, {}, {}, 0, 0, 0
    for k in globals()[mode](limit):
        a = isqrt(k)
        if k == a*a or 2*a*a % (k-a*a) == 0:
            continue
        n += 1
        A, B, C, D, P = a, a, 1, 0, a
        e = 1
        for i in range(1, depth+1):
            N = abs(A*A - k*C*C)
            if i >= 3:
                d = N // gcd(N, 4*A*A)
            if i >= 4:
                h = P // gcd(P, A*D+B*C)
                L = lcm(d, e)
                total += 1
                if d == e:
                    equal[i] = equal.get(i, 0) + 1
                if h % L == 0:
                    assert d == e
                    hits[i] = hits.get(i, 0) + 1
                if L <= h:
                    exceptions += 1
                    if exceptions <= 12:
                        print('failure', i, k, d, e, h, flush=True)
                if i not in best or L*best[i][1] < h*best[i][0]:
                    best[i] = (L, h, k, d, e)
            if i >= 3:
                e = d
            if i == depth:
                break
            b = (abs(A*B-k*C*D)+isqrt(k*P*P))//N
            A, B, C, D, P = A*b+B, A*b, C*b+D, C*b, P*b
    print(mode, limit, depth, 'starts', n, 'checked', total, 'equal', equal,
          'unit', hits, 'failures', exceptions)
    for i, (L, h, k, d, e) in best.items():
        print(i, k, Fraction(L, h), d, e, h)


if __name__ == '__main__':
    scan(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
