"""Check every bad nonunit tail whose comparison denominator is bounded."""
from collections import Counter
from math import gcd, isqrt, prod
from sys import argv

from compare import candidates, fmpz


def check(q, u, j):
    k = j*j*u
    a = isqrt(k)
    g = k-a*a
    if 2*a*a % g == 0:
        return 0
    A, B, C = g, 2*a*a, a*a
    for i in range(1, 101):
        b = (B+isqrt(B*B+4*A*C))//(2*A)
        if i <= 3 and 2*b >= q-1:
            return i
        if b >= q:
            if b == q and B == C == q*A:
                raise AssertionError(('tail', q, k, i))
            return i
        if B == C == b*A:
            return -i
        A, B, C = C+b*(B-b*A), b*(2*A*b-B), b*b*A
        if i >= 6:
            z = gcd(A,B,C)
            A, B, C = A//z, B//z, C//z
    raise AssertionError(('unresolved', q, k))


if __name__ == '__main__':
    qs, stats = set(), Counter()
    for h in range(2, int(argv[1])+1):
        for q, _, _ in candidates(h):
            if q in qs:
                continue
            qs.add(q)
            c = prod(int(p)**(e//2) for p, e in fmpz(q*(q+4)).factor())
            step = c//gcd(c,q)
            if step == 1:
                continue
            stats['q'] += 1
            u = q*(q+4)//(c*c)
            for j in range(1, c):
                if j % step:
                    stats[check(q, u, j)] += 1
        if h % 25 == 0:
            print(h, len(qs), max(qs), sum(stats.values())-stats['q'], stats, flush=True)
