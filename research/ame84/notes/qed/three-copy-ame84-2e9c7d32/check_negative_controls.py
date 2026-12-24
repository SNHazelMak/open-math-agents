"""Exact finite-field checks of actual AME controls; no floating-point cuts."""

from itertools import combinations
from random import Random


def gf4_product(a, b):
    x = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return x ^ 0b111 if x & 4 else x


def rank(a, d):
    a = [r[:] for r in a]
    add = (lambda x, y: x ^ y) if d == 4 else (lambda x, y: (x + y) % d)
    mul = gf4_product if d == 4 else (lambda x, y: x * y % d)
    neg = (lambda x: x) if d == 4 else (lambda x: -x % d)
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[r] = a[r], a[p]
        inverse = next(x for x in range(1, d) if mul(a[r][j], x) == 1)
        for i in range(r + 1, len(a)):
            if a[i][j]:
                factor = neg(mul(a[i][j], inverse))
                a[i] = [add(x, mul(factor, y)) for x, y in zip(a[i], a[r])]
        r += 1
    return r


def linear_code(d, parity):
    k = len(parity)
    generator = [[int(i == j) for j in range(k)] + row for i, row in enumerate(parity)]
    cuts = list(combinations(range(2 * k), k))
    assert all(rank([[row[j] for j in cols] for row in generator], d) == k for cols in cuts)
    print(f"AME({2*k},{d}): checked {len(cuts)} full-rank projections of [I|B]; B = {parity}")


def graph_control():
    n, d = 8, 5
    cuts = [(s, tuple(j for j in range(n) if j not in s))
            for s in combinations(range(n), n // 2) if 0 in s]
    rng = Random(482305)
    for trial in range(1, 100001):
        a = [[0] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            a[i][j] = a[j][i] = rng.randrange(d)
        if all(rank([[a[i][j] for j in t] for i in s], d) == n // 2 for s, t in cuts):
            print(f"AME({n},{d}): checked {len(cuts)} full-rank graph cut matrices at trial {trial}; A = {a}")
            return
    raise AssertionError("no graph control found")


if __name__ == "__main__":
    linear_code(3, [[1, 1], [1, 2]])
    linear_code(4, [[1, 1, 1], [1, 2, 3], [1, 3, 2]])
    graph_control()
