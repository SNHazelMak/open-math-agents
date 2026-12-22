from math import gcd


def S(k, r):
    return sum(s * (k + 1 - s) for s in range(r))


def phase(k):
    gaps = []
    for r in range(1, k):
        gaps += [k + 1 - r] * r
    gaps += [1]
    points = [0]
    for g in gaps:
        points.append(points[-1] + g)
    return gaps, points


def canonical_row(index):
    if index == 0:
        return 0, 0
    r = 1
    while index > r * (r + 1) // 2:
        r += 1
    return r, index - r * (r - 1) // 2


def maximal_ap(points, start, finish):
    d = points[finish] - points[start]
    index = {x: i for i, x in enumerate(points)}
    prefix = []
    x = points[start] - d
    while x in index:
        prefix.insert(0, index[x])
        x -= d
    return tuple(prefix + [start, finish]), d


def check(k):
    gaps, points = phase(k)
    assert gaps == sorted(gaps, reverse=True)
    for r in range(1, k):
        assert S(k, r + 1) == S(k, r) + r * (k + 1 - r)
        assert gcd(k + 1 - r, k - r) == 1
    for n, x in enumerate(points):
        r, s = canonical_row(n)
        expected = 0 if n == 0 else (
            S(k, k) + 1 if r == k else S(k, r) + s * (k + 1 - r)
        )
        assert x == expected

    for n in range(1, len(points)):
        r, s = canonical_row(n)
        bound = max(r - 1, s)
        best = 0
        for old in range(n):
            ap, d = maximal_ap(points, old, n)
            assert len(ap) >= 2 and d > 0
            counts = tuple(ap[i + 1] - ap[i] for i in range(len(ap) - 1))
            assert all(counts[i] <= counts[i + 1]
                       for i in range(len(counts) - 1))
            for i in range(len(counts) - 1):
                if counts[i] == counts[i + 1]:
                    q = counts[i]
                    start = ap[i]
                    assert all(gaps[start + u] == gaps[start]
                               for u in range(2 * q))
                    assert d == q * gaps[start]
            best = max(best, len(ap) - 1)
        assert best <= bound, (k, n, r, s, bound, best)

    # Check H3 by exhausting all endpoints and common differences represented
    # by two phase points. This also covers j = k and the isolated final point.
    for j in range(2, k + 1):
        bound_index = (j * (j - 1) // 2 + 1 if j == k
                       else j * (j - 1) // 2 + (j - 1))
        bound_value = S(k, j) + (j - 1) * (k + 1 - j)
        assert points[bound_index] <= bound_value
        for end in range(1, bound_index + 1):
            r, s = canonical_row(end)
            assert max(r - 1, s) < j


for k in range(2, 41):
    check(k)
print("all claims checked for k = 2,...,40")
