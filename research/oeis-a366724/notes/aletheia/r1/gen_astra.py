"""Numerical sanity checks for gen_astra.md. No part of the proof depends on this."""

from collections import Counter
from sys import argv


def T(r):
    return r * (r - 1) // 2


def rows(k, stats):
    S = [sum(v * (k + 1 - v) for v in range(r)) for r in range(k + 2)]
    gaps = [k + 1 - r for r in range(1, k + 1) for _ in range(r)]
    P = [0]
    for gap in gaps:
        P.append(P[-1] + gap)
    phi = 0
    for r in range(1, k + 1):
        for b in range(T(r) + 1, T(r + 1) + 1):
            phi += r
            assert P[b] == (k + 1) * b - phi
    assert all(a >= b > 0 for a, b in zip(gaps, gaps[1:]))
    assert all(a < b for a, b in zip(P, P[1:]))
    N = T(k) + 1
    Q = {0, S[k] + 1} | {
        S[r] + (s + 1) * (k + 1 - r) for r in range(1, k) for s in range(r)
    }
    assert sorted(Q) == P[: N + 1]
    for r in range(1, k + 1):
        G = k + 1 - r
        assert T(r + 1) == T(r) + r
        assert 2 * T(r) == r * (r - 1)
        assert S[r + 1] == S[r] + r * G
        assert P[T(r) : T(r + 1) + 1] == [S[r] + u * G for u in range(r + 1)]
        assert {x for x in Q if S[r] <= x <= S[r + 1]} == {
            S[r] + u * G for u in range(r + 1 if r < k else 2)
        }
        stats["rows"] += 1
    for j in range(2, k + 1):
        B = S[j] + (j - 1) * (k + 1 - j)
        M = T(j) + j - 1
        assert P[M] == B and T(j + 1) == M + 1
        assert [x for x in sorted(Q) if x <= B] == P[: min(M, N) + 1]
        assert (M <= N if j < k else N <= M)
        assert (S[k] + 1 <= B) == (j == k)
        stats["prefixes"] += 1
    return S, P[: N + 1]


def arithmetic(k, S, P, stats):
    Q = set(P)
    for r in range(2, k):
        G = k + 1 - r
        for n in range(1, r // 2 + 1):
            d = n * G
            if n + 2 <= G:
                assert r + 1 < k
                assert S[r] - S[r - 1] > d and S[r + 2] - S[r + 1] > d
                for b in range(1, n + 1):
                    assert b * G % (G + 1) == G + 1 - b
                    assert b * G % (G - 1) == b
                for u in range(r + 1):
                    x = S[r] + u * G
                    for y in (x - d, x + d):
                        assert y not in Q or S[r] <= y <= S[r + 1]
                    stats["trap points"] += 1
                continue
            for j in range(r, k + 1):
                h = j - r
                H = G - h
                B = S[j] + (j - 1) * H
                U = min(B, S[k] + 1)
                budget = (j + 1 - n) * d
                assert S[r] + budget > U
                if h == 0:
                    assert budget == ((n - 1) * (r - n) + r) * G
                    assert U - S[r] <= (r - 1) * G < r * G <= budget
                elif h == 1 and n == 1:
                    assert G == 2 and j == k
                    assert U - S[r] == 2 * r + 1 < budget
                elif h == 1:
                    assert budget == ((n - 2) * (r - n) + 2 * r) * G
                    assert B - S[r] == r * G + r * (G - 1) < 2 * r * G <= budget
                else:
                    assert 2 <= h < G <= n + 1 and n >= 2
                    D = sum(G - q for q in range(h + 1))
                    W = sum((r + q) * (G - q) for q in range(h + 1))
                    assert B - S[r] + H == W == S[j + 1] - S[r]
                    assert W + h * G <= j * D
                    assert 2 * D <= G * (G + 1) <= G * (n + 2)
                    assert 2 * (budget + h * G) == (
                        j * (n + 2) + (r - 2 * n) * (n - 2) + n * (h - 2)
                    ) * G
                    assert W <= budget
                stats["suffix h=" + str(min(h, 2)) + ("+" if h >= 2 else "")] += 1


def progressions(k, S, P, stats):
    index = {p: b for b, p in enumerate(P)}
    gaps = [v - u for u, v in zip(P, P[1:])]
    labels = [(0, 0)] + [
        (r, s) for r in range(1, k) for s in range(1, r + 1)
    ] + [(k, 1)]
    assert len(labels) == len(P)
    for b0, x0 in enumerate(P):
        for b1 in range(b0 + 1, len(P)):
            d = P[b1] - x0
            assert d > 0 and P[b1] - d == x0
            stats["pairs"] += 1
            end = P[b1] + d
            if end not in index:
                continue
            bs = [b0, b1]
            first = None
            while end in index:
                bs.append(index[end])
                j = len(bs) - 1
                b, c, e = bs[-3:]
                left, right = c - b, e - c
                assert 0 < left <= right and d >= left * gaps[c - 1]
                assert gaps[c - 1] >= gaps[c] and right * gaps[c] >= d
                if left == right:
                    n = left
                    r, s = labels[c]
                    G = k + 1 - r
                    assert gaps[b:e] == [G] * (2 * n) and d == n * G
                    assert r < k and T(r) <= b < e <= T(r + 1) and 2 * n <= r
                    if first is None:
                        a = j - 2
                        assert all(bs[i + 1] - bs[i] >= i + 1 for i in range(a + 1))
                        assert a + 1 <= n and S[r] <= P[bs[a]]
                        first = a, r, n, G
                        stats["first repeats"] += 1
                if first is None:
                    assert right >= j and bs[j] >= b0 + T(j + 1)
                    stats["strict APs"] += 1
                else:
                    a, r, n, G = first
                    assert P[bs[a]] + (j - a) * d == end
                    if n + 2 <= G:
                        assert all(T(r) <= t <= T(r + 1) for t in bs)
                        assert j <= r and (j != r or bs[-1] == T(r + 1))
                        stats["trapped APs"] += 1
                    else:
                        if r <= j <= k:
                            assert end >= S[r] + (j + 1 - n) * d
                        stats["other repeated APs"] += 1
                assert j * d <= end and end - j * d == x0
                assert all(end - i * d == P[bs[j - i]] for i in range(j + 1))
                R, s = labels[bs[j]]
                assert j <= max(R - 1, s)
                assert j <= k and end > S[j] + (j - 1) * (k + 1 - j)
                stats["APs with >=2 steps"] += 1
                end += d


if __name__ == "__main__":
    upper = int(argv[1]) if len(argv) > 1 else 40
    counts = Counter()
    for k in range(1, upper + 1):  # k = 0, 1 have no admissible j
        S, P = rows(k, counts)
        arithmetic(k, S, P, counts)
        progressions(k, S, P, counts)
    print("Checked k <=", upper, dict(counts))
