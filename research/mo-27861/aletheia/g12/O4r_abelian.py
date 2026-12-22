"""Abelian 2-groups with |Aut| = 256, via Hillar-Rhea Theorem 4.1.

Exponents e1 <= ... <= en. With 1-based indices,
d_k = max{l : e_l = e_k}, c_k = min{l : e_l = e_k},
|Aut| = prod_k (p^{d_k} - p^{k-1}) * prod_j (p^{e_j})^{n-d_j} * prod_i (p^{e_i-1})^{n-c_i+1}.
"""
from math import gcd


def aut_order(exponents, p=2):
    e = sorted(exponents)
    n = len(e)
    if n == 0:
        return 1
    d = [0] * (n + 1)
    c = [0] * (n + 1)
    for k in range(1, n + 1):
        eq = [l for l in range(1, n + 1) if e[l - 1] == e[k - 1]]
        d[k] = max(eq)
        c[k] = min(eq)
    r = 1
    for k in range(1, n + 1):
        r *= p ** d[k] - p ** (k - 1)
    for j in range(1, n + 1):
        r *= (p ** e[j - 1]) ** (n - d[j])
    for i in range(1, n + 1):
        r *= (p ** (e[i - 1] - 1)) ** (n - c[i] + 1)
    return r


def partitions(max_exp_sum, max_len):
    def rec(remain, max_e, length, acc):
        if length == max_len or remain == 0:
            if remain == 0 and acc:
                yield list(acc)
            return
        for e in range(1, min(max_e, remain) + 1):
            acc.append(e)
            yield from rec(remain - e, e, length + 1, acc)
            acc.pop()
    # generate non-increasing, then the formula sorts
    for total in range(1, max_exp_sum + 1):
        yield from rec(total, total, 0, [])


checks = {
    (1,): 1,
    (2,): 2,
    (3,): 4,
    (4,): 8,
    (1, 1): 6,
    (1, 1, 1): 168,
    (1, 2): 8,
    (2, 2): 96,
    (1, 1, 2): 192,
    (1, 3): 16,
}
bad = []
for exp, expect in checks.items():
    got = aut_order(exp)
    if got != expect:
        bad.append((exp, expect, got))
print("formula mismatches", bad)

hits = []
# |Aut| grows at least like |GL(r,2)| for rank r, and |GL(8,2)| >> 256.
# Rank >= 8 is impossible. Exponent sum (log2 |A|) is bounded because
# |Aut(C_{2^a})| = 2^{a-2} for a >= 2, and extra factors increase |Aut|.
for parts in partitions(40, 12):
    if len(parts) >= 8:
        continue
    val = aut_order(parts)
    if val == 256:
        hits.append((sorted(parts), 2 ** sum(parts)))
    elif val > 10**18:
        continue

print("abelian 2-groups with |Aut|=256:", hits)
print("count", len(hits))
