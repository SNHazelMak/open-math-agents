"""Probe global form invariants on Blazys orbits of sqrt(k)."""
from math import isqrt, gcd
from functools import reduce

def step(F):
    A, B, C = F
    disc = B * B + 4 * A * C
    r = isqrt(disc)
    if r * r != disc:
        raise ValueError("disc not square")
    # b = floor( (B+r)/(2A) )
    b = (B + r) // (2 * A)
    D = C + B * b - A * b * b
    M = 2 * A * b - B
    G = (D, b * M, A * b * b)
    e = reduce(gcd, (abs(G[0]), abs(G[1]), abs(G[2])))
    return b, (G[0] // e, G[1] // e, G[2] // e), e, disc

def sqfree_c(n):
    """n = c^2 * u, u squarefree, return c, u."""
    n = abs(n)
    c, u, p = 1, n, 2
    while p * p <= u:
        if u % p == 0:
            e = 0
            while u % p == 0:
                u //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
        if p == 3:
            pass
    # fix odd loop: the above increment is messy. rewrite below if needed.
    return c, u

def split_su(n):
    n = abs(n)
    c = 1
    u = 1
    p = 2
    m = n
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            c *= p ** (e // 2)
            if e % 2:
                u *= p
        p += 1 if p == 2 else 2
    if m > 1:
        # m is prime or 1
        u *= m
    return c, u

def isgood(k):
    a = isqrt(k)
    g = k - a * a
    return g > 0 and (2 * a * a) % g == 0

def analyze(K, steps):
    stats = dict(
        nongood=0,
        c_not_int=0,
        c_decrease=0,
        rho_below_1=0,
        rho_eq_1=0,
        e_gt_b=0,
        e_eq_b=0,
        disc_shrink=0,
        form_tailish=0,
    )
    examples = {k: [] for k in stats}
    min_rho = {}
    for k in range(2, K + 1):
        a = isqrt(k)
        if a * a == k:
            continue
        good = isgood(k)
        if good:
            continue
        stats["nongood"] += 1
        F = (1, 0, k)
        c_prev, u = split_su(4 * k)  # disc=4k = c^2 * u? wait split of disc
        # recompute properly each step from disc
        prev_c = None
        prev_u = None
        for i in range(steps):
            A, B, C = F
            disc = B * B + 4 * A * C
            c, u = split_su(disc)
            if prev_c is not None and c < prev_c:
                stats["c_decrease"] += 1
                if len(examples["c_decrease"]) < 8:
                    examples["c_decrease"].append((k, i, prev_c, c, b_prev))
            if B == C and A == 1 and i >= 1:
                stats["form_tailish"] += 1
                examples["form_tailish"].append((k, i, C))
            b, G, e, _ = step(F)
            if e > b:
                stats["e_gt_b"] += 1
                if len(examples["e_gt_b"]) < 6:
                    examples["e_gt_b"].append((k, i, b, e, F, G))
            if e == b:
                stats["e_eq_b"] += 1
            rho_num, rho_den = B, C
            g = gcd(abs(rho_num), abs(rho_den))
            rho_num //= g
            rho_den //= g
            # rho ? 1
            if rho_den > 0 and rho_num == rho_den and i >= 1:
                stats["rho_eq_1"] += 1
                examples["rho_eq_1"].append((k, i, F))
            if rho_den > 0 and rho_num < rho_den and i >= 2:
                stats["rho_below_1"] += 1
                if len(examples["rho_below_1"]) < 5:
                    examples["rho_below_1"].append((k, i, rho_num, rho_den))
            # next disc vs prediction
            F = G
            b_prev = b
            prev_c = c
            if b > 10**12 or A > 10**18:
                break
    print("K", K, "steps", steps)
    for key, val in stats.items():
        print(f"  {key}: {val}")
    for key, ex in examples.items():
        if ex:
            print("  ex", key, ex[:6])

if __name__ == "__main__":
    analyze(500, 25)
