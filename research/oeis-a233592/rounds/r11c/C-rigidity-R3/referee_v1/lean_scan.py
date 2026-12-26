"""Literal re-implementation of the Lean scan T (Nat.findGreatest, Int ediv) to test C1's reading.
py -X utf8 lean_scan.py"""
from math import isqrt


def ediv(a, b):  # Lean Int.ediv (b>0 here)
    return a // b if b > 0 else -((a) // (-b))


def scan(k, q, m0):
    N = (q - m0) * (q + m0 + 11)
    P = (1, 0, -k)
    S = set()
    for _ in range(N):
        A, B, C = P
        mm = 0
        for t in range(q, -1, -1):
            if A * t * t + B * t + C <= 0:
                mm = t
                break
        if A * (q + 1) ** 2 + B * (q + 1) + C <= 0:
            continue
        cdiv = ediv(mm * C, mm) if mm != 0 else 0
        P = (-(mm * (mm * A) + mm * B + cdiv), -(2 * mm * (mm * A) + mm * B), -mm * (mm * A))
        if mm < q:
            S ^= {mm}
    A, B, C = P
    return (B + q * A == 0 and C + q * A == 0), S


ok = 0
for m in range(2, 7):
    for g in range(1, 2 * m + 1):
        k = m * m + g
        if (2 * m * m) % g:
            continue
        b1 = 2 * m * m // g
        qt = 2 * b1
        if qt < 4:
            continue
        for q in range(max(4, qt - 2), qt + 3):
            hit, S = scan(k, q, m)
            exp_hit = (q == qt)
            assert hit == exp_hit, (k, q, hit)
            if hit:
                # odd set of pre-tail digits b0=m, b1 (b1<q) -> {m,b1} unless m==b1
                exp = {m} ^ {b1}
                assert S == exp, (k, q, S, exp)
                ok += 1
print("literal scan agrees with orbit reading on", ok, "good-case hits; non-tail q never satisfy terminal eqs")
