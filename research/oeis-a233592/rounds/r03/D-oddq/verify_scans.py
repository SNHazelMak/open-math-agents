#!/usr/bin/env python3
"""Independent exact audit of the two generated candidate CSV files."""

import csv
import math
from fractions import Fraction

from candidate_scan import decompose_q, factor_square_and_core, spf_sieve


def floor_p_plus_q_sqrt(p, r, k):
    """Floor p+r*sqrt(k) for exact positive Fractions p,r."""
    lo, hi = 0, math.floor(p + r * k) + 2
    while lo + 1 < hi:
        n = (lo + hi) // 2
        difference = Fraction(n) - p
        if difference <= 0 or difference * difference <= r * r * k:
            lo = n
        else:
            hi = n
    return lo


def verify_file(path, mode, max_q):
    spf = spf_sieve(max_q + 4)
    expected = set()
    for q in range(1, max_q + 1):
        if mode == "odd":
            if q % 2 == 0:
                continue
            _, core = factor_square_and_core(q + 4, spf)
            if q + 4 == core:
                continue
        elif q % 2:
            continue
        c, u = decompose_q(q, spf)
        if mode == "even" and not (
            8 <= c <= q + 1
            and c % 2 == 0
            and (q % 4 != 0 or c % 4 == 0)
            and u >= 2
        ):
            continue
        for j in range(1, c):
            regular = (j * q) % c == 0
            k = j * j * u
            m = math.isqrt(k)
            if m * m == k:
                continue
            w = j * (q + 2) - c * m
            if mode == "even" and not (
                not regular
                and 2 * j < w <= c + 1
                and (c * m) % w != 0
            ):
                continue
            expected.add((q, j, c, u, k, m, w, regular))
    seen = set()
    row_count = 0
    with open(path, newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            row_count += 1
            q, j, c, u, k, m, w = (
                int(row[key]) for key in ("q", "j", "c", "u", "k", "m", "w")
            )
            regular = (j * q) % c == 0
            record = (q, j, c, u, k, m, w, regular)
            assert record in expected and record not in seen, record
            seen.add(record)
            assert c * c * u == q * (q + 4)
            assert k == j * j * u and m * m < k < (m + 1) ** 2
            assert c * m + w == j * (q + 2)
            p = Fraction(m * m, k - m * m)
            r = Fraction(m, k - m * m)
            assert row["x1_rational"] == str(p)
            assert row["x1_sqrt_coefficient"] == str(r)
            assert int(row["b0"]) == m
            assert floor_p_plus_q_sqrt(p, r, k) == int(row["b1"])
            digits = list(map(int, row["prefix"].split(",")))
            assert digits[0] == m and digits[1] == int(row["b1"])
            if row["outcome"] == "escape":
                depth = int(row["escape_index"])
                assert digits[depth] > q
                assert all(d <= q for d in digits[:depth])
            else:
                assert row["outcome"] == "cycle"
                terminal = int(row["cycle_tail"])
                assert digits[-1] == terminal
                assert all(d <= q for d in digits)
    assert seen == expected, (len(seen), len(expected))
    print(mode, "verified", row_count, "rows and exact coverage")


if __name__ == "__main__":
    verify_file("odd-200000.csv", "odd", 200000)
    verify_file("even-200000.csv", "even", 200000)
