#!/usr/bin/env python3
"""Exact candidate scan for the A233592 R2 terminal-digit board steps.

Run from any directory as:
    py -X utf8 candidate_scan.py --max-q 200000 --output odd.csv --mode odd
or
    py -X utf8 candidate_scan.py --max-q 200000 --output even.csv --mode even

All orbit arithmetic is integral.  A positive root of
    A*x^2 = B*x + C
is represented by (A, B, C).  The Blazys update with digit b is
    (B*b+C-A*b*b, b*(2*A*b-B), A*b*b),
which is reduced by the common positive gcd.
"""

import argparse
import csv
import json
import math
import sys
import time
from fractions import Fraction


def spf_sieve(limit):
    spf = list(range(limit + 1))
    if limit >= 1:
        spf[1] = 1
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p
    return spf


def factor_square_and_core(n, spf):
    square = 1
    core = 1
    while n > 1:
        p = spf[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        square *= p ** (exponent // 2)
        if exponent & 1:
            core *= p
    return square, core


def normalize(a, b, c):
    g = math.gcd(a, math.gcd(abs(b), c))
    return a // g, b // g, c // g


def digit(a, b, c):
    discriminant = b * b + 4 * a * c
    s = math.isqrt(discriminant)
    return (b + s) // (2 * a)


def advance(a, b, c, d):
    return normalize(
        b * d + c - a * d * d,
        d * (2 * a * d - b),
        a * d * d,
    )


def exact_orbit_escape(k, q, limit=100000):
    state = (1, 0, k)
    seen = {}
    digits = []
    for index in range(limit):
        if state in seen:
            return ("cycle", None, digits, seen[state])
        seen[state] = index
        b = digit(*state)
        digits.append(b)
        if b > q:
            return ("escape", index, digits, None)
        state = advance(*state, b)
    return ("limit", None, digits, None)


def include_odd(q, spf):
    # gcd(q, 4) = 1 for odd q, so test q+4 itself.
    _, core = factor_square_and_core(q + 4, spf)
    return q + 4 != core


def decompose_q(q, spf):
    exponents = {}
    for value in (q, q + 4):
        n = value
        while n > 1:
            p = spf[n]
            while n % p == 0:
                n //= p
                exponents[p] = exponents.get(p, 0) + 1
    square = 1
    core = 1
    for p, exponent in exponents.items():
        square *= p ** (exponent // 2)
        if exponent & 1:
            core *= p
    return square, core


def x1_pair(k, m):
    # sqrt(k) = j/c * sqrt(q(q+4)); rationalizing x_1 gives
    # x_1 = m^2/d + (m/d)*sqrt(k).
    d = k - m * m
    return Fraction(m * m, d), Fraction(m, d)


def candidate_rows(q, c, u, mode, limit):
    for j in range(1, c):
        regular = (j * q) % c == 0
        if mode == "even" and regular:
            # H2 is explicitly restricted to the nonintegral case.
            continue
        k = j * j * u
        m = math.isqrt(k)
        d = k - m * m
        if d == 0:
            continue
        w = j * (q + 2) - c * m
        if mode == "even":
            if not (2 * j < w <= c + 1):
                continue
            if w <= 0 or (c * m) % w == 0:
                continue
        outcome, escape_index, digits, cycle_index = exact_orbit_escape(k, q, limit)
        constant, root_constant = x1_pair(k, m)
        yield {
            "q": q,
            "c": c,
            "u": u,
            "j": j,
            "regular": regular,
            "k": k,
            "m": m,
            "w": w,
            "w_over_j": str(Fraction(w, j)),
            "b0": digits[0],
            "b1": digits[1] if len(digits) > 1 else "",
            "b2": digits[2] if len(digits) > 2 else "",
            "b1_over_q": str(Fraction(digits[1], q)) if len(digits) > 1 else "",
            "x1_rational": str(constant),
            "x1_sqrt_coefficient": str(root_constant),
            "outcome": outcome,
            "escape_index": escape_index if escape_index is not None else "",
            "cycle_index": cycle_index if cycle_index is not None else "",
            "cycle_tail": ",".join(map(str, digits[cycle_index:]))
            if cycle_index is not None else "",
            "prefix": ",".join(map(str, digits)),
        }


def ratio_fraction(value):
    if isinstance(value, str):
        return Fraction(value)
    return Fraction(value)


class Summary:
    def __init__(self, mode, max_q):
        self.result = {
            "mode": mode,
            "max_q": max_q,
            "candidate_count": 0,
            "escape_count": 0,
            "cycle_count": 0,
            "limit_count": 0,
            "w_le_j_count": 0,
            "w_le_2j_count": 0,
            "w_le_3j_count": 0,
            "bounded_by_2_w_le_3j_count": 0,
            "bounded_by_3_w_le_3j_count": 0,
            "bounded_by_4_w_le_3j_count": 0,
            "maximum_escape_depth": -1,
            "maximum_depth_candidates": [],
            "regular_count": 0,
        }
        self.minimum_w_over_j = None
        self.minimum_b1_over_q = None
        self.maximum_b1_over_q = None

    def add(self, row):
        self.result["candidate_count"] += 1
        if row["regular"]:
            self.result["regular_count"] += 1
        w_over_j = Fraction(row["w_over_j"])
        self.minimum_w_over_j = (
            w_over_j if self.minimum_w_over_j is None
            else min(self.minimum_w_over_j, w_over_j)
        )
        if w_over_j <= 1:
            self.result["w_le_j_count"] += 1
        if w_over_j <= 2:
            self.result["w_le_2j_count"] += 1
        if w_over_j <= 3:
            self.result["w_le_3j_count"] += 1
        if row["b1_over_q"]:
            b1_over_q = Fraction(row["b1_over_q"])
            self.minimum_b1_over_q = (
                b1_over_q if self.minimum_b1_over_q is None
                else min(self.minimum_b1_over_q, b1_over_q)
            )
            self.maximum_b1_over_q = (
                b1_over_q if self.maximum_b1_over_q is None
                else max(self.maximum_b1_over_q, b1_over_q)
            )
        outcome = row["outcome"]
        if outcome == "escape":
            self.result["escape_count"] += 1
            depth = row["escape_index"]
            for bound in (2, 3, 4):
                if depth >= bound and w_over_j <= 3:
                    self.result[f"bounded_by_{bound}_w_le_3j_count"] += 1
            selected = {key: row[key] for key in (
                "q", "c", "u", "j", "k", "m", "w", "w_over_j",
                "b0", "b1", "b2", "prefix",
            )}
            if depth > self.result["maximum_escape_depth"]:
                self.result["maximum_escape_depth"] = depth
                self.result["maximum_depth_candidates"] = [selected]
            elif depth == self.result["maximum_escape_depth"]:
                self.result["maximum_depth_candidates"].append(selected)
        elif outcome == "cycle":
            self.result["cycle_count"] += 1
        else:
            self.result["limit_count"] += 1

    def finish(self, elapsed):
        self.result["elapsed_seconds"] = round(elapsed, 6)
        self.result["maximum_depth_count"] = len(
            self.result["maximum_depth_candidates"]
        )
        if self.minimum_w_over_j is not None:
            self.result["minimum_w_over_j"] = str(self.minimum_w_over_j)
        if self.minimum_b1_over_q is not None:
            self.result["minimum_b1_over_q"] = str(self.minimum_b1_over_q)
            self.result["maximum_b1_over_q"] = str(self.maximum_b1_over_q)
        return self.result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-q", type=int, default=200000)
    parser.add_argument("--mode", choices=("odd", "even"), required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--summary", required=True)
    parser.add_argument("--orbit-limit", type=int, default=100000)
    args = parser.parse_args()

    started = time.monotonic()
    spf = spf_sieve(args.max_q + 4)
    summary_accumulator = Summary(args.mode, args.max_q)
    fieldnames = [
        "q", "c", "u", "j", "k", "m", "w", "w_over_j", "b0", "b1", "b2",
        "regular",
        "b1_over_q", "x1_rational", "x1_sqrt_coefficient", "outcome",
        "escape_index", "cycle_index", "cycle_tail", "prefix",
    ]
    with open(args.output, "w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fieldnames)
        writer.writeheader()
        for q in range(1, args.max_q + 1):
            if args.mode == "odd":
                if q % 2 == 0 or not include_odd(q, spf):
                    continue
            else:
                if q % 2:
                    continue
            c, u = decompose_q(q, spf)
            if args.mode == "even" and not (
                8 <= c <= q + 1
                and c % 2 == 0
                and (q % 4 != 0 or c % 4 == 0)
                and u >= 2
            ):
                continue
            for row in candidate_rows(q, c, u, args.mode, args.orbit_limit):
                writer.writerow(row)
                summary_accumulator.add(row)
    summary = summary_accumulator.finish(time.monotonic() - started)
    with open(args.summary, "w", encoding="utf-8") as stream:
        json.dump(summary, stream, indent=2)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    try:
        main()
    except BrokenPipeError:
        sys.exit(0)
