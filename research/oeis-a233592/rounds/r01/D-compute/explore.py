#!/usr/bin/env python3
"""Exact backward-chain and forward-orbit experiments for OEIS A233592."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path
import json
import time


def _multiply_matrices(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 + a1 * b2,
        a0 * b1 + a1 * b3,
        a2 * b0 + a3 * b2,
        a2 * b1 + a3 * b3,
    )


def digit_matrix(word):
    """Matrix of r -> b(1 + 1/r), in word order."""
    out = (1, 0, 0, 1)
    for b in word:
        out = _multiply_matrices(out, (b, b, 1, 0))
    return out


def q_for_last_digit(previous, h):
    """Solve N(2*x1+1)=1 for q, where h is the final pre-tail digit."""
    a, b, c, d = digit_matrix(previous)
    p, r, t, v = 2 * a + c, 2 * b + d, c, d
    denominator = r * r - v * v + h * (p * r - t * v)
    if denominator == 0:
        return None
    q = Fraction(h * h * (p * p - t * t), denominator)
    return q.numerator if q.denominator == 1 else None


def _inverse(pair, d):
    x, y = pair
    norm = x * x - y * y * d
    return x / norm, -y / norm


def backward_chain(q, digits):
    """Return x1=X+Y*S, S^2=q(q+4), by backward recursion from alpha."""
    d = q * (q + 4)
    x = (Fraction(q, 2), Fraction(1, 2))
    for b in reversed(digits):
        z0, z1 = _inverse(x, d)
        x = (b * (1 + z0), b * z1)
    return x


def norm_test(q, digits):
    x, y = backward_chain(q, digits)
    return (2 * x + 1) ** 2 - 4 * y * y * q * (q + 4) == 1


def factorization(n):
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            ans.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        ans.append((n, 1))
    return ans


def minimal_square_multiple(n):
    """Smallest positive a for which n divides a^2."""
    a = 1
    for p, e in factorization(n):
        a *= p ** ((e + 1) // 2)
    return a


def integrality_data(x):
    n, d = x.numerator, x.denominator
    a = minimal_square_multiple(n)
    squarefree = 1
    square_root = 1
    for p, e in factorization(n):
        if e % 2:
            squarefree *= p
        square_root *= p ** (e // 2)
    return {
        "a": a,
        "squarefree_part": squarefree,
        "square_part_root": square_root,
        "d_minus_2v": d - 2 * square_root,
        "g": Fraction(a * a, 1) / x if a <= 2 * x else None,
        "two_x": Fraction(2) * x,
        "fails": a > 2 * x,
    }


def candidate_record(q, digits, pattern):
    x, y = backward_chain(q, digits)
    ii = integrality_data(x)
    return {
        "q": q,
        "digits": digits,
        "X": f"{x.numerator}/{x.denominator}",
        "Y": f"{y.numerator}/{y.denominator}",
        "d": x.denominator,
        "d2_over_n": f"{x.denominator ** 2}/{x.numerator}",
        "a_min": ii["a"],
        "n_squarefree_part": ii["squarefree_part"],
        "n_square_part_root": ii["square_part_root"],
        "d_minus_2v": ii["d_minus_2v"],
        "g": None if ii["g"] is None else str(ii["g"]),
        "fails_ii": ii["fails"],
        "pattern": pattern,
    }


def structured_patterns(m, length):
    """Nondecreasing pre-tail prefixes (last digit omitted)."""
    if length < 3:
        return []
    n = length - 1
    one = [1] * n
    variants = [one]
    if n >= 2:
        variants.extend(
            [
                [1] * (n - 1) + [m],
                [1] + [m] * (n - 1),
                [1] + [m + i for i in range(n - 1)],
                [1] + [m * (i + 1) for i in range(n - 1)],
            ]
        )
    for ratio in (2, 3, 4):
        variants.append([1] + [m * ratio**i for i in range(n - 1)])
    if n >= 3:
        variants.append([1, m, m, 4 * m] + [4 * m] * (n - 4))
    # Keep positive nondecreasing words, requiring the strict prefix relation
    # only when an infinite parameter is at least one.
    return sorted({tuple(w) for w in variants if all(0 < w[i] <= w[i + 1] for i in range(len(w) - 1))})


def last_digit_guesses(previous, exhaustive_small):
    z = previous[-1]
    guesses = set()
    multipliers = (1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 30, 80, 208, 546)
    offsets = (-2, -1, 0, 1, 2, 4, 8)
    for c in multipliers:
        for off in offsets:
            guesses.add(c * z + off)
    if exhaustive_small <= 512:
        guesses.update(range(z, min(exhaustive_small, 24 * z + 1)))
    return sorted(h for h in guesses if h >= z)


def structured_search(limit, huge_exp, huge_trials):
    records = []
    seen = set()
    small_ms = range(1, limit + 1)
    huge = 10**huge_exp
    ms = list(small_ms)
    for e in (4, 6, 8, 9, 10, 12):
        if e <= huge_exp:
            base = 10**e
            ms.extend(base + off for off in range(huge_trials))
            ms.extend(base - off for off in range(1, huge_trials + 1))
    for m in ms:
        for length in range(3, 9):
            for previous in structured_patterns(m, length):
                for h in last_digit_guesses(previous, limit):
                    q = q_for_last_digit(previous, h)
                    if q is None or q <= max(previous[-1], h) or q < 2:
                        continue
                    digits = list(previous) + [h]
                    key = (q, tuple(digits))
                    if key in seen or not norm_test(q, digits):
                        continue
                    seen.add(key)
                    pattern = f"m={m}, L={length}, previous={previous}, h={h}"
                    records.append(candidate_record(q, digits, pattern))

    # The exact all-ones-prefix families found in the exhaustive phase.
    # Constants are checked here against the solved equation, rather than
    # assumed: (length, h/m, (q-h)/1).
    families = (
        (3, 4, 2),
        (4, 12, 6),
        (5, 30, 18),
        (6, 80, 48),
        (7, 208, 128),
        (8, 546, 336),
    )
    for length, hc, gap in families:
        for m in ms:
            previous = [1] * (length - 2) + [m]
            h = hc * m
            q = hc * m + gap
            key = (q, tuple(previous + [h]))
            solved = q_for_last_digit(previous, h)
            if solved != q:
                raise AssertionError(("family identity failed", length, m, solved, q))
            if key in seen or not norm_test(q, previous + [h]):
                continue
            seen.add(key)
            records.append(
                candidate_record(
                    q,
                    previous + [h],
                    f"all-ones family: L={length}, m={m}, h={hc}m, q={hc}m+{gap}",
                )
            )
    records.sort(key=lambda r: (r["q"], r["digits"]))
    return records


def exhaustive_search(max_digit, max_h):
    """Exhaust all monotone prefixes over 1..max_digit and h<=max_h."""
    records = []
    for length in range(3, 9):
        for previous in combinations_with_replacement(range(1, max_digit + 1), length - 1):
            for h in range(previous[-1], max_h + 1):
                q = q_for_last_digit(previous, h)
                if q is None or q <= h:
                    continue
                digits = list(previous) + [h]
                if norm_test(q, digits):
                    records.append(
                        candidate_record(
                            q, digits, f"exhaustive B={max_digit}, H={max_h}"
                        )
                    )
    records.sort(key=lambda r: (r["q"], r["digits"]))
    return records


def floor_quadratic(a, b, c, k):
    """floor((a+b*sqrt(k))/c), exact, with b,c positive."""
    sk = isqrt(k)
    lo = (a + b * sk) // c
    hi = (a + b * (sk + 1)) // c + 1

    def ge(n):
        rhs = c * n - a
        return rhs <= 0 or b * b * k >= rhs * rhs

    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ge(mid):
            lo = mid
        else:
            hi = mid
    return lo


def orbit(k, steps):
    trace, nu = Fraction(0), Fraction(k)
    digits = []
    fixed_at = None
    for i in range(steps):
        discriminant = trace * trace + 4 * nu
        root_floor = isqrt(discriminant.numerator // discriminant.denominator)
        lower = trace + root_floor
        q = lower.numerator // (2 * lower.denominator)

        def ge(n):
            rhs = 2 * n - trace
            return rhs <= 0 or discriminant >= rhs * rhs

        while not ge(q):
            q -= 1
        while ge(q + 1):
            q += 1
        # A complete quotient is fixed by x -> q/(x-q) exactly when its
        # minimal equation is x^2-q*x-q=0.
        if fixed_at is None and trace == q and nu == q:
            fixed_at = i
        digits.append(q)
        e = q * q - q * trace - nu
        trace = q * (trace - 2 * q) / e
        nu = Fraction(-q * q, 1) / e
    return digits, fixed_at


def forward_search(kmax, steps):
    start = time.perf_counter()
    late = []
    onset_counts = {}
    checked = 0
    for k in range(2, kmax + 1):
        if isqrt(k) ** 2 == k:
            continue
        digits, fixed_at = orbit(k, steps)
        checked += 1
        if fixed_at is None:
            if len(late) < 20:
                late.append({"k": k, "digits": digits[:10] + ["..."] + digits[-5:]})
            continue
        onset_counts[fixed_at] = onset_counts.get(fixed_at, 0) + 1
        if fixed_at > 2:
            if len(late) < 20:
                late.append({"k": k, "fixed_at": fixed_at, "digits": digits})
    return {
        "kmax": kmax,
        "steps": steps,
        "checked": checked,
        "elapsed_seconds": time.perf_counter() - start,
        "fixed_onset_counts": onset_counts,
        "late_or_missing_count": checked
        - sum(onset_counts.get(i, 0) for i in onset_counts if i <= 2),
        "late_or_missing_examples": late,
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--small-m", type=int, default=1000)
    parser.add_argument("--huge-exp", type=int, default=12)
    parser.add_argument("--huge-trials", type=int, default=20)
    parser.add_argument("--forward-kmax", type=int, default=100000)
    parser.add_argument("--steps", type=int, default=60)
    parser.add_argument("--exhaustive-max-digit", type=int, default=5)
    parser.add_argument("--exhaustive-max-h", type=int, default=400)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()

    start = time.perf_counter()
    structured = structured_search(args.small_m, args.huge_exp, args.huge_trials)
    exhaustive = exhaustive_search(
        args.exhaustive_max_digit, args.exhaustive_max_h
    )
    records_by_key = {
        (r["q"], tuple(r["digits"])): r for r in structured + exhaustive
    }
    records = sorted(records_by_key.values(), key=lambda r: (r["q"], r["digits"]))
    pattern_counts = {
        str(length): sum(len(r["digits"]) == length for r in records)
        for length in range(3, 9)
    }
    mining = {
        "records": records,
        "record_count": len(records),
        "structured_record_count": len(structured),
        "exhaustive_record_count": len(exhaustive),
        "condition_ii_solutions": sum(not r["fails_ii"] for r in records),
        "q_over_1e9": sum(r["q"] > 10**9 for r in records),
        "denominator_square_gt_4n": sum(
            r["d"] ** 2 > 4 * int(r["X"].split("/", 1)[0])
            for r in records
        ),
        "records_by_length": pattern_counts,
        "largest_q": max((r["q"] for r in records), default=None),
        "elapsed_seconds": time.perf_counter() - start,
    }
    forward = forward_search(args.forward_kmax, args.steps)
    out = {"mining": mining, "forward": forward}
    if args.json:
        args.json.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
