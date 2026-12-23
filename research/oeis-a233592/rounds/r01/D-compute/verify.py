#!/usr/bin/env python3
"""Independent small-domain checks for explore.py."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt

from explore import backward_chain, floor_quadratic, norm_test, orbit, q_for_last_digit


def direct_orbit(k, steps):
    a, b, c = 0, 1, 1
    ans = []
    for _ in range(steps):
        q = floor_quadratic(a, b, c, k)
        ans.append(q)
        r = a - q * c
        aa, bb, cc = -q * c * r, q * c * b, b * b * k - r * r
        z = gcd(gcd(abs(aa), abs(bb)), abs(cc))
        a, b, c = aa // z, bb // z, cc // z
    return ans


def check_equation():
    # Check the solved-q matrix formula against an entirely separate Fraction
    # backward recursion on a small exhaustive monotone domain.
    for length in range(2, 5):
        for previous in combinations_with_replacement(range(1, 5), length - 1):
            for h in range(previous[-1], 8):
                predicted = q_for_last_digit(previous, h)
                for q in range(2, 50):
                    assert (predicted == q) == norm_test(q, list(previous) + [h]), (
                        q,
                        previous,
                        h,
                        predicted,
                    )


def check_orbits():
    for k in range(2, 100):
        if isqrt(k) ** 2 == k:
            continue
        reference = direct_orbit(k, 15)
        trace_digits, _ = orbit(k, 15)
        assert trace_digits == reference, (k, reference, trace_digits)


def check_known_family():
    # Independently exercise the dossier's (1,m,4m), q=4m+2 family.
    for m in range(1, 100):
        q = 4 * m + 2
        digits = [1, m, 4 * m]
        x, y = backward_chain(q, digits)
        assert x == Fraction(2 * m + 3, 6 * m + 1)
        assert y == Fraction(1, 6 * m + 1)
        assert norm_test(q, digits)


if __name__ == "__main__":
    check_equation()
    check_orbits()
    check_known_family()
    print("all exact verification checks passed")
