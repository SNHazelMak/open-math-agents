"""From D-oddq\\referee_v1: py -B -X utf8 audit.py"""

import csv
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


LIMIT = 200000
S = [1] * (LIMIT + 5)
for r in range(2, isqrt(LIMIT + 4) + 1):
    for v in range(r * r, LIMIT + 5, r * r):
        S[v] = r


def positive(a, b, k):
    """Test a sqrt(k) + b > 0 without root extraction."""
    if a > 0:
        return b >= 0 or a * a * k > b * b
    if a < 0:
        return b > 0 and b * b > a * a * k
    return b > 0


def verify_digits(k, digits, cycle):
    # x=(A sqrt(k)+B)/(C sqrt(k)+D). Denominator stays positive by the floor test.
    A, B, C, D = 1, 0, 0, 1
    for i, b in enumerate(digits):
        E, F = A - b * C, B - b * D
        assert positive(E, F, k) and positive(C - E, D - F, k)
        if cycle:
            # (x-b)x=b; compare rational and irrational coefficients.
            fixed = (A * E * k + B * F == b * (C * C * k + D * D)
                     and A * F + B * E == 2 * b * C * D)
            assert fixed == (i == 2)
        A, B, C, D = b * C, b * D, E, F


def ratio(n, d):
    g = gcd(n, d)
    return str(n // g) if g == d else f"{n // g}/{d // g}"


def check(mode):
    odd = mode == "odd"
    counts, delays, near, far, maxima, terminals = Counter(), Counter(), Counter(), Counter(), [], []
    qset = set()
    max_terminal = Fraction(0)
    min_gap = LIMIT * 2
    max_depth = -1
    with (Path(__file__).resolve().parents[1] / f"{mode}-200000.csv").open(newline="") as source:
        rows = csv.DictReader(source)
        for q in range(1 if odd else 2, LIMIT + 1, 2):
            if odd and S[q + 4] == 1:
                continue
            h = gcd(q, 4)
            c = h * S[q // h] * S[(q + 4) // h]
            u, rem = divmod(q * (q + 4), c * c)
            assert not rem and u > 1 and c <= q + 1
            for j in range(1, c):
                k = j * j * u
                m = isqrt(k)
                assert m * m < k < (m + 1) ** 2
                w = j * (q + 2) - c * m
                reg = j * q % c == 0
                if not odd:
                    if not (2 * j < w <= c + 1 and c * m % w):
                        continue
                    if c < 8 or reg:
                        counts["extra_if_no_H2_filters"] += 1
                        continue
                    assert c % h == 0
                row = next(rows)
                ident = q, c, u, j, k, m, w
                assert tuple(int(row[t]) for t in "q c u j k m w".split()) == ident
                qset.add(q)
                counts["rows"] += 1
                digits = list(map(int, row["prefix"].split(",")))
                b1 = digits[1]
                assert str(reg) == row["regular"]
                assert row["w_over_j"] == ratio(w, j) and row["b1_over_q"] == ratio(b1, q)
                assert row["x1_rational"] == ratio(m * m, k - m * m)
                assert row["x1_sqrt_coefficient"] == ratio(m, k - m * m)
                for i in range(3):
                    assert row[f"b{i}"] == (str(digits[i]) if i < len(digits) else "")
                cycle = row["outcome"] == "cycle"
                verify_digits(k, digits, cycle)
                assert max(digits[:-1]) <= q
                if reg:
                    counts["regular"] += 1
                elif w < 2 * j:
                    assert 2 * b1 > q
                    counts["nonreg_small"] += 1
                else:
                    assert w > 2 * j and 2 * b1 < q
                    counts["nonreg_large"] += 1
                if not reg and w <= 3 * j:
                    counts["nonreg_w_le_3j"] += 1
                if cycle:
                    counts["cycles"] += 1
                    assert not reg and w > 3 * j and len(digits) == 3
                    assert row["cycle_index"] == "2" and row["cycle_tail"] == str(2 * b1)
                    assert row["escape_index"] == "" and digits[2] == 2 * b1 < q
                    min_gap = min(min_gap, Fraction(w, j))
                    t = Fraction(digits[2], q)
                    if t > max_terminal:
                        max_terminal = t
                        terminals.clear()
                    if t == max_terminal:
                        terminals.append((q, j))
                    continue
                assert row["outcome"] == "escape" and digits[-1] > q
                assert row["cycle_tail"] == row["cycle_index"] == ""
                depth = len(digits) - 1
                assert row["escape_index"] == str(depth)
                counts["escape"] += 1
                (near if w <= 3 * j else far)[depth] += 1
                if depth > max_depth:
                    max_depth = depth
                    maxima.clear()
                if depth == max_depth:
                    maxima.append((ident, digits, row["x1_rational"], row["x1_sqrt_coefficient"]))
                if (q, j) == (15125, 17 * 77):
                    print("77th multiple", ident, digits)
                for i in range(depth):
                    if 2 * digits[i] >= q:
                        delays[depth - i] += 1
                        break
                if w > 2 * j:
                    for i in range(2, depth):
                        b, a = digits[i], digits[i - 1]
                        if not q < 2 * b < 2 * q:
                            continue
                        if i == 2:
                            if positive(-a, b - (q - 2 * b) * a, q * (q + 4)):
                                counts["pass_n2"] += 1
                        elif (q - b) * a < b < 2 * (q - b + 1) * a:
                            counts["pass_n_ge_3"] += 1
                            if counts["pass_n_ge_3"] == 1:
                                print("crossing satisfying I2/I3", ident, digits, "index", i)
                            break
        assert next(rows, None) is None
    print(mode, len(qset), counts, "delays", delays)
    print("near", near, "far", far, "maximum", maxima)
    print("minimum w/j", min_gap, "maximum r/q", max_terminal, len(terminals), terminals[0], terminals[-1])
    if odd:
        assert terminals == [(15125, 17 * i) for i in range(1, 77)]


if __name__ == "__main__":
    assert __debug__
    for name in ("odd", "even"):
        check(name)
