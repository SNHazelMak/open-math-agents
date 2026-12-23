#!/usr/bin/env python3
"""Extra exact diagnostics on distinguished length-7/8 Mapika nodes."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from probe import enumerate_distinguished


HERE = Path(__file__).resolve().parent


def frac_summary(records):
    by_ratio = sorted(
        records,
        key=lambda r: Fraction(r["Z"]) / r["d2"],
    )
    numerator_hits = Counter()
    denominator_hits = Counter()
    for r in records:
        z = Fraction(r["Z"])
        for name in ("c", "middle_d", "e", "s"):
            digit = r[name]
            if z.numerator % (digit * digit) == 0:
                numerator_hits[name] += 1
        denominator_hits[z.denominator] += 1
    in_band = sum(0 < Fraction(r["Z"]) < r["d2"] for r in records)
    d_num_div = sum(
        Fraction(r["Z"]).numerator % (r["middle_d"] ** 2) == 0
        for r in records
    )
    return {
        "Z_denominator_counts": [
            [str(k), v] for k, v in denominator_hits.most_common(30)
        ],
        "suffix_square_divides_Z_numerator_counts": dict(numerator_hits),
        "rational_0_lt_Z_lt_d2_count": in_band,
        "middle_d_square_divides_Z_numerator_count": d_num_div,
        "minimum_Z_over_d2": [
            {
                "ratio": str(Fraction(r["Z"]) / r["d2"]),
                "word": r["word"],
                "t": r["t"],
                "q": r["q"],
                "k": r["k"],
                "Z": r["Z"],
                "d": r["middle_d"],
                "gcd_d_ce": r.get("gcd_d_ce"),
                "Z_den": Fraction(r["Z"]).denominator,
            }
            for r in by_ratio[:20]
        ],
    }


def main():
    result = {}
    for n, cap in ((7, 12), (8, 10)):
        records = enumerate_distinguished(n, cap)
        assert all(r["norm_identity_ok"] for r in records)
        result[str(n)] = frac_summary(records)
        result[str(n)]["count"] = len(records)
        result[str(n)]["all_Z_positive"] = all(Fraction(r["Z"]) > 0 for r in records)
        minimum = min(
            (Fraction(r["Z"]) for r in records if r["Z_integer"]),
            default=None,
        )
        result[str(n)]["integer_Z_min"] = str(minimum) if minimum is not None else None
    path = HERE / "dist_extra.json"
    path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(path)
    for n, x in result.items():
        print(
            "length", n, "count", x["count"],
            "positive", x["all_Z_positive"],
            "integer_Z_min", x["integer_Z_min"],
            "suffix hits", x["suffix_square_divides_Z_numerator_counts"],
            "top denominators", x["Z_denominator_counts"][:8],
        )


if __name__ == "__main__":
    main()
