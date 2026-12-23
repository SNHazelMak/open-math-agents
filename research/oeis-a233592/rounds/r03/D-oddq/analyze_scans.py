#!/usr/bin/env python3
"""Exact secondary statistics for candidate_scan.py CSV outputs."""

import argparse
import csv
import json
from collections import Counter
from fractions import Fraction


def prefix_digits(text):
    return [int(x) for x in text.split(",")]


def update_max(store, key, value, row):
    old = store.get(key)
    if old is None or value > old[0]:
        store[key] = (value, [row])
    elif value == old[0]:
        store[key][1].append(row)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("csv_path")
    parser.add_argument("output")
    args = parser.parse_args()
    counts = Counter()
    extrema = {}
    cycle_examples = []
    depth_histogram = Counter()
    fraction_histograms = Counter()
    with open(args.csv_path, newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            q = int(row["q"])
            j = int(row["j"])
            w = int(row["w"])
            cm = int(row["c"]) * int(row["m"])
            b1 = int(row["b1"])
            digits = prefix_digits(row["prefix"])
            ratio = Fraction(w, j)
            outcome = row["outcome"]
            counts["rows"] += 1
            counts[f"outcome_{outcome}"] += 1
            counts["b1_below_q_half"] += 2 * b1 < q
            counts["b1_at_or_above_q_half"] += 2 * b1 >= q
            counts["b1w_below_cm"] += b1 * w < cm
            counts["b1w_equal_cm"] += b1 * w == cm
            counts["b1w_above_cm"] += b1 * w > cm
            counts["w_le_3j"] += w <= 3 * j
            counts["w_gt_3j"] += w > 3 * j
            if outcome == "cycle":
                terminal = digits[-1]
                counts["cycle_terminal_below_q"] += terminal < q
                counts["cycle_terminal_at_q"] += terminal == q
                counts["cycle_terminal_above_q"] += terminal > q
                counts["cycle_w_le_3j"] += w <= 3 * j
                counts["cycle_w_gt_3j"] += w > 3 * j
                counts["cycle_b1_below_q_half"] += 2 * b1 < q
                counts["cycle_b1_at_or_above_q_half"] += 2 * b1 >= q
                update_max(
                    extrema, "maximum_cycle_terminal_over_q",
                    Fraction(terminal, q), row,
                )
                if ratio <= 5:
                    cycle_examples.append(row)
            elif outcome == "escape":
                depth = int(row["escape_index"])
                depth_histogram[depth] += 1
                counts["escape_w_le_3j"] += w <= 3 * j
                counts["escape_w_gt_3j"] += w > 3 * j
                counts["escape_b1_below_q_half"] += 2 * b1 < q
                counts["escape_b1_at_or_above_q_half"] += 2 * b1 >= q
                if w <= 3 * j:
                    update_max(extrema, "maximum_escape_depth_w_le_3j", depth, row)
                else:
                    update_max(extrema, "maximum_escape_depth_w_gt_3j", depth, row)
                # A fixed terminal hit would have a preceding digit in
                # (alpha/2, alpha), hence at least (q+1)/2.
                for threshold_index, digit in enumerate(digits[:-1]):
                    if 2 * digit >= q:
                        counts["escape_has_half_q_before_escape"] += 1
                        counts[f"escape_half_q_first_index_{threshold_index}"] += 1
                        break
    result = {
        "counts": dict(counts),
        "escape_depth_histogram": dict(sorted(depth_histogram.items())),
        "extrema": {
            key: {
                "value": str(value) if isinstance(value, Fraction) else value,
                "rows": value_rows,
            }
            for key, (value, value_rows) in extrema.items()
        },
        "low_ratio_cycle_examples": cycle_examples[:20],
    }
    with open(args.output, "w", encoding="utf-8") as stream:
        json.dump(result, stream, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
