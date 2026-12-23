"""Aggregate per-length exact scan JSON into report-sized tables and Pell pairs."""

from pathlib import Path
import csv
import json


def pick(row):
    if row is None:
        return None
    return {
        key: row[key]
        for key in (
            "digits", "q", "u", "pell_index", "a_min", "b1_gap",
            "j", "H", "z", "f", "B_u", "distinct_digits",
        )
        if key in row
    }


aggregate = {"lengths": {}, "odd_pell_pairs": {}}
for L in range(4, 13):
    raw = json.loads(Path(f"data-{L}.json").read_text(encoding="utf-8"))
    entry = raw["lengths"][str(L)]
    summary = entry["summary"]
    bounds = summary["bound_counts"]
    small = {
        "L": L,
        "box": entry["box"],
        "records": summary["count"],
        "min_f": summary["min_f"],
        "min_f_count": summary["min_f_count"],
        "min_f_witnesses": [pick(x) for x in summary["min_f_witnesses_first"]],
        "f_histogram": summary["f_histogram"],
        "f_parity_counts": summary["f_parity_counts"],
        "bound_counts": bounds,
        "counterexamples": {
            key: pick(value)
            for key, value in summary["bound_counterexamples"].items()
        },
        "minimum_a_minus_b1": summary["minimum_a_minus_b1"],
        "minimum_gap_witnesses": [
            pick(x) for x in summary["minimum_gap_witnesses_first"]
        ],
        "NB13_bound_counts": summary["NB13_bound_counts"],
    }
    if L % 2:
        pairs = summary["u_pell_counts"]
        aggregate["odd_pell_pairs"][str(L)] = pairs
        small["u_pell_pair_count"] = len(pairs)
        small["pell_index_histogram"] = {}
        small["u_count"] = len({item["u"] for item in pairs})
        for item in pairs:
            pi = item["pell_index"]
            small["pell_index_histogram"][str(pi)] = (
                small["pell_index_histogram"].get(str(pi), 0) + item["count"]
            )
        with Path(f"odd-pell-pairs-L{L}.csv").open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=("u", "pell_index", "count"))
            writer.writeheader()
            writer.writerows(pairs)
    aggregate["lengths"][str(L)] = small

Path("summary.json").write_text(
    json.dumps(aggregate, indent=2, sort_keys=True),
    encoding="utf-8",
)

