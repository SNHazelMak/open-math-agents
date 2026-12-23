"""Independent arithmetic checks on the persisted compact data files."""

from math import isqrt
from pathlib import Path
import json


def verify(L):
    raw = json.loads(Path(f"data-{L}.json").read_text(encoding="utf-8"))
    entry = raw["lengths"][str(L)]
    rows = entry["records"]
    assert len(rows) == entry["summary"]["count"]
    lower = L // 2 - 1
    for row in rows:
        assert len(row["digits"]) == L
        assert row["b1"] == row["digits"][0]
        assert row["a_min"] - row["b1"] == row["a_minus_b1"] > 0
        assert row["H"] - row["z"] == row["f"] > 0
        assert row["f"] % row["B_u"] == 0
        assert row["f"] >= lower
        assert row["distinct_digits"] == len(set(row["digits"]))
        assert row["H"] == (row["a_min"] if L % 2 == 0 else row["j"])
        c2, rem = divmod(row["q"] * (row["q"] + 4), row["u"])
        assert rem == 0
        c = isqrt(c2)
        assert c * c == c2
        assert (row["q"] + 2) ** 2 - row["u"] * c * c == 4
        if L % 2:
            assert isinstance(row["pell_index"], int) and row["pell_index"] > 0
        else:
            assert row["pell_index"] is None
    return len(rows)


total = sum(verify(L) for L in range(4, 13))
assert total == 1_305_585
print("verified", total, "persisted records")

