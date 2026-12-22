"""Check the saved revision-2 evidence, not the underlying GAP algorithms."""
import ast
import json
import math
from pathlib import Path
import re


def log(name):
    rows = [s for s in Path(name + ".out").read_text().splitlines() if s]
    assert not any(re.search("error|limit|warning|timeout", s, re.I) for s in rows), name
    assert rows[-1].startswith("ALLDONE"), name
    return rows[:-1]


def score(tag, size, expected):
    data = Path("cand_" + tag + ".eval").read_text()
    result = json.loads(re.sub(r"(\d)\.(?=,)", r"\1.0", data))
    assert result["valid"] is False and result["size"] == size
    assert math.isclose(result["score"], expected, abs_tol=1e-6), result
    print(tag, size, result["score"])


ext = log("order256b")
assert all(f"CENTRAL {i} 53064" in ext for i in (1620, 1621))
score("128_1621", 2048, 87.142857)
score("256_53064", 4096, 87.142857)
score("256_53089", 4096, 80.714286)
rows = log("targeted")
assert len(rows) == 14 and sum(" parity " in s for s in rows) == 6
assert [s for s in rows if " rank3 " in s] == [
    "MOD4 512 rank3 rank 4 orders 64 128",
    "MOD4 512 rank3 rank 4 orders 64 32",
    "MOD4 1024 rank3 rank 4 orders 64 128",
]
for n in (512, 1024):
    assert f"CYCLIC {n} pair paired {n//64} proper 0 derived 4" in rows
    assert f"CYCLIC {n} proper paired {n//16} proper {n//32} derived 1" in rows
assert "CHAIN5 512 [ 2, 2, 2, 4 ] 2 3" in rows
for tag, size, index, value, ids in [
    ("22", 512, 51, 19, [2, 2]),
    ("42", 1024, 261, 19, [5, 2]),
    ("24", 2048, 2172, 77.5, [2, 14]),
    ("44", 4096, 29630, 83.928571, [21, 45]),
]:
    score("chain_" + tag, size, value)
    m, k = map(int, tag)
    h = size // 512
    rm = (k // 2) ** 2
    rows = log("chain" + tag)
    assert rows[0] == f"CHAIN {m} {k} H {h} R {rm} {m} squares {rm} {m//2} T {rm} {m//2}"
    assert rows[1] == f"MARK {size} [ {size//16}, {index} ] [ 4 ] [ 2, 2 ]"
    groups = ast.literal_eval(rows[2].removeprefix("GROUPS "))
    assert [x[0] for x in groups] == [[2, 2, 2, 4]] * 2
    assert [x[1] for x in groups] == [[4*h, i] for i in ids]
    assert rows[4] == f"PDER {16*h} J {h}"
    if m == k:
        assert log("line" + tag) == [f"LINE {m} {k} R {rm} {m} L {rm} 1"]
print("Revision 2: saved scores, cyclic quotients, ranks, derived and characteristic subgroups agree.")
