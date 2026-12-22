"""Extract the full prime-ratio gap from the order <= 511 Aut census."""
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
census = here.parents[1] / "search" / "out"


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


rows = {}
for path in census.glob("ag_*_*.txt"):
    order = int(path.stem.split("_")[1])
    if order > 511:
        continue
    for line in path.read_text().splitlines():
        n, i, flag, s, target, index, zaut = line.split()
        key = int(n), int(i)
        value = flag, int(s), int(target), int(index), int(zaut)
        previous = rows.setdefault(key, value)
        assert key[0] == order and previous == value

expected = {(n, i) for n in range(1, 512)
            for i in range(1, 1 + int((census / f"nr_{n}.txt").read_text()))}
assert rows.keys() == expected
gap, down, edges = [], [], {}
for (n, i), (flag, s, target, index, zaut) in sorted(rows.items()):
    if flag in {"cyc", "zl"}:
        continue
    assert flag in {"ok", "big"} and s > 0
    if s <= 511:
        assert flag == "ok" and target == s and (target, index) in rows
        edges[n, i] = (target, index)
    if n % s == 0 and prime(n // s):
        down.append((n, i, s))
    if s > 511 and s % n == 0 and prime(s // n):
        gap.append((n, i, s, s // n, zaut))

assert not any(g != h and edges.get(h) == g for g, h in edges.items())
print("Covered:", len(rows), "internal nontrivial 2-cycles: 0; prime drops:", down)
print("Gap:", len(gap), "including zAut=0:", sum(r[-1] == 0 for r in gap))
with (here / "O3_rev_gap.txt").open("w", encoding="ascii", newline="\n") as f:
    for row in gap:
        print(*row, file=f)
