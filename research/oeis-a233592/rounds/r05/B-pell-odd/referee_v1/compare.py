"""Strictly compare the copied driver run with all author logs and expected jobs."""
from math import isqrt
from pathlib import Path
from re import fullmatch

expected = set()
for L, J in ((5, 10000000), (7, 2000000), (9, 1000000)):
    for u in range(2, (L-2)**2):
        if all(u % (p*p) for p in range(2, isqrt(u)+1)):
            expected.add((L, u, J))

actual = set()
rows = []
for path in sorted(Path(".").glob("out_s1_L*.txt")):
    match = fullmatch(r"out_s1_L(\d+)_u(\d+)_j(\d+).txt", path.name)
    L, u, J = map(int, match.groups())
    row = path.read_text().strip()
    assert row == (Path("..") / path.name).read_text().strip()
    assert row.startswith(f"U {u} j-range 1 {J} S1 hits ")
    assert row.split(" counts ")[1].split(" f_real")[0] == str(
        {l: 0 for l in range(5, L+1, 2) if u < (l-2)**2})
    actual.add((L, u, J))
    rows.append(row)
assert actual == expected and len(rows) == len(expected)
assert sorted(rows) == sorted((Path("..") / "out_s1_ALL.txt").read_text().splitlines())
print(len(expected), "jobs, all transcripts equal and hit counts zero")
