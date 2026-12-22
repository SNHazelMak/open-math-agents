"""Coverage and tag summary for the order-256 residual scan."""
from collections import Counter
from pathlib import Path

here = Path(__file__).resolve().parent
ids = []
for line in (here / "O4r_256.txt").read_text().splitlines():
    if line.strip():
        ids.append(int(line.split()[0]))
print("input", len(ids), "unique", len(set(ids)))

rows = {}
tags = Counter()
bad = []
for part in range(4):
    path = here / f"O4r_256_p{part}.out"
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line or line.startswith("#"):
            if "DONE" in line:
                print("done", part, line)
            continue
        bits = line.split()
        i = int(bits[0])
        tag = bits[3] if len(bits) > 3 else bits[-1]
        tag0 = tag.split(":")[0]
        if i in rows and rows[i][0] != tag0:
            bad.append((i, rows[i], tag0))
        rows[i] = (tag0, line)
        tags[tag0] += 1

missing = [i for i in ids if i not in rows]
print("decided", len(rows), "missing", len(missing))
print("tags", dict(tags))
print("conflicts", bad[:10], "count", len(bad))
print("hits", [rows[i][1] for i in rows if rows[i][0] == "HIT"])
print("errors", [rows[i][1] for i in rows if rows[i][0] == "ERROR"][:20])
print("surv", sum(1 for t, _ in rows.values() if t == "SURV"))
