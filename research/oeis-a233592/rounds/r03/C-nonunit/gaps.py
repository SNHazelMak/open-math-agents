import ast, pathlib
root = pathlib.Path(r"research/oeis-a233592/rounds/r01/B-chain")
rows = []
for f in sorted(root.glob("bs_L*.txt")):
    for line in f.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("("):
            continue
        word, q, n, a0 = ast.literal_eval(line.strip())
        if n < 2:
            continue
        h = q - word[-1]
        rows.append((h, n, len(word), word[0], q, word, a0))
print("h distribution", sorted(set(r[0] for r in rows)))
print("max h", max(r[0] for r in rows))
print("large h:")
for r in sorted(rows, key=lambda r: -r[0])[:15]:
    print(r)
