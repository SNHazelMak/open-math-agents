import re
from collections import Counter

path = r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\aletheia\g12\N1_check_cover64.out"
text = open(path, encoding="utf-8", errors="replace").read()
m = re.search(r"fates rec\(\s*big := (\d+),\s*dead := (\d+),\s*node := (\d+)", text)
print("summary", m.groups() if m else None)

def split_top(s):
    items, depth, start = [], 0, None
    for i, ch in enumerate(s):
        if ch == "[":
            if depth == 0:
                start = i
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0 and start is not None:
                items.append(s[start:i + 1])
                start = None
    return items

first, second, pairs = Counter(), Counter(), Counter()
nbig = 0
for block in text.split("SURVIVOR")[1:]:
    if 'fate := "big"' not in block:
        continue
    km = re.search(r"keys := \[(.*)\]\s*,\s*level", block, re.S)
    if not km:
        print("NO KEYS")
        continue
    keys = split_top(km.group(1))
    orders = [int(re.match(r"\[\s*(\d+)", k).group(1)) for k in keys]
    nbig += 1
    if len(orders) >= 2:
        first[orders[1]] += 1
    if len(orders) >= 3:
        second[orders[2]] += 1
        pairs[(orders[1], orders[2])] += 1
print("big", nbig)
print("first", sorted(first.items()), "n", sum(first.values()))
print("second", sorted((o, c, o.bit_length() - 1) for o, c in second.items()))
print("pairs", sorted(pairs.items()))

qtypes = Counter()
for block in text.split("SURVIVOR")[1:]:
    if 'fate := "big"' not in block:
        continue
    m = re.search(r"\[ 64, (\d+), \[ 8, (\d+) \] \]", block)
    if not m:
        print("miss header")
        continue
    qtypes[int(m.group(2))] += 1
print("big Q-id counts", dict(qtypes), "n", sum(qtypes.values()))

lam_path = r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\aletheia\g12\N1_check_lambda64.out"
lam = open(lam_path, encoding="utf-8", errors="replace").read()
rows = re.findall(
    r"\[ 64, (\d+) \] Q=\[ 8, (\d+) \] \|Lambda\| over its covers:\s*\[([\d,\s]+)\]",
    lam,
)
split = Counter()
for gid, qid, vals in rows:
    for v in vals.split(","):
        if v.strip():
            split[(int(qid), int(v.strip()))] += 1
print("lambda rows", len(rows), "superset", dict(split), "total", sum(split.values()))

assert len(rows) == 30, len(rows)
assert sum(split.values()) == 142, sum(split.values())
print("sources", len(set(r[0] for r in rows)))
print("ASSERTS OK")

