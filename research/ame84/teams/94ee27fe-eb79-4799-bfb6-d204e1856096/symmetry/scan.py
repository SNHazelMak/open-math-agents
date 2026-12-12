"""Scan discrete twists D (12th roots) for h6 and g3: subspace dims per mu and Lemma 1.1 filter."""
import itertools
import json
import numpy as np
from twist import *

pats = {"I": [0, 0, 0, 0], "Z2": [0, 0, 6, 6], "Z2b": [0, 0, 0, 6], "clk": [0, 3, 6, 9], "w": [0, 0, 4, 8],
        "w2": [0, 4, 8, 8], "w3": [0, 0, 0, 4]}
mus = np.exp(2j * np.pi * np.arange(72) / 72)
rows = []
cands = []
for a, b in itertools.product(pats, pats):
    cands.append(("h6", H6, {0: pats[a], 4: pats[b]}, f"h6 6cyc={a} 2cyc={b}"))
for a, b in [("Z2", "I"), ("clk", "I"), ("clk", "clk"), ("Z2", "Z2"), ("w", "I"), ("w", "w"), ("clk", "Z2")]:
    cands.append(("g3", G3, {0: pats[a], 1: pats[a], 4: pats[b], 6: pats[b]}, f"g3 cyc={a} fix={b}"))
for name, pi, Dk, label in cands:
    if all(not any(v) for v in Dk.values()):
        continue
    rd = {s: np.exp(2j * np.pi * np.array(k) / 12) for s, k in Dk.items()}
    orb = Orbits(pi, rd)
    for j, mu in enumerate(mus):
        sp = orb.subspace(mu)
        if sp.dim == 0:
            continue
        fails = lemma11_violations(pi, rd, mu)
        rows.append({"label": label, "pi": name, "D": {str(s): k for s, k in Dk.items()}, "mu": j, "dim": sp.dim,
                     "lemma11_ok": not fails})
ok = [r for r in rows if r["lemma11_ok"]]
print("total", len(rows), "lemma11-pass", len(ok))
for r in ok:
    print(json.dumps(r))
json.dump(rows, open("scan.json", "w"))
