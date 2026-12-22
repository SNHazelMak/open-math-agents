"""Independent vectorized replay, synchronous rounds instead of C's in-place sweeps."""
import json
import sys
from itertools import combinations
from pathlib import Path
import numpy as np


def replay(basis):
    p = [0]
    for b in basis:
        p += [x ^ b for x in p]
    w = np.arange(65536, dtype=np.int32)
    mask = (w | (w >> 1)) & 0x5555
    wt = np.array([int(m).bit_count() for m in mask])
    reps = np.minimum.reduce([w ^ x for x in p])
    live = np.ones(len(w),bool)
    live[reps[(wt > 0) & (wt < 4)]] = False
    for r in set(reps[wt == 4].tolist()) - {0}:
        short = [a for t in (0,r) for x in p if wt[a := x ^ t] == 4]
        diag = [a ^ b for a,b in combinations(short,2) if not (mask[a] & mask[b])]
        if len(set(mask[short])) != len(short) or len(set(diag)) != len(diag):
            live[r] = False
    groups = {m:w[mask == m] for m in np.unique(mask[(wt == 4) | (wt == 5)])}
    paired = False
    while True:
        valid = live[reps]
        candidates = w[(w == reps) & valid]
        domains = {m:y[valid[y]] for m,y in groups.items()}
        for m,y in sorted(domains.items(), key=lambda item:len(item[1])):
            four = int(m).bit_count() == 4
            quota = 1 if four else 2
            if len(y) < quota or (len(p)==16 and len(y)==quota and any(z not in p for z in y)):
                return paired
            x = candidates
            ok = valid[x[:,None] ^ y].sum(axis=1) >= quota
            if paired and len(y) <= 12:
                ok[:] = False
                for u in y:
                    for v in domains[m ^ 0x5555] if four else y[y > u]:
                        if not valid[u ^ v]:
                            continue
                        found = valid[x ^ u] & valid[x ^ v]
                        if four:
                            found &= valid[x ^ u ^ v]
                        ok |= found
                        if ok.all():
                            break
                    if ok.all():
                        break
            if not ok[0]:
                return paired
            candidates = x[ok]
        if len(candidates) == live[reps == w].sum():
            if paired:
                raise AssertionError("frame survived")
            paired = True
        live[:] = False
        live[candidates] = True


if __name__ == "__main__":
    rows = {r["frame"]:r for r in map(json.loads,Path(__file__).with_name("ledger.jsonl").read_text().splitlines())}
    for key in sys.argv[1:]:
        assert rows[key]["stage"] == "paired" and rows[key]["result"] == "filter"
        assert replay(rows[key]["basis"])
        print(key,"paired exclusion confirmed")
