"""Graph-basis operators for literal-sector primal discovery, no SDP code."""
import os
from pathlib import Path
import sys

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "qed" / "l3-certified-53689d8c" / "C3"))
from row_barrier_gpt62astra_r2 import tv, frames, sp

I = np.arange(65536, dtype=np.int32)
COUNT = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)
WT = COUNT[(I | (I >> 1)) & 0x5555]
CASES = {(s,): c for s, c in tv.SINGLES.items()} | tv.PAIRS
FRAMES = np.array(frames())


def graph_data(code):
    rows = tv.matrix(code)
    bits = tv.graph_phases(rows)
    ga, gb, ha, hb, v, adj = tv.twist(rows, bits, 3)
    g = ga | (gb << 8)
    ax = sum((COUNT[I & r].astype(np.int32) % 2) << j for j, r in enumerate(rows))
    shifts = I[(tv.pi(I) == I) & (COUNT[I & g] % 2 == 0)]
    assert len(shifts) == 8
    bas = []
    span = [0]
    for s in shifts:
        if s not in span:
            bas.append(int(s))
            span.extend([int(s) ^ x for x in span])
    logz = sum((COUNT[I & s] % 2) << j for j, s in enumerate(bas))
    cnt = np.empty((8, 8), int)
    for t, b in enumerate(span):
        counts = np.bincount(logz[WT[I | (ax ^ b)] <= 4], minlength=8)
        cnt[t] = counts
    cnt[0, 0] -= 1
    low = np.flatnonzero((WT[I | ax] <= 4) & (I != 0))
    return rows, np.frombuffer(bits, np.uint8), ax, shifts, (ga, gb, ha, hb, int(v), adj), low, cnt


if __name__ == "__main__":
    for tag, code in CASES.items():
        _, _, _, _, _, _, cnt = graph_data(code)
        print(tag, "bad anchor", cnt[0, 0], "logical no-low cosets", int((cnt == 0).sum()),
              "wt<=4 nontrivial in base graph", cnt[0].sum(), "diag cosets", cnt[0])
