"""Screen cyclic binary graphs for feasibility of I0 (discovery, not a no-go)."""
import sys
from pathlib import Path

import numpy as np

old = Path(__file__).resolve().parents[2] / "twisted-44-nogo-96644ba6" / "L3"
sys.path.insert(0, str(old))
from transport_binary_r1 import REPS, det, graph


def main():
    rng = np.random.default_rng(53689)
    counters = {}
    omit = ("0136", "0145")
    for batch in range(8):
        x = rng.bit_generator.random_raw((30, 4096))
        A = graph(x)
        mask = x[4] | x[6] | x[11] | x[13]
        for rep in REPS:
            if rep not in omit:
                mask &= det(A, rep)
        if mask.any():
            fails = [det(A, rep) for rep in omit]
            for b0 in (0, 1):
                for b1 in (0, 1):
                    m = mask & (fails[0] if b0 else ~fails[0]) & (fails[1] if b1 else ~fails[1])
                    nz = np.flatnonzero(m)
                    if len(nz):
                        j = nz[0]
                        k = (int(m[j]) & -int(m[j])).bit_length()-1
                        key = (b0, b1)
                        if key not in counters:
                            print("unverified lead", key,
                                  "".join(str(int(v[j]) >> k & 1) for v in x))
                        counters[key] = counters.get(key, 0) + sum(int(w).bit_count() for w in m)
    print("seed=53689; draws=", 8*4096*64, "I0 passing counts by extra successes:", counters)


if __name__ == "__main__":
    main()
