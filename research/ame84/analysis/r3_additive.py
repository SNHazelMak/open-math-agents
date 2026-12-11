"""STRUCTURE round 3: does an additive (F2-linear) code D in F4^8 with |D| = 2^7 and min distance 5 exist?
If yes, C = D^perp (|C| = 2^9) is an OA(512,8,4,4) of index 2; MacWilliams then forces A_1..3 = 0 only if d(C) >= 4,
in which case A_4 = 70 and every 4|4 flattening of a C-supported state splits into 128 disjoint K_{2,2} blocks.
Search: randomized backtracking over F2-generators (vectors in F2^16 = F4^8 as bit pairs), keeping all span words weight >= 5.
Cost: each candidate check = 2^k XORs; budget-capped at ~40 s."""
import time
import numpy as np
rng = np.random.default_rng(1)
W = np.array([sum(((v >> (2 * i)) & 3) != 0 for i in range(8)) for v in range(1 << 16)])
good = np.nonzero(W >= 5)[0]
t0 = time.time(); best = 0; found = None; tries = 0
while time.time() - t0 < 40 and found is None:
    tries += 1
    span = np.array([0]); gens = []
    cand = rng.permutation(good)
    for v in cand:
        new = span ^ v
        if W[new].min() >= 5:
            gens.append(int(v)); span = np.concatenate([span, new])
            if len(gens) == 7:
                found = gens; break
    best = max(best, len(gens))
print('tries %d, best F2-dim reached %d, found=%s (%.1fs)' % (tries, best, found, time.time() - t0))
if found:
    np.save('analysis/r3_add_8_7_5.npy', np.array(found))
