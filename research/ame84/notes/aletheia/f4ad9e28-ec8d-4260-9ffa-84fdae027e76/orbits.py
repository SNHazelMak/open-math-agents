"""Affine eight-word orbits after a Hadamard on each high bit; no phase rounding."""
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np

W = np.arange(65536, dtype=np.int32)
pop = np.array([int(i).bit_count() for i in W], dtype=np.int8)
weight = pop[(W | W >> 1) & 0x5555]
rot = ((W & 0x3f3f) << 2 | (W & 0xc0c0) >> 6) ^ 0x0202
lifts = [W]
for _ in range(7):
    lifts.append(rot[lifts[-1]])
turns = np.stack(lifts)
assert np.all(turns[4] == (W ^ 0xaaaa)) and np.all(rot[turns[-1]] == W)
canon = turns.min(axis=0)
all_reps = W[canon == W]
good = all_reps[(weight[turns[1:, all_reps] ^ all_reps].min(axis=0) > 4)]
gen = [W ^ 0xaa, W ^ 0xaa00, W ^ 0x55, W ^ 0x5500,
       W ^ ((W << 1) & 0xaa), W ^ ((W << 1) & 0xaa00),
       W >> 8 | ((W & 255) << 8), (rot & 255) | (W & 0xff00),
       ((W & 0xc0c0) >> 4) ^ ((W & 0x0c0c) << 4) ^ (W & 0x3333) ^ 0xa8a8]


def group(R):
    for g in gen:
        assert np.array_equal(g[rot], rot[g]) or np.array_equal(g[rot], turns[-1, g])
    idx = np.full(65536, -1, dtype=np.int32)
    idx[R] = np.arange(len(R))
    actions = [idx[canon[g[R]]] for g in gen]
    assert min(a.min() for a in actions) >= 0
    gp = {}
    stack = [idx[R]]
    while stack:
        a = stack.pop()
        k = a.tobytes()
        if k not in gp:
            gp[k] = a
            stack.extend(h[a] for h in actions)
    return np.stack(list(gp.values()))


def spectrum(R):
    s = W[(weight <= 4) & (pop[W & 0xaaaa] % 2 == 0)]
    s = s[(turns[:4, s] ^ turns[:4, :1]).min(axis=0) == s]
    t = sum(1-2*(pop[s[:, None] & x] & 1) for x in turns[:4, R])
    live = np.any(t != 0, axis=1)
    return s[live], t[live]


def compatible(R, i):
    ok = (weight[turns[:, R] ^ R[i]].min(axis=0) > 4)
    ok[i] = True
    return np.flatnonzero(ok)
