"""Skeptic round 6: independent recomputation of the (8,4) cut errors (SVD Schmidt spectra, not engine.core)."""
import itertools

import numpy as np

CASES = [("20261210-013736_r6s1", 0, 0.5059005532295359), ("20261210-105948_r6s2", 1, 0.6195103229885818)]

for run, s, rep in CASES:
    psi = np.load(f"runs/{run}/state_n8_d4_s{s}.npy").astype(np.complex128)
    print(run, "norm", np.linalg.norm(psi), "nnz", int((abs(psi) > 1e-12).sum()))
    psi = psi / np.linalg.norm(psi)
    errs, mins = [], []
    for S in itertools.combinations(range(8), 4):
        if 0 not in S:
            continue
        Sc = [i for i in range(8) if i not in S]
        lam = np.linalg.svd(psi.transpose(list(S) + Sc).reshape(256, 256), compute_uv=False) ** 2
        errs.append(np.sqrt(((256 * lam - 1) ** 2).sum() / 256))
        mins.append(256 * lam.min())
    errs = np.array(errs)
    print(" max", errs.max(), "reported", rep, "min", errs.min(), "2sum", 2 * (errs ** 2).sum(), "min256lam", min(mins))

# r6s2 (8,4) trajectories: internal best_max_err vs engine final_max_err (normalisation bug in hash 58d00d8a5b)
import json
for s in (0, 1):
    rows = [json.loads(l.replace("NaN", "null").replace("Infinity", "1e300"))
            for l in open(f"runs/20261210-105948_r6s2/traj_n8_d4_s{s}.jsonl")]
    print("r6s2 seed", s, "logged best", rows[-1]["best_max_err"],
          "NaN max_err lines", sum(r["max_err"] is None for r in rows), "/", len(rows))
