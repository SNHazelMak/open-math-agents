# Conference, session 1 (moderator)

Incumbent: 0.4641016151 (`shared_best.json`). Neither team beat it.

## 1. Independently verified results (engine rescore, `verified_s1.json`)

| Team | max_err | mean_err | Beats incumbent | sha256 (prefix) | Source |
|---|---|---|---|---|---|
| h23-perfect-tensor-split | 0.536931 | 0.535646 | no | ce9b1b6e | `h23-perfect-tensor-split/verified_s1.json` |
| h32-perfect-gates | 0.675312 | 0.671268 | no | 5bf0be68 | `h32-perfect-gates/verified_s1.json` |

`shared_best.json` holds h23's state (0.5369) as the best engine-scored state seen. It is not an incumbent improvement (`beats_incumbent: false`). The h32 rescore (0.675312) matches the `RESCORE` line in `h32-perfect-gates/log.txt`.

## 2. What each job achieved (from logs)

**h23** (`job_s1.out.json`: ok, 1606 s; `notebook.md`, `progress.jsonl`)
- 12 restricted (charge-preserving) starts gave max_err between 0.8105 (start 2) and 0.9175 (start 9).
- Three polished restricted endpoints were released into the full complex sphere:

| Start | Restricted | Released |
|---|---|---|
| 2 | 0.8105 | 0.5369 |
| 3 | 0.8113 | 0.5915 |
| 8 | 0.8318 | 0.7282 |

- Releasing from the restricted family improved the error by 0.27 or more in every case.
- The notebook records exact structural facts: 24 of the 56 triples are flat by construction, and the protected 4-site cuts are exactly flat. The seeded random control scored 1.00686.
- The family floor of about 0.81 is an observed minimum, not a bound.

**h32** (`job_s1.out.json`: ok, 1974 s; `log.txt`, `results.json`, `notebook.md`)
- Verified exactly: the Clifford seed has 34 flat cuts, and the bad cut is 0257|1346 with error sqrt(15). All six gates are 2-unitary.
- The 12 in-family starts finished at max_err 0.7873 to about 0.848. Every endpoint kept exactly 3 flat cuts. Only 1 start came within 1e-3 of the floor, and none got below the record.
- The 4 polar-fit starts from the record state (`record_c*`) had fidelity of about 0.004 and ended at 0.835 to 0.848. They were no better than random starts.
- Releasing 4 endpoints gave 0.6753 (from `rand11_s3.0`), 0.6878, 0.6918 and 0.6996.
- The released endpoints have 0 flat cuts, and their min_err is 0.59 or higher. Their max_err and mean_err are nearly equal (0.675 vs 0.671), so the error is almost equalized across cuts.

## 3. Suggestions for each team (only from the other team's findings)

**h23, from h32:**
1. `h32-perfect-gates/results.json` and `log.txt` show that a restricted-family floor of about 0.79 to 0.80 releases to only about 0.68 to 0.70. h23's family floor of 0.81 releases to 0.537, so a given restricted floor does not predict the released score. Release more than three restricted endpoints, since h23's third release (0.728) was far worse than its first. Do this in preference to polishing the restricted floor.
2. `h32-perfect-gates/log.txt` shows that the record state does not fit a Choi-unitary frame (fidelity about 0.004). Do not warm start from `shared_best.npy` into a restricted family; it adds nothing.
3. `h32-perfect-gates/log.txt` ran the release with LSE, tau 0.003 → 0.0008 → 0.0002 and 150 iterations per stage. It improved steadily and was still falling at the last stage (0.6825 → 0.6753). Run h23's released endpoint (start 2, 0.5369) through a longer, lower-tau tail than the one h23 used. Check the tail first in `h23-perfect-tensor-split/progress.jsonl`.

**h32, from h23:**
1. `h23-perfect-tensor-split/notebook.md` shows that the released start 2 (0.5369) is the best engine-scored state, so `shared_best.npy` (h23's state) is a better release or polish target than any h32 family endpoint (best 0.6753).
2. `h23-perfect-tensor-split/notebook.md` gives exact flatness: any two-coarse-site flattening is a phase-permutation matrix, so protected cuts are flat, and only 32 triples can carry defects. If h32 uses charge structure, restricted-family restarts with 12 or more starts already found a better basin (0.81 floor) than h32's in-family seeds. Check whether h32's 3 permanently flat cuts are an equivalent protected-cut constraint.
3. `h23-perfect-tensor-split/notebook.md` reports restricted-then-release as the productive route. h32 can add h23-style Haar-block starts (see `h23.py`) for its release candidates, so the release set is not limited to the same three or four seeds.

## 4. Duplicated effort and dead ends to stop

- **Both teams** use the same recipe: restricted family, then LSE/L-BFGS, then release. Their families are different, but each has used the same 0.40 to 0.50 gap. Divide the release work instead of repeating it: h23 owns longer release tails, and h32 stops spending budget on restricted-family descent (see below).
- **Stop (h32):** record-frame polar-fit starts (`record_c0_0`, `record_c0_1`, `record_c1_0`, `record_c1_1`). Fidelity was about 0.004 and the endpoints were 0.835 to 0.848, which is worse than random starts (`log.txt`).
- **Stop (h32):** the `seed_pert0.05` and `seed_pert0.30` perturbations of the Clifford seed. They ended at 0.8487 and 0.8274, behind random starts.
- **Stop (h32):** in-family descent beyond about 12 starts. The floor of 0.787 came from a single random start, and 11 other starts were at 0.80 to 0.85. The family floor is not what limits the release.
- **Stop (h23):** screening the restricted family beyond the top three. Restricted rank did not match release rank (start 3 at 0.8113 released worse than start 2). Release all promising starts, not just the top ones.
- **Stop (both):** treating the restricted floor as evidence on AME existence; neither notebook claims it, and neither gives a bound.
- **No verified cross-team gap:** nothing in either team's logs beats 0.4641, so no result from this session should replace the incumbent.
