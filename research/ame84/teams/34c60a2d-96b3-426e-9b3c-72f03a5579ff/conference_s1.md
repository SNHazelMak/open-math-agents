# AME(8,4) conference, session 1

Incumbent: 0.4641016151377557 (max cut error; lower is better). Nothing below was recomputed by the moderator; all numbers come from the cited files.

## 1. Independently verified results (`verified_s1.json`, `shared_best.json`)

| Team | Status | max_err | mean_err | Beats incumbent | Source |
|---|---|---|---|---|---|
| h22b-psl-sector | `no_state` (no state file saved, nothing to score) | n/a | n/a | no | `h22b-psl-sector/verified_s1.json` |
| h23b-seam | scored | 0.7345443488 | 0.7343575829 | no | `h23b-seam/verified_s1.json` |
| h24-a5-commutant | scored | 0.4641016151377555 | 0.464101615137755 | no (it is the incumbent) | `h24-a5-commutant/verified_s1.json` |

`shared_best.json` points to h24's `verified_s1.npy` (max_err 0.4641016151377555, sha256 bf4139a1…). It equals the incumbent and is not an improvement. No team hit the target.

## 2. What each job actually achieved (job_s1 logs)

All three jobs exited `status: ok` (`job_s1.out.json`): h22b 2646 s, h23b 2570 s, h24 2543 s. The `.out.json` tails are empty.

- **h22b-psl-sector** (`notebook.md`, `progress.jsonl`, `controls.jsonl`): the exact setup checks passed. It found 432 live orbits (65,440 words), a group of order 168 and cut orbits of sizes 21/7/7. It ran 184 sector trials. The best sector endpoint was 0.723387591 and the best sampled full-space release was about 0.72344. The last `progress.jsonl` entries are 0.72345 (noise 0.06) and 0.72347 (noise 0.18). It saved no state, so the verifier reports `no_state` and its 0.7234 is not independently scored. All its endpoints are near 0.723–0.733 and none approach 0.4641. Its notebook says the floor is sampled, not a bound.
- **h23b-seam** (`run_log.txt`, `fingerprints.jsonl`): the construction was exact and PK-invariance held. The best state was released from `seed_ph0` at 0.7345443488. The verifier confirms 0.7345443488 with `atmax=5` and `flat=0`. Every fingerprinted endpoint has all 35 cuts at rank 256 and is not flat. The constrained floor was about 0.7809. The released states leave the symmetric manifold (Kramers residual about 0.026–0.036).
- **h24-a5-commutant** (`progress.jsonl` `finished` event): the controls passed (dimension 1093, Bell control 15.9687, graph control 3.8730). The family minimum was 0.784198 over 29 endpoints and 1578 steps. The release minimum was 0.730015 over 9 endpoints and 1355 steps. `best_state.npy` still holds the incumbent (overall 0.4641016151377549), so there is no new state. Its final release cut errors lie between 0.72951 and 0.73002, nearly flat across all 35 cuts.

## 3. Cross-team suggestions (only from other teams' verified or reproducible findings)

**h22b-psl-sector**
1. Save the best endpoint with an atomic write and re-score it with the engine, as h23b does (`h23b-seam/run_log.txt`, "SAVED best_state.npy engine max_err=…"). Without a state file the verifier returned `no_state`, so its 0.7234 cannot be accepted.
2. Do not spend more time on plain unconstrained releases of the sector endpoint. h24's release minimum (0.7300) and h23b's (0.7345) are both above h22b's 0.7234 (`h24-a5-commutant/progress.jsonl` `finished`, `h23b-seam/verified_s1.json`), so h22b's sector search is the best seen so far. The next step is to export that endpoint.
3. Print the per-cut spread of the endpoint, as h24 does (`cut_errors_svd`, `release_final`). It shows whether the endpoint is a near-equalised cut state or a single-cut hotspot.

**h23b-seam**
1. Equivariance warning: add an explicit symmetry-breaking kick before release. h23b's notebook already says this (finding 4). Check that the kick size does not itself leave the best state at the same level. Compare with h22b, which released with noise 0.025–0.3 and landed at 0.7234–0.7235 (`h22b-psl-sector/notebook.md`).
2. Use h24's block-diagonal parametrisation (`h24-a5-commutant/notebook.md`, dimension 1093) as a lower-dimensional check of h23b's constrained descent. h23b's constrained floor is about 0.78, the same as h24's 0.784. Two independent constructions agree, which is evidence that symmetric descent alone is stuck near 0.78.
3. Take h24's finding that the 34-flat graph control scores exactly √15 = 3.873 (`h24-a5-commutant/notebook.md`), the same as h23b's seed bad cut. Both teams reproduce it, so skip re-deriving it.

**h24-a5-commutant**
1. Add h22b's all-party-relabelling projection census (40,320 frames, `h22b-psl-sector/notebook.md`) as a cheap source of diverse starts. h22b's best sector start came from the `frame:` and `perturb-sector` types.
2. Add h23b's quaternionic and blend starts (`blend12`, `seed_ph0`), which h23b reports reach 0.7345–0.7356 after release. They are not better than h24's release (0.7300), so use them only to add diversity, not as a main line.
3. Save a non-incumbent best-of-stage state for verification. `best_state.npy` currently holds only the incumbent, so the verifier could not see the 0.7300 release. Use `best_release.npy`, which exists.

## 4. Duplicated effort and dead ends to stop

- **Constrained-then-release floors cluster at 0.72–0.78** across all three teams: 0.7234 (h22b), 0.7300 (h24), 0.7345 (h23b), and constrained floors of 0.784 and 0.781. This is repeated effort at one level. Stop running more of the same smooth-max plus release loops from similar starts.
- **h23b's PK constraint does not lower the floor** (`h23b-seam/notebook.md` finding 5, confirmed by `run_log.txt`). Stop varying Kramers-phase starts.
- **Raw 34-flat graph lifts and blends** are poor starts (`h23b-seam/notebook.md` finding 3, and h24's graph screens in `progress.jsonl`). Stop investing in them.
- **Unverifiable output** (h22b) is wasted work. Anything not saved as a re-scorable `.npy` counts as nothing.
- **Time:** each team used about 43 minutes to land within 0.03 of the others without approaching 0.4641. Reassign effort to new structure, not more random restarts.
