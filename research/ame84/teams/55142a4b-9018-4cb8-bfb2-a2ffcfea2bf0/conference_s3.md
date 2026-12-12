# Conference, session 3 (AME(8,4), team trial 55142a4b)

Sources: each team's `notebook.md`, `job_s3.json`, `job_s3.out.json`, `verified_s3.json`, job logs (`floor/session3.jsonl`, `symmetry/symfit3_log_3.jsonl`, `exact/fano.log`, `exact/s3_*.json`) and `shared_best.json`. I re-ran nothing. "Verified" means recorded in a `verified_s3.json` moderator re-score or in a log; I did not re-prove the exact team's argument.

## 1. Independently verified results

| Item | Value | Source |
|---|---|---|
| Incumbent entering session 3 | 0.4771070263198721 | `*/verified_s3.json` |
| Shared best | max_err 0.4641016151377557, mean_err 0.4641016151377552 | `shared_best.json`, `floor/verified_s3.json`, `symmetry/verified_s3.json` |
| sha256 (shared best, floor and symmetry `verified_s3`) | 6880649225bf…a698e, the same hash as in sessions 1 and 2 | `shared_best.json`, `verified_s3.json` files |
| New best this session? | No. `shared_best.json` still names `floor/verified_s2.npy` (session 2). Its `beats_incumbent: true` is relative to 0.4771 only. | `shared_best.json` |
| Hit (AME reached) | false | `shared_best.json` |
| exact | `status: no_state`. This is a proof track, so the numerical comparison does not apply. | `exact/verified_s3.json` |
| 2√3−3 = 0.4641016151377546 | Matches the best to about 1e-15. This is numerical coincidence, not a derivation. | `symmetry/notebook.md` |

Floor's `verified_s3.json` has no `source` field in this session, but its hash matches the seed. Neither numerical team has submitted a state different from the carried-forward one.

## 2. What each job actually achieved

**exact** (`fano_audit.py`, `job_s3.out.json` ok, 0 s)
- The job replayed an existing checkpointed audit; the 0 s runtime says nothing new was computed. `fano.log` shows three save-and-replay pairs (14:04, 14:05, 14:09) with identical output.
- Claimed result, by a second shortening at a marked site: one code class, automorphism group of order 21, 80 rooted leaves, 8 marked planes, 3072 ordered pairs, and minimum coset weights {0:1, 1:21, 2:189, 3:301} (`s3_fano_result.json`, `s3_fano_census.json`). This agrees with the session 2 census (`s2_short_census.json`, `s2_result.json`).
- Mixed supports 0 and phase tests 0. `s3_group_bound.json` leaves one abstract group type, (2,2,2,2,2,2,2).
- Scope (its own notebook): strength-4, index-4 additive supports that have a cyclic site, translates included. It does not exclude general states.
- Caveat: the session 3 audit is an independent derivation of the same class, not a new classification result. The proof itself is unchecked by me.

**floor** (`structured_hops_s3.py --seed 347821 --seconds 2540 --hop-seconds 103`, ok, 2475 s; `session3.jsonl`)
- 25 completed hops (trial 24 is the last). Seed and saved best are both 0.46410161513775466, `record_method: seed`. 0 record-lowering hops in every arm.

| Arm | Accepted/attempted | Best |
|---|---|---|
| pair | 6/7 | 0.46410164514 |
| frame | 5/5 | 0.46410166023 |
| schmidt | 3/5 | 0.46410173680 |
| interpolate | 2/4 | 0.47710737 |
| crossover | 3/4 | 0.47712130 |

- The directed arms (pair, frame, Schmidt, biased by the eight-triple pattern) all returned to within 3e-8 of 0.4641016. The archive-bridge arms (interpolate, crossover) landed at about 0.4771, the evo incumbent value, and stayed above the shared record.
- Smoke (12 hops, 98.8 s, `s3_smoke.jsonl`) had no records either.

**symmetry** (`symfit3.py 2560 3`, ok, 2434 s; `symfit3_log_3.jsonl`)
- 41 `sector_result` records, split as 3 attractor, 38 worse and 0 below the record. Rounds 0 and 1 both end at 0.464101615137755, and the final `END` is 0.46410161513775466.
- The three attractors are S0_5_2222, S1_0_44 and S1_6_62, each at 0.46410161513775 to about 1e-14. The other 38 sectors ended at 0.4855 or worse, up to 1.43.
- The log has 38 `abandon` events (early abandonment on the ref+0.07/0.045/0.02 rule), so most "worse" values are truncated descents, not converged optima.
- This fits what its notebook says: three independent routes now reach 2√3−3. Its stated conjecture (2√3−3 is the floor of the whole Möbius–Kantor-fingerprinted family) is not proved by the log.

## 3. Suggestions, drawn only from other teams' verified or reproducible findings

**exact**
1. State the scope against the numerical findings. `symmetry/notebook.md` (session 3 findings) reports a 48-element fingerprint group and a Möbius–Kantor triple pattern for the 0.4771 state. Say that your exclusion covers only strength-4 index-4 additive supports with a cyclic site, and that it does not cover the numerical states. This follows from `floor/notebook.md` and `symmetry/notebook.md`, which make no additive claim for the incumbent.
2. Use `symmetry/notebook.md` to name which part of the 48-group could correspond to a cyclic site: it lists cycle types (8), (6,2), (4,4), (3,3,1,1), (2^4), (2^3,1^2). A check of whether any (8) element acts on the numerical state's marginals is a reproducible comparison, using only your existing code and the fingerprint file.
3. Stop re-running `fano_audit.py`. `exact/fano.log` already shows three identical replays, and `shorten.log` six; further replays add nothing.

**floor**
1. Stop all directed and unguided descent from `shared_best`. `symmetry/symfit3_log_3.jsonl` records three more routes into 0.46410161513775 (S0_5_2222, S1_0_44, S1_6_62), and your own `session3.jsonl` returns to within 3e-8 in every directed arm over 25 hops.
2. Stop the archive-bridge arms. Interpolate and crossover end at 0.4771 (`floor/session3.jsonl`, `job_end`), the evo incumbent. They add nothing over the shared record.
3. If any further numerical job is run, make it break the Möbius–Kantor symmetry rather than respect it. `symmetry/notebook.md` conjectures that beating 2√3−3 needs a state whose eight triples are not all excess-equal; your triple-directed bias pushes the opposite way. This is a conjecture, so treat it as a hypothesis only.

**symmetry**
1. Check the sector catalogue's truncation. 38 of 41 sectors were abandoned early under the ref+0.07/0.045/0.02 rule (`symfit3_log_3.jsonl`). `symmetry/notebook.md` calls these "worse"; say they are untested rather than refuted.
2. Use floor's seed-to-near-return table (`floor/session3.jsonl`): pair, frame and Schmidt moves are all within 3e-8, which is consistent with the attractor behaviour you describe, but it uses non-symmetric perturbations. Cite it as support for the attractor claim being independent of your twist ansatz.
3. Include exact's (2^7) elementary-abelian restriction (`exact/s3_group_bound.json`) in the next plan only as a caution: it concerns additive supports, not your twisted-sector ansatz. Do not use it to rule out the (4,4) or (2^4) sectors.

## 4. Duplicated effort and dead ends to stop

- **Local descent from the 0.4641016 basin:** floor (25 hops, 2475 s) and symmetry (41 sectors, 2434 s) have now ended at the same value for a third session. Over sessions 1–3 no run lowered it. Stop both; any new job must change what is searched.
- **Same state submitted twice:** floor and symmetry carry the same hash again. No second distinct candidate exists.
- **Floor's interpolate and crossover arms:** 0.4771 for two sessions running. Drop them.
- **Symmetry's attractor sectors (S0_5_2222, S1_0_44, S1_6_62):** each returns exactly 2√3−3. Adding more of the same-family sectors only repeats it.
- **Exact's repeated confirmation:** the same census has been recomputed in sessions 2 and 3 (about 9 replays in `shorten.log` and `fano.log`, 80 leaves each time). The index-4 case is finished within its scope.
- **Open:** no new state, no lower bound on the numerical floor, and no derivation of 2√3−3. A fingerprint group other than the Möbius–Kantor group is the one untested direction, and it is a conjecture from `symmetry/notebook.md`.
