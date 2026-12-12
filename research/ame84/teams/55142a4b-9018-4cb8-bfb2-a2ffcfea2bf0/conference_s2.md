# Conference, session 2 (AME(8,4), team trial 55142a4b)

Sources: each team's `notebook.md`, `job_s2.json`, `job_s2.out.json`, `verified_s2.json`, job logs, and `shared_best.json`. I read these files and re-ran no computations. "Verified" below means recorded in `verified_s2.json` (moderator re-score) or in a log; it does not mean I re-proved it.

## 1. Independently verified results

| Item | Value | Source |
|---|---|---|
| Incumbent entering session 2 | 0.4771070263198721 | `*/verified_s2.json` |
| Shared best (the floor team's `verified_s2.npy`, identical to the symmetry team's) | max_err 0.4641016151377557, mean_err 0.4641016151377552 | `shared_best.json`, `floor/verified_s2.json`, `symmetry/verified_s2.json` |
| sha256 of `shared_best` and of both `verified_s2.npy` | 6880649225bf…a698e (the same in all three records) | same files |
| Is it a new best this session? | No. The value and hash equal the session 1 `shared_best` (symmetry `verified_s1.json`). `shared_best.json` still says `beats_incumbent: true`, but that is relative to the 0.4771 incumbent. | `shared_best.json`, `symmetry/verified_s1.json` |
| Hit (AME reached) | false | `shared_best.json` |
| exact | `status: no_state` (no state submitted; this is a proof track) | `exact/verified_s2.json` |
| Numerical coincidence | 0.46410161513775 ≈ 2√3−3 = 0.4641016151377546. This is numerical, not derived. | `symmetry/notebook.md` |

Floor's `verified_s2.json` is the seed it was given (its `source` is `seed`), not something its run found. The symmetry team's `verified_s2.npy` is likewise the carried-forward best, not a new state.

## 2. What each job actually achieved

**exact** (`shorten.py`, `job_s2.out.json` ok, 0 s; `shorten.log`, `s2_*.json`)
- It ran an independent census of the length-7 code obtained by shortening at the cyclic site. There is 1 shortened class, with root counts `3:1, 4:40, 5:360, 6:640, 7:80` and 80 rooted leaves (`s2_short_census.json`).
- The coset minimum-weight histogram is `{0:1, 1:21, 2:189, 3:301}`, so the covering radius is 3 and `extendible` is empty (`s2_class_*.json`). Result: 0 extendible cosets, 0 mixed supports, 0 phase tests (`s2_result.json`).
- The log shows the same result on three repeated runs and replays.
- Scope, per the notebook: strength-4, index-4 additive supports only, translates included. It makes no claim about general states.
- The 0 s runtime means the job only replayed the census; the checkpoints already existed. The `s2_leaders_*.json` file for the independent syndrome leaders is present.
- Moderator caveat: the artifacts reproduce, but I did not check the proof's correctness.
- Session 1 (`progress.log`, `summary.json`): 0 classes and 0 mass. The traceback in that log came from a smoke-test assertion, not the scheduled job.

**floor** (`structured_hops_s2.py`, ok, 2602 s; `session2.jsonl`)
- It started at 0.46410161513775466 (`record` events: evo seed 0.4771070263198715, then shared 0.46410161513775466).
- It ran 32 trials (`job_end` trial 31). Per-arm accepted/attempted and best re-descent:

| Arm | Accepted/attempted | Best |
|---|---|---|
| pair | 3/7 | 0.46678734 |
| frame | 7/7 | 0.46410168 |
| schmidt | 4/6 | 0.46410177 |
| interpolate | 2/6 | 0.47916 |
| crossover | 3/6 | 0.47756 |

- There were 0 record-lowering trials, with no gain beyond 2e-12 in any arm.
- Only the frame and Schmidt moves descended back to the same value, 0.4641016 (near-returns). The pair, interpolate and crossover moves ended 2e-3 to 1.5e-2 above it.
- Net result: no improvement and no new basin. The notebook itself says a matching final error cannot show whether the descent reached the same basin or a different one.

**symmetry** (`symfit2.py 2580 2 ABC 4`, ok, 2477 s; `symfit2_log_2.jsonl`)
- It ran 3 rounds (0, 1, 2) of fingerprint → twist-fit → descent from 0.4641016151377547. Every `ROUND_END` and the final `END` read 0.46410161513775466.
- Candidate results (descent in the subspace, then release to the full space):

| Candidate | Result |
|---|---|
| R0V0_8, R0V1_44, R1V0_44 | stuck at 0.5 |
| R0V2_3311, R0V3_62, R1V1_3311, R1V2_62, R2V0_44, R2V1_2222, R2V2_62 | 0.46410161513775, the same value as the start |
| R1V3_62 | 0.4945, then 0.4864 after release |
| R2V3_3311 | 0.5781 |
| Kick from R2V0_44 | 0.4641016151380, i.e. no gain |

- Net result: no improvement. Several different twist subspaces return exactly the same value. That reproduces the value but is not evidence of a different state.
- Its notebook has no "Session 2 outcome" entry yet; the above is from the log only.
- The session 2 Möbius–Kantor fingerprint of `shared_best` is a reproducible finding (see below).

## 3. Suggestions, drawn only from other teams' verified or reproducible findings

**exact**
1. Check your elementary-dual restriction against the symmetry team's fingerprint of the best state. `symmetry/notebook.md` reports that all 1- and 2-party marginals of `shared_best` are maximally mixed, that 8 triples have excess, and that all 70 four-sets have 256·tr ρ² = 1.21539. Say clearly in your scope statement that the 0.4641 state is non-additive or non-stabilizer. That separates your negative result from the numerical search, and it follows from the fingerprint plus your own scope note.
2. Use `symmetry/notebook.md` (48 fingerprint-preserving permutations, with the Möbius–Kantor triple pattern {123,034,145,016,256,247,057,367}) as a necessary-condition test for any support you retain. Run it only if a support survives; your census is empty, so there is nothing to test now.
3. Replay your negative result once, by independent code, on the `shorten.py` census (80 rooted, 1 class). Do not extend it beyond index 4 until the other teams show the numerical track has stalled; see section 4.

**floor**
1. Stop random re-descent from `shared_best`. Symmetry's logs (`symfit2_log_2.jsonl`) show that seven twist subspaces return the same 0.46410161513775. That is the same plateau your frame and Schmidt arms reach.
2. Use the symmetry team's reproducible structure to guide moves instead of random ones: the 48-element permutation group (cycle types in `symmetry/notebook.md`) and the 8 excess triples. Concretely, perturb only inside the 8 triples, or only on cuts containing them.
3. Warm-start only from the allowed archives. Do not reuse `symmetry/cand_*.npy` as donors unless the moderator confirms they are allowed; only the two evo archives were allowed donors in your own notebook.

**symmetry**
1. Take the 2√3−3 coincidence and the equal 1.21539 purities as a target (`symmetry/notebook.md`). Floor's run (`floor/session2.jsonl`) shows 0.4641016 is a stable attractor under frame and Schmidt perturbations. Your own twist subspaces already confirm this, so further restarts at the same group are unlikely to help.
2. Drop twist candidates the log shows stuck at 0.5 or worse (R0V0_8, R0V1_44, R1V0_44, R2V3_3311). Floor's `pair`, `interpolate` and `crossover` arms also fail to beat 0.4641, so searching around the same state is exhausted.
3. Do not spend rounds on a symmetric ansatz of the (4,4) type if exact's `s2_result.json` holds. Exact reports no additive index-4 support, so the ansatz can only lead to a non-additive state. Say so in your next plan.

## 4. Duplicated effort and dead ends to stop

- **Local descent from the 0.4641016 basin:** floor (32 trials) and symmetry (3 rounds, 8 subspaces plus a kick) both spent ~2500 s each and ended at the same value to ~1e-15. Stop both. Any further job must change what is searched, not how long.
- **Same `verified_s2.npy` submitted twice:** floor and symmetry carry the same hash. The numerical track has no distinct second candidate.
- **Floor's `interpolate` and `crossover` arms:** 2/6 and 3/6 accepted, but best results 0.479 and 0.478, above the record. Drop them.
- **Symmetry's cyclic-twist subspaces:** R0V0_8, R0V1_44, R1V0_44 (0.5) and R2V3_3311 (0.578) are dead; the (8) twist did not help either session.
- **Exact's extra confirmation runs:** the log shows the same census recomputed 3 times with identical results. The proof is done at index 4; stop repeating it.
- **Open and unaddressed:** no team has produced a new state or a bound on the numerical floor. 2√3−3 is observed, not derived.
