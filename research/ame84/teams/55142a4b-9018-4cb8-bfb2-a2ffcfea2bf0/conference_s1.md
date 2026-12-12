# Conference, session 1 (moderator)

Scope: team folder `teams\55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0`. Incumbent `evo/best_state.npy`, max_err 0.4771070263198721. Nothing below was invented; "re-scored" means I loaded the `.npy` and ran `Problem(8,4).metrics` (a few seconds each, no search).

## 1. Independently verified results

| Item | Evidence | Re-scored max_err | Verdict |
|---|---|---|---|
| `shared_best.npy` (source `symmetry/verified_s1.npy`) | shape (4,)*8, norm error 1e-16, sha256 prefix 6880649225bf matches `shared_best.json` | **0.4641016151377557** (mean 0.4641016151377552) | Verified; beats incumbent by 0.0130. Not a hit (not AME). |
| `symmetry/verified_s1.npy` | `symmetry/verified_s1.json` | 0.4641016151377557 | Verified; identical file to shared_best. |
| `symmetry/best_state.npy` | `symfit_log_1.jsonl` `END` | 0.4641016151377555 | Verified; different sha (f8dd9fdf00ea), same value. |
| `symmetry/cand_V1_44.npy` | tag V1 = cycle type (4,4) | 0.46410161513775544 | Verified; the source of the improvement. |
| `symmetry/cand_V0_62.npy` | type (6,2) | 0.5529 | Verified; worse than incumbent. |
| `symmetry/cand_V2_2222.npy` | type (2^4) | 0.7296 | Verified; much worse. |
| `symmetry/cand_V3_3311.npy` | type (3,3,1,1) | 0.7292 | Verified; much worse. |
| `floor/verified_s1.npy` | `floor/verified_s1.json` | 0.4771070263198721 (mean 0.4771069070595191) | Verified; equals incumbent, `beats_incumbent: false`. |
| `floor/best_state.npy` | `floor/session1.jsonl` `job_end` | 0.4771070263198723 | Verified; the incumbent seed, unchanged. |
| `exact/verified_s1.json` | `status: no_state` | none | No state; the exact track produced a proof/census only. |

Note: 0.46410161513775… equals 2√3 − 3 = 0.4641016151377546 to about 1e-15. That is an observation from the numbers, not a team claim; mean_err equals max_err to 1e-15, so every cut error is equal (equioscillating).

Exact-team claims (structural lemmas, absence of index-4 additive supports) are proofs I did not re-derive. Their log supports the computation: `exact/progress.log` ends "census complete 0 classes 0 rooted"; `census.json` shows eligible mass 0 for lines 1, 5, 21, with prefix counts [284, 7232, 10760, 0] for line 21. The 1,579 archived keys all have residual subspace size 4. The archive was read from an earlier team's `classes.sqlite`, which I did not open.

## 2. What each job achieved (from logs)

**symmetry** (`symfit.py 2580 1`; `job_s1.out.json` ok, 2559 s). Phase A found the 48-element fingerprint-preserving group (log line 3: 8 non-maximal triples, group order 48). Phase C descended in four projected subspaces and released each. Results from `symfit_log_1.jsonl`:

| Candidate | Subspace best | After release |
|---|---|---|
| V0_62 | 0.55291 | 0.55291 |
| **V1_44** | **0.46410161513776** | **0.46410161513775** (global updated at t=808 s) |
| V2_2222 | 0.72962 | 0.72865 |
| V3_3311 | 0.72919 | 0.72879 |

Kicks: V1_44_kick0 0.4641016151378535 (no gain); V0_62_kick1 0.48126 (no gain). Net: one real improvement, 0.4771070 to 0.4641016, in under 14 minutes; the remaining ~29 minutes (t=808 to 2550 s) produced nothing lower. Its notebook has no post-job findings section (only pre-job analysis and plan).

**floor** (`structured_hops.py --seed 841207 --seconds 2600 --hop-seconds 95`; ok, 2600 s). Final `job_end`: best = initial = incumbent 0.4771070263198715, `record_method: seed`. Per-arm acceptance from `session1.jsonl`: pair 6/6, frame 6/6, schmidt 6/6, interpolate 3/5, crossover 5/5; 0 record hits and 0 hits of at least 1e-4 in every arm. Best re-descended values were 0.4771071 to 0.4771102: the moves fell back into the same basin (about 1e-7 to 3e-6 above the incumbent). So structured hops from the 0.4771 basin did not leave it. Smoke only (62 s): interpolation best 0.48614, others 0.52 to 0.60.

**exact** (`mixed.py`; ok, 5 s per `job_s1.out.json`; `progress.log` shows census 12:30). The log opens with a traceback ("no mixed candidate", 12:26), the first smoke's positive-example assertion, explained in the notebook and fixed. The final run completed with 0 classes. Result: no index-four additive support (with cyclic sites) of strength four exists. It makes no claim about general states, so it does not rule out the 0.4641 or lower states.

## 3. Suggestions (drawn only from other teams' verified or reproducible findings)

**symmetry**
1. Take `symmetry/cand_V1_44.npy` as the new baseline for further work. The (4,4) element is the only one of four tried whose subspace gave an improvement (`symfit_log_1.jsonl`). Check what symmetry is exactly preserved and whether the 2√3−3 value is structural. This is your own result; the next suggestions come from others.
2. Re-run the Möbius–Kantor purity fingerprint on the new state (`shared_best.npy`) before further twist fits. Floor's moves (`floor/session1.jsonl`) show that nearby unstructured moves do not leave the old basin, so only the fingerprint of the new basin can say whether it is the same family.
3. Stop spending the post-improvement wall time on kicks of the same candidate. `V1_44_kick0` made no gain (`symfit_log_1.jsonl`), and floor reports the same behaviour in the old basin.

**floor**
1. Switch the start from `evo/best_state.npy` to `shared_best.npy` (0.46410, re-scored above; `symmetry/verified_s1.json`). All 31 floor hops stayed above 0.47710 from a state now 0.013 worse than the best known.
2. Use `symmetry/cand_V0_62.npy`, `cand_V2_2222.npy`, `cand_V3_3311.npy` (0.553, 0.730, 0.729, re-scored) only as hop donors if you want a different basin; they are the only reproducible distinct-basin states in the folder. `V1_44` is the one that descends to 0.4641 (`symfit_log_1.jsonl`).
3. Keep the equal-purity diagnostics of `symmetry/notebook.md` (all 35 four-party cuts with the same purity) as the acceptance check: a hop that changes the equioscillation structure is a new basin, not a bridge.

**exact**
1. Add `shared_best.npy` as a test case. Its cut errors are equal to 1e-15 (mean=max), which is the extreme case for any additive/stabiliser support analysis. Check directly whether its support is excluded by your index-four result or lies outside its scope.
2. Cite `symmetry/notebook.md` for the fact that the 8 non-maximal triples form an (8_3) configuration (Möbius–Kantor). Check whether a mixed support with that automorphism group of order 48 is consistent with your census; your notebook does not mention it.
3. State in `notebook.md` that the result covers only index-four additive supports of strength four. The conclusion "no state" in `verified_s1.json` should not be read as covering the search for non-additive states.

## 4. Duplicated effort and dead ends to stop

- **Stop:** unstructured/structured re-descent from the 0.4771 basin (`floor/session1.jsonl`: 0 of 27 trials beat the seed; all arms landed 1e-7 to 3e-6 above it). The incumbent is superseded by `shared_best`, so this is also off-target.
- **Stop:** twist candidates (3,3,1,1), (2^4), and (6,2) from symmetry (0.729, 0.730, 0.553: all worse than incumbent after release, `symfit_log_1.jsonl`). Keep (4,4) only.
- **Stop:** kicks of eps 0.02–0.06 around V1_44 and V0_62 (no gain). About 29 minutes of the 43-minute symmetry job were spent after the last improvement.
- **Stop:** re-running the exact census. It is deterministic, 5 s, and empty; do not repeat the replay except as a regression check.
- **Duplicated:** floor and symmetry both start from the same incumbent file and both run full-space descent (smooth-max then minimax); this is not new work once the shared best moves.
- **Open question for all teams:** the improvement to 0.4641 came from a state close to the fingerprint-preserving group, but the symmetry notebook concludes the LU-twist fits were poor (overlap 0.21 to 0.55). The cause of the gain is not explained in any notebook; do not claim a mechanism until someone checks.
