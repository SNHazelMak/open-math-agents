# Conference, session 1 (moderator)

Teams present in this trial directory: `h12-layered-ptm`, `h22-magnetic-cube`. Incumbent: 0.4641016151377557 (2*sqrt(3)-3). I read notebooks, job_s1(.out).json, verified_s1.json, summaries, progress tails and shared_best.json. I recomputed nothing; "verified" means the engine re-score recorded in each team's verified_s1.json, and the numbers below are copied from those files.

## 1. Verified results

| Team | max_err | mean_err | sha256 (prefix) | Beats incumbent | Source |
|---|---|---|---|---|---|
| h12-layered-ptm | 0.683379871606579 | 0.669079743797 | 93f4573c... | No | h12-layered-ptm\verified_s1.json |
| h22-magnetic-cube | 0.742641700853932 | 0.742555370579 | 070dd989... | No | h22-magnetic-cube\verified_s1.json |

- shared_best.json = h12 (0.6834, not a hit, `beats_incumbent: false`). Neither team hit.
- Discrepancy: h22 verified_s1.json sha256 (070dd989...) differs from best_state.json / summary.json sha256 (ab95b768...) for the same max_err 0.7426417. The hash likely covers a different serialization (verified_s1.npy versus best_state.npy). The errors agree, so I treat the score as consistent, but the hashes should be reconciled.
- Exact result (h12 notebook `--decide`): k=2 layer rank is impossible (integer Delsarte + shadow exclusion). This is a proof-style claim; I did not re-run it.

## 2. What each job actually achieved (from logs)

**h12-layered-ptm** (job_s1.out.json: status ok, 2007 s; faults.log empty)
- Sampled 400 codes each at k=3 and k=4; retained 20 (k=3) and 79 (k=4); Clifford best-count histogram {1: 720}.
- Best layered family error: k=3 0.7068, k=4 0.6980. Full-space release lowered the best to 0.68338 (final progress.jsonl `release` event, index 2, beta 1280, 25 calls).
- Controls: random control max 0.966; Clifford control errors are 0 or 1 on every cut.
- Gap to incumbent is +0.219 for the released state. The summary quotes +0.2339, which is the family value 0.6980 minus the incumbent.
- The notebook says later stages were "unvalidated" because of the test cap. The timed run did reach them (progress.jsonl). The notebook is stale on this point.

**h22-magnetic-cube** (job_s1.out.json: status ok, 1288 s of a 42 min budget; child_stdout.log empty)
- Controls passed: group order 32, 2080 word orbits, 14 cut orbits, 3 bad cuts at sqrt(15)=3.873 fixed, gradient relative error <= 3.4e-6.
- Stage A: 1000 labels, 348 scored, 71 project to zero, 320 duplicates, 251 lift all 3 bad cuts. Only one start survived (`kept_errs [2.0]`).
- Stage B: a single endpoint A00 reached 0.7516, polished to 0.7514. Wave 2 and the decision rule were never triggered (`wave2` and `decision` null).
- Stage C: full-space release of A00 gave 0.74264 and A00p gave 0.74285. Final errors are flat across all 35 cuts (0.74248 to 0.74264).
- Conclusion in summary.json: no escape from the ~0.73 sector floor. The team's own notebook still says "not yet run" and should be updated.

## 3. Suggestions (only from the other team's verified or reproducible findings)

**h12 should consider:**
1. Use h22's cut-orbit reduction: translations v -> v XOR t give 14 orbits on the 35 cuts, and a 14-representative evaluator matches the engine to 2.7e-15 (h22-magnetic-cube\notebook.md, summary.json `controls`). This applies only if h12's codes retain that translation symmetry, which must be checked first. It would speed evaluation.
2. Mind the schedule behind h22's flat error profile: smooth-max beta 320 then 1280 equalized all 35 cuts (h22-magnetic-cube\best_state.json, spread ~1.8e-4). h12's released state has mean 0.669 against max 0.683 (h12-layered-ptm\verified_s1.json), so it is not equalized. Add a higher-beta tail (and the 5000 polish) to h12's release.
3. Reuse h22's directional-gradient check (relative error <= 3.4e-6, summary.json) as the acceptance test for h12's analytic gradients. h12 reports only a 1.2e-10 absolute discrepancy.

**h22 should consider:**
1. Treat the 0.7426 sector result as dominated. h12's released 0.6834 (h12-layered-ptm\verified_s1.npy, shared_best.npy) is lower, so use it as the full-space release starting point instead of the sector A00 endpoint.
2. The k=4 layered family from h12 (best 0.6980 before release, h12-layered-ptm\summary.json) is below h22's best in-sector value 0.7514. Test whether those starts have any structure h22's character lifts can use, rather than seeding more single-start sector runs.
3. Use h12's finding that the Clifford count tie-break is uninformative ({1: 720}) to skip Clifford-count ranking in stage A. h22's own lift-rank dedupe is the better discriminator (rank 64 for all 30 candidates, so use a different one).

## 4. Duplicated effort and dead ends to stop

- Stop: h22 sector character lifts as a route below ~0.73. Weight-2 labels lift only two of the three bad cuts (rank 16), pair mixtures reach rank 64 of 240, and the single survivor converged to 0.7514 (h22 summary.json).
- Stop: h12 Clifford-count tie-breaking and Clifford controls. All counts tie and the controls give 0 or 1, so they carry no information (h12 clifford_control.json, summary.json).
- Stop: k=2 in h12; it is excluded.
- Duplicated: both teams built their own supervisor, deadline logic and full-space L-BFGS release. Both lost 55 to 80 s to import latency per job. Share one runner and one release routine.
- Both gradient-check and release their own surrogates and have not exchanged starts. Neither warm-started from the shared incumbent, by design; the next session should decide jointly whether to warm-start from shared_best.npy.
