# Conference, session 2

Only one team exists: `code-census`. There are no other teams' findings, so section 3 cannot cite any. I did not re-run anything; "verified" below means scored by the engine and recorded in the files.

## 1. Independently verified results

| Result | Value | Source | Status |
|---|---|---|---|
| Scored state max_err | 0.4641016151377555 (mean 0.464101615137755) | `code-census/verified_s2.json`, `shared_best.json` | Engine-scored. `beats_incumbent: false`, `hit: false`. |
| Scored-state identity | sha256 `bf4139a1...e84bd061` is identical in `verified_s1.json`, `verified_s2.json` and `shared_best.json` | same | The session 2 "result" is the same state as session 1, not new work. |
| Incumbent | 0.4641016151377557 | same | The scored value is 2e-16 below it, which is roundoff. |
| Reference control | encoded 0.4641016151377553, optimized 0.4641016151377845, engine 0.4641016151377516 | `code-census/smoke.log` (session 1 run) | Logged. Shows the reference is attained, not that it is optimal. |
| Random-code encoded vs engine | k=2 0.811844893118, k=3 0.898124297507, k=4 0.856482816027, k=5 0.813282420942, all identical to the engine | `code-census/smoke.log` | Logged. |
| Engine best during search | 0.4641016151377552 | `code-census/progress.log` (last line, 02:05:19) | Logged. This is the control, not a found code. |

Not verified: the session 2 census counts below are logged by the job. No independent re-scoring of any census code exists.

## 2. What each team's job actually achieved

**code-census.**
- `job_s2.out.json` shows `status: ok`, 7177 s, with the command `--seconds 7170` (`job_s2.json`). The session 1 crash in `main()` is fixed, since the run completed.
- `summary.json` and the `progress.log` tail (02:05:19) show 61406 attempts. Distinct fingerprint classes: k=2 156, k=3 12624, k=4 13360, k=5 13778. These sum to 39918, so about 21.5k attempts were duplicates or rejected. The log does not say which.
- Best refined sqrt F per k:

| k | best | histogram bin |
|---|---|---|
| 2 | 0.774596669241484 | [0.75, 0.80) |
| 3 | 0.7453559924999443 | [0.70, 0.75) |
| 4 | 0.7394744816284071 | [0.70, 0.75) |
| 5 | 0.7046578744939591 | [0.70, 0.75) |

- No class falls below 0.70. The bins below 0.6 are all empty, as are those holding the reference, 0.4641016. `within_record_tolerance`, `equivalent` and `inequivalent` are 0 for every k. Nothing tied or beat 0.4641016, and the best random code is about 0.24 above it.
- k=5 has 125 codes in [0.70, 0.75) out of 13778, versus 1 for k=3 and 6 for k=4. The tails move toward lower values with k, but the bins are coarse and the values are upper bounds from local optimization.
- Session 1 expected ties or improvements to be rare. This is consistent: 0 of about 40k classes.
- `summary.json` exposes `best_engine` and the histogram, but `progress.log` is the only evidence of the order of events. The 02:05:19 line matches `summary.json` exactly.

## 3. Suggestions drawn from other teams' findings

None. There are no other teams, and I will not invent cross-team results. Suggestions from this team's own logs only (not from other teams):
- Use the k=5 finding above (`summary.json`: 125 codes in [0.70, 0.75) and the lowest best, 0.7047) to prioritise k=5 refinement. The 0.4641 reference is still far from this.
- Add a bin or log between 0.70 and 0.75 to `histogram_edges`, since the first non-empty bin is now wide relative to the improvement per refinement.
- Record in `summary.json` how many attempts were duplicates versus rejected, so the 61406 vs 39918 gap is explained.

## 4. Duplicated effort / dead ends to stop

- Stop re-scoring the 0.4641016 reference. It was repeated in session 1 and in the session 2 production control, and `verified_s2.json` is byte-for-byte the same state as `verified_s1.json` (same sha256).
- Stop treating `shared_best.json` as progress. `source: code-census/verified_s1.npy` is stale (session 1) and `beats_incumbent` is false.
- More blind random k=2 sampling looks unproductive: 156 classes, best 0.7746, the worst k, and the count grows slowly (153 to 156 over the last 6 log lines).
- Uniform random sampling at k=3 and 4 is saturated at 0.74-0.75 after about 26k classes with a tail of 1 to 6 codes in [0.70, 0.75). That is evidence of diminishing returns for this proposal mix, not a proof that nothing lower exists.
