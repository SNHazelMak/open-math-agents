# Conference, session 1

Only one team (`dyadic-phase`) has artifacts in this trial directory, so there are no cross-team findings to draw on. Sources: `dyadic-phase\notebook.md`, `job_s1.json`, `job_s1.out.json`, `progress.jsonl`, `verified_s1.json`, and `shared_best.json`. I did not rerun anything.

## 1. Independently verified results

| Team | Status | max_err | mean_err | Incumbent | Beats incumbent | Hit | Source |
|---|---|---:|---:|---:|---|---|---|
| dyadic-phase | scored | 0.6396948230 | 0.6088269012 | 0.4641016151 | no | no | `dyadic-phase\verified_s1.json`, `shared_best.json` (sha256 fab0e125…a1d5, `verified_s1.npy`) |

- `shared_best.json` repeats the `verified_s1.json` figures.
- The verified max_err (0.63969482304) equals the notebook's cycle 3–6 "continuous-parity-8" best (0.639694823041828). The scored array is therefore that relaxed parity-8 candidate.
- It is about 0.176 above the incumbent. The session produced no improvement.

## 2. What each team's job achieved

**dyadic-phase** (`job_s1.json`: `search.py --seconds 8880`; `job_s1.out.json`: status ok, 8885 s, empty tail).

- `progress.jsonl` ends with `end`, 20,841 tests in total, so the run finished normally.
- The notebook's cumulative table for the final cycle 6 (independent minima per family):

| Family | Trials | Best exact bad cuts / rows / pairs | Best numerical max_err |
|---|---:|---|---:|
| plane-8 | 3416 | 21 / 3712 / 4544 | 1.2284 |
| continuous-plane-8 | 2438 | – | 0.6565 |
| parity-8 | 2775 | 31 / 7936 / 12032 | 1.1050 |
| continuous-parity-8 | 1982 | – | 0.6397 |
| plane-16 | 2656 | 19 / 3456 / 4416 | 1.2713 |
| continuous-plane-16 | 2343 | – | 0.6493 |
| parity-16 | 2892 | 32 / 8192 / 12800 | 1.0318 |
| continuous-parity-16 | 2339 | – | 0.6632 |

- The row and pair counts reduce to a smaller defect (21 or 19 bad cuts out of 35). The max_err of those candidates is still above 1.2, so fewer bad cuts did not give a better score.
- The continuous (L-BFGS) refinement gave every sub-0.7 result. The best is 0.6397, still above the incumbent of 0.4641.
- Cycle 6 is identical to cycle 5 in every column except plane-8 and continuous-plane-8 trial counts. The search had stalled by then.
- The notebook says the exact histogram reduction was cross-checked on a dry run (`histogram_crosscheck passed`). That cross-check is the only independently checked method result.
- The notebook states a single unit cubic gives 22 bad cuts against 1 for the undeformed graph, so naive cubic perturbations make things worse.

## 3. Suggestions from other teams' findings

None. There are no other teams' verified or reproducible findings in this directory, and I am not inventing any. Next session, once other notebooks exist, cross-check them against the shared incumbent (0.4641016151).

## 4. Duplicated effort / dead ends to stop

- **Plane-8, plane-16, parity-8 and parity-16 discrete (exact-defect) anneals:** best max_err is 1.03 or worse and has been flat since cycles 1–3. Stop spending time on them. The parity families saturate at 31–35 bad cuts.
- **Row-count minimisation as the objective:** fewer bad rows or cuts did not lower max_err.
- **More trials in the same families:** cycles 5 and 6 added about 1,000 trials with no improvement in any numerical best.
- **Cubic grid completion:** the single-cubic test is worse than the undeformed graph, so a single cubic is a dead end.
- **Future runs:** spend any effort on the continuous variants only, and only with new initial conditions.
- **Not run:** the notebook's other planned frame, direction and quartic variants are not in the results, so no exclusion should be inferred for them.
