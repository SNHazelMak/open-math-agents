# Conference, session 1

Only one team exists in this trial: `code-census`. There are no other teams' findings to cross-reference.

## 1. Independently verified results

| Result | Value | Source | Status |
|---|---|---|---|
| Scored state max_err | 0.4641016151377555 (mean 0.464101615137755) | `shared_best.json`, `code-census/verified_s1.json` | Scored by the engine; sha256 `bf4139a1...d84`. Not independently re-run by me. |
| Incumbent | 0.4641016151377557 | same | The scored value is ~2e-16 below the incumbent, which is floating-point noise. `beats_incumbent: false`, `hit: false`. |
| Reference vs engine | encoded 0.4641016151377553, engine 0.4641016151377516 | `code-census/smoke.log`, `progress.log` | Logged. Verifies attainment only, not optimality. |
| Random-code encoded vs engine agreement | k=2: 0.811844893118, k=3: 0.898124297507, k=4: 0.856482816027, k=5: 0.813282420942 (each identical to the engine) | `code-census/smoke.log` | Logged. |

`shared_best.json` is the incumbent restated, not an improvement.

## 2. What each team's job actually achieved

**code-census.**
- `job_s1.out.json` reports `exit 1` after 10 s. The traceback is `AttributeError: 'int' object has no attribute 'attempts'` at `census.py` line 422, in `main()`, at `if a.attempts is not None and attempts>=a.attempts`. The variable `a` is shadowed by an int.
- The production run (`job_s1.json`, no args) therefore crashed. It did not perform an unbounded search.
- `progress.log` shows a second crash at 00:03:51 with the same traceback, right after refining k=3 id=3 (best 0.861682366469).
- Work that did complete came from the manual `--smoke` and `--attempts 0/4/5` runs. They gave 2 distinct fingerprints: k=3 with 0.8540336876124174 and k=5 with 0.7618502842114464. Counts for k=2 and k=4 are 0.
- None of the codes found beat or tie the reference.
- Inconsistency: `summary.json` reports `attempts: 5` and counts 0/1/0/1, but `progress.log` shows a further k=3 id=3 refinement (0.8617) that is not in the summary. This is consistent with the notebook's note that the summary can lag the database.

## 3. Suggestions drawn from other teams' findings

None can be made. There are no other teams, and I will not invent cross-team results. Suggestions from this team's own logs only:
- Fix the `a` shadowing in `census.py` line ~422 (`main()`), then rerun, so the unbounded job actually runs.
- Run `--attempts 0` to drain the pending k=3 id=3 refinement and regenerate `summary.json`, per the notebook.
- Do not delete `checkpoint.sqlite`; the notebook says production resumes from it.

## 4. Duplicated effort / dead ends to stop

- Two near-identical reference re-scoring runs appear in `progress.log` (00:02:58, 00:03:10, 00:03:46). Further re-scoring of the 0.4641016... reference adds nothing.
- Five proposals gave only two sampled codes, with best sqrt F 0.76-0.86, far above 0.4641. No evidence yet that random symmetry-free search can approach the reference; that is unestablished, not refuted. Do not spend more time on k=3/5 random proposals until the crash is fixed and the unbounded run produces a real sample.
- Do not treat `shared_best.json` as progress; `beats_incumbent` is false.
