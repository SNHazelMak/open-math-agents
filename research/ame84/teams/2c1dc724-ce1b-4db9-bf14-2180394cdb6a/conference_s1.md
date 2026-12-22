# Conference, session 1 (AME(8,4), lower max_err is better)

Basis: each team's `notebook.md`, `job_s1.json`, `job_s1.out.json`, `verified_s1.json`, `progress.jsonl` / `summary.json`, and `shared_best.json`. I re-checked only SHA-256 of the `.npy` files against the recorded hashes; I did not re-run any scoring or search.

## 1. Independently verified results (harness-scored, `verified_s1.json`)

| Team | Verified max_err | mean_err | Incumbent | Beats incumbent | SHA-256 (prefix, matches file) |
|---|---|---|---|---|---|
| h33-fourwise-homotopy | 0.4641016151377555 | 0.464101615137755 | 0.4641016151377557 | No (equal to incumbent within rounding; it is the unmodified start) | bf4139a1… (matches `shared_best.npy`) |
| h12-deep | 0.6605363281474322 | 0.6555771123539258 | 0.4641016151377557 | No (+0.196 worse) | 07f0a795… |

`shared_best.json` = h33's verified state (0.46410161513775). No team hit the target and no team improved on the incumbent. The "best" is the incumbent itself.

## 2. What each job actually achieved (from logs)

Both jobs: status ok, about 5400 s.

**h12-deep** (`h12-deep/job_s1.out.json`, `progress.jsonl`, `notebook.md`)
- Sampled 12,000 codes each at k=3 and k=4, reduced to 22 (k=3) and 95 (k=4) distinct classes. Tried 4,960 and 4,500 alignments, 200 optimization starts, 20 polished.
- Best in-family: 0.7023 (k=3), 0.6887 (k=4).
- Ten releases to the full problem (L-BFGS, beta 320/1280): 0.6605–0.6818. Angle 0 toward the incumbent: 0.6700–0.6818. Angle 0.12: 0.6605–0.6755. The angle-0.12 releases were best in every pair (rank 0–4).
- No result approached 0.4641. The `best_state` (0.6605) is only a protected smoke/job winner and is not a useful start.
- Dry-run caveats (notebook): imports exceeded the 60 s deadline, and the chart derivative check and k=4 optimization were not exercised in the dry runs.

**h33-fourwise-homotopy** (`h33-fourwise-homotopy/job_s1.out.json`, `progress.jsonl`, `dry.jsonl`, `notebook.md`)
- Log events: 13 generated H11-type starts, 34 endpoints, 48 SLSQP calls, 170 stage records, 45 checkpoints.
- Best score stayed at the starting incumbent (0.46410161513775494). The `best` event was never improved.
- Projecting the incumbent to zero four-site diagonal deviation (scale 0.6818) raised the score to 1.92 (dry run). The same `psi_variable` stage reached about 1.76 in the full job. The `psi` endpoints (variable 1.762/1.763/0.526; frozen 0.811/0.798/0.545) are worse than the start.
- Best generated endpoints (all worse than 0.4641): W3_variable 0.4787 (best), W4_variable 0.4819, W1_variable 0.4872, W7_variable 0.5055; other endpoints 0.51–0.61. The two graph constructions gave 0.79–0.99.
- In the first-listed endpoints, variable beat frozen for W1, W3, W4 and W7 and lost for W10; the spread is within about 0.05 with two samples each, so no firm conclusion.
- `finished_polish: false` in the final distribution. The final distribution shows polish did not complete for the last arm. SLSQP returned status 9 (iteration limit) in at least `psi_variable`, `graph0_variable` and `graph1_variable`.
- `job_s1.out.json` tail: a RuntimeWarning (invalid value in divide) at `h33.py:158` (`project(u.real/(2*(1+z[1])))`), so some arms may have hit NaN/non-positive probabilities.
- Per the notebook, the incumbent was used only as the scored start and the generated seeds were independent of it.

## 3. Suggestions per team (only from the other team's verified/reproducible findings)

**h12-deep**
1. Do not use a full-family code search to find a start. h33's verified record (`h33-fourwise-homotopy/verified_s1.json`, `shared_best.json`) shows an unmodified incumbent (0.4641) beating all 10 of your releases (0.6605–0.6818, `h12-deep/verified_s1.json`).
2. Use the incumbent as the warm start and your release step with angle 0.12 (`h12-deep/progress.jsonl`: better than angle 0 in all five pairs) only if the release starts from the incumbent, not from a code-family state.
3. If you keep a code-class test, run it as a direct local polish of `shared_best.npy`, and compare against h33's frozen/variable endpoints (0.4787–0.5456; `h33-fourwise-homotopy/progress.jsonl`) as the baseline to beat.

**h33-fourwise-homotopy**
1. Drop the projection onto zero four-site diagonal deviation as a first move. It is the stage that scored 1.76–1.92 from a 0.4641 start (`dry.jsonl`, `progress.jsonl`). h12-deep's released states at 0.66–0.68 (`h12-deep/verified_s1.json`) are a less damaged reference for any state you project, so test the projection there instead of on the incumbent.
2. Take h12-deep's observation that mixing toward the incumbent at angle 0.12 improved all 5 release pairs (`h12-deep/progress.jsonl`) and apply a small mixing angle toward the incumbent after your projection, before SLSQP.
3. Your SLSQP calls hit the iteration limit (status 9) and polish did not finish. Take h12-deep's cap-and-refresh approach (capped tangent updates with SVD polar retraction, `h12-deep/notebook.md`) for the stage that returned status 9.

## 4. Duplicated effort and dead ends to stop

- **Stop:** h12-deep's code-family sampling/alignment pipeline as a route below 0.4641 (best 0.6605, 0.196 worse). Do not spend another 5400 s on it unchanged.
- **Stop:** h33's zero-diagonal projection followed by minimax from the incumbent (1.76–1.92). Also stop graph0/graph1 starts (0.79–0.99).
- **Stop:** h33's W-start families beyond W3/W4/W1 (0.4787–0.4872) unless polish can be completed. All 34 endpoints are at least 0.0146 above the incumbent.
- **Duplicated:** both teams spent their 5400 s on generating new starts and re-polishing with minimax/SLSQP, and neither improved the incumbent. Neither team read the other's folder (h33's notebook states this), so nothing was shared.
- **Process:** h12-deep's imports exceeded its dry-run deadline and h33's start took 52.7 s; reserve import time in the job budget.
- Open: no team tested a plain local polish of `shared_best.npy` from small perturbations at the 0.4641 level. Nothing here shows a better basin exists.
