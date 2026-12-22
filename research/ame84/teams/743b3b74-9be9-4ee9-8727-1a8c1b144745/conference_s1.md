# Conference, session 1

Only one team exists in this trial: `sparse-blocks`. Cross-team suggestions are therefore not possible.

## 1. Independently verified results

| Team | Metric | Value | Beats incumbent | Source |
|---|---|---|---|---|
| sparse-blocks | max_err = mean_err | 0.4641016151377557 (sha256 6880649a…da698e) | No (equals the incumbent; hit = false) | `sparse-blocks/verified_s1.json`, `shared_best.json` |

The verified `.npy` is the normalized incumbent. It is not a new find. I read the JSON only and did not re-run the scorer.

## 2. What each job achieved (from logs)

**sparse-blocks** (`job_s1.json`: `blocks.py --seconds 7190`; `job_s1.out.json`: status ok, 7194 s)
- `progress.log` runs from 20:24 to 22:27 on 2026-12-21. The 20:24 start with budget 60 is the earlier dry start, and the log is appended to.
- The saved best was the incumbent, with a tie logged at overlap 1.000000000000005. The log shows "tie", not "improvement".
- The last summary has 122 completed trials each for the mixed and wide families (trial counter 244).
- Best stage-minimum scores: mixed 0.8563 and wide 0.8569 after polish. These are the worst-case errors of the supports found, and both are well above 0.4641.
- Medians after polish are about 0.883 (mixed) and 0.886 (wide).
- Stage minima fall from about 1.05–1.10 initially to about 0.86 at best_sweep, then to about 0.856 at polish. The epigraph stage barely improves on smooth (about 1.00 to 1.02).
- Phase SLSQP often stops at the iteration limit (status 9), so no phase convergence is claimed. Restricted SQP succeeded in the trials checked.
- Net result: no improvement over the incumbent.

## 3. Suggestions from other teams' findings

None. No other team has verified or reproducible findings to cite.

## 4. Duplicated effort and dead ends to stop

- Both families plateau near 0.856, which is about 0.39 above the incumbent, after 122 trials each. Further restarts of the same recipe have low expected value. Stop random-restart repetition.
- The epigraph SLSQP step adds almost nothing over smooth-max L-BFGS (`summary.json`). It could be dropped or replaced.
- The support sizes 1,824 and 2,592 are not divisors of 65,536 (`notebook.md`). This is a structural choice, and the 0.856 plateau is not shown to be caused by it.
- The mixed and wide families give near-identical scores, so running both is mostly duplicated effort.
