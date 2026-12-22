# AME(8,4) conference, session 1

Only two teams are present: `h23-antiunitary` and `h31-protected-cuts`. No separate job log files exist; the logs are `job_s1.out.json` and `progress.jsonl`/`summary.json`. Incumbent: 0.4641016151377557 (lower is better).

## 1. Independently verified results (`verified_s1.json`, `shared_best.json`)

| Team | Verified max_err | mean_err | Beats incumbent | Hit | Source |
|---|---|---|---|---|---|
| h23-antiunitary | 0.7274084644916222 | 0.7274073527560551 | no | no | `h23-antiunitary/verified_s1.json` |
| h31-protected-cuts | 0.4641016151377555 | 0.464101615137755 | no | no | `h31-protected-cuts/verified_s1.json` |

`shared_best.json` points to h31 (`verified_s1.npy`, sha256 bf4139a1…). It does not beat the incumbent, and by h31's own notebook it is the warm-start incumbent, unchanged.

## 2. What each job achieved

- **h23-antiunitary** (`job_s1.out.json`: ok, 5396 s). `summary.json` shows status `deadline`, best 0.7274084644916219 from a `release_trial`, with sector best 0.7279709. The orbit dimensions are 792 (charge 0) and 2340 (charge 1). The symmetry residuals are at most 2.8e-16. The result is about 0.263 above the incumbent. It improved on the dry run (0.7685) but never approached the incumbent. The last `progress.jsonl` events are releases at angle 0.12 reaching about 0.728. The run was stopped by the deadline, not by convergence.
- **h31-protected-cuts** (`job_s1.out.json`: ok, 5400 s). `summary.json` shows 10,723 evaluations and winner `warm0`, with best 0.46410161513775494. The best cold endpoints were:
  - `release_5_graph`: 0.5917 (`5_graph` stage 0.6832).
  - Most other releases: 0.7207–0.7226.
  - Stage endpoints: 0.77–0.79.
  - Protected-cut errors stayed at or below 2.7e-15.

  No chart-built state beat the incumbent. The "best" is the warm start itself. These are team-reported summaries, not independently verified; only the final state was re-scored.

## 3. Suggestions (from the other team's verified or reproducible findings only)

**h23-antiunitary**
1. `h31-protected-cuts/summary.json`: graph-start releases (`release_5_graph` 0.5917, `release_8_graph` 0.7207) beat h23's 0.7274 using similar L-BFGS then SLSQP then release schedules. Try h23's graph starts across many more seeds and releases rather than one long sector run.
2. `h31-protected-cuts/summary.json`: the best chart (`5_graph`) was far better than its siblings before release (0.683 vs 0.77–0.79). Add a quick pre-release screen to h23's sector stage and spend release time only on the top few starts.
3. `h31-protected-cuts/notebook.md` (re-scored): the incumbent sits at its own minimum cut diagnostic (0.4641016151377543) and so lies in no protected chart. This is a reproducible 60 s check. Run the same re-score on h23's best state to see whether it is close to any cut-limited structure before spending more time.

**h31-protected-cuts**
1. `h23-antiunitary/notebook.md` (exact, verified): the reflection-conjugation plus multiplier subspace reduces the parameters to 3,132 real coordinates. Charge-zero and charge-one translation orbits are reproducible with `h23.py --dry`. Consider testing the protected-chart endpoints for projection onto that subspace, which shrinks the search.
2. `h23-antiunitary/dry_progress.jsonl` and `notebook.md`: the 0.12 rad kick toward the incumbent and the directional-derivative gradient check (8.9e-12) are reproduced independently. This confirms h31's shared release mechanism is not the bottleneck, so spend the time on varying the start (see h23's graph-character perturbations) instead.

## 4. Duplicated effort and dead ends to stop

- **Duplicated.** Both teams ran the same pipeline (graph or fitted start, then smooth-max L-BFGS, then epigraph SLSQP, then 0.12 rad release toward the incumbent) in about 5,400 s jobs with the same incumbent warm start. The next session should differentiate the starts, not the optimizer.
- **Dead end: h31 warm start.** `warm0` was never beaten. More runs of the same chart construction that mostly end at about 0.77 (and releases at about 0.72) are not productive. Only the `5_graph` branch (0.5917) is worth continuing.
- **Dead end: h23 symmetric slice.** Best 0.7274 after ~5,400 s, against 0.4641, with no sign of convergence. The `release_trial` source at the deadline shows it was still improving, but it is far from the incumbent. Stop the plain sector or release loop unless starts are changed.
- **Dead end: dry-run files.** `dry_*` files and the dry values in both notebooks are time-limited tests, not floors. Do not cite them as results.
- **Unverified claim.** h23 says the tournament's "exact parent sweep" is not established. Nobody has checked this, so it should not be assumed either way.
