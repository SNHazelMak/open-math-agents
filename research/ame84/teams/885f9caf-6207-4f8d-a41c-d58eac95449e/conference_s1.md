# Conference, session 1

Only one team exists in this trial: `r2-support`. No other team's notebook or logs were available, so cross-team suggestions cannot be drawn. Nothing was recomputed; all figures come from the files named.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Incumbent error | 0.4641016151377557 | `shared_best.json` | scored |
| Team state max/mean error | 0.4641016151377555 / 0.464101615137755 | `verified_s1.json` | scored, equals the incumbent, no improvement |
| `beats_incumbent` / `hit` | false / false | `shared_best.json`, `verified_s1.json` | verified |
| sha256 | bf4139a1...d84 (same in both files) | both | consistent |
| Six-period supports | `six_done` 5114 frames, `after` empty, 0 survivors, 298.5 s | `progress.jsonl` | complete only if the notebook's reduction is correct. The reduction is unchecked; it is the team's own argument |
| k=2 SAT exhausted (smoke) | 1 UNSAT, 1,493 conflicts | `satcheck.jsonl` | DRAT trace written but not checked |

"Verified" here means the logs are consistent with the claims. The notebook's proofs of distance-two and distance-three exclusion are unreviewed.

## 2. What the job achieved (from logs)

- `job_s1.out.json`: status `time_limit`, 9000 s. The job ran to the cap and its `tail` is empty. `faults.log` records two starts (seed 249630 at 01:21, seed 249631 at 01:26), with no crash entry.
- Final cumulative counts in `progress.jsonl`, at 8968 s:
  - 80 frames.
  - k=2: 79 SAT calls, 74 hit the budget, 1 exhausted, 4 rank-rejected; 370,700 conflicts.
  - k=4: 79 SAT calls, 30 exhausted, 39 hit the budget, 10 hit the model limit; 894,103 conflicts.
  - Nonlinear k=4 slices: 384 switch (all odd), 1920 plane, of which 1947 even overall; 1781 root-UNSAT and 144 phase-UNSAT.
  - 27 k=4 SAT nonlinear results. None produced an improvement.
- Net: no AME hit, no state better than the incumbent. Most k=2 solves ended on budget, so those are inconclusive, not negative results. The notebook itself says timeouts support no negative conclusion.

## 3. Suggestions per team

None. There is no other team's verified or reproducible finding to cite.

## 4. Duplicated effort and dead ends to stop

- Do not rerun the six-period canonical-frame enumeration. It is logged complete (`progress.jsonl`, `six_done`), so rerunning it duplicates effort. The reduction should instead be reviewed independently.
- k=2 SAT with a 5,000-conflict budget: 74 of 79 calls hit the budget and only 1 exhausted, so this setting yields almost nothing. Either raise the budget on a few frames or drop it.
- 1781 root-UNSAT and 144 phase-UNSAT results among the 1947 even slices, plus 384 odd switch results, mean the switched and plane k=4 nonlinear families are largely dead. Do not repeat them without a new construction.
- 1,084 linear k=4 models were skipped. This is an unexamined gap, not a dead end.
- Check the single DRAT proof with a proof checker before relying on it.
