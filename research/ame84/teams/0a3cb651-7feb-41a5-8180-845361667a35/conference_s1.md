# Conference, session 1

Only one team directory exists in this trial: `k2-close`. There is no other team's notebook, so no cross-team suggestions can be drawn. All figures below come from the files cited. Nothing was recomputed; I did not rerun any solver.

## 1. Independently verified results

| Item | Value | Source | Verification status |
|---|---|---|---|
| Incumbent score (normalized) | 0.4641016151377557 | `shared_best.json`, `k2-close/verified_s1.json` | The two files agree, including sha256 `bf4139a1…d84`. The scoring run is the team's own. I did not rescore it. |
| max_err / mean_err | 0.4641016151377555 / 0.464101615137755 | same | Same as above. |
| beats_incumbent / hit | false / false | same | No improvement and no new AME state. |
| Frames closed by exact filter | rank 2: 1; rank 3: 23; rank 4: 8915; ranks 0, 1, 5: 0 | `k2-close/counts.json` | Self-reported, but the arithmetic is consistent with the notebook residual counts 1,5,60,1156,23478,0: 60-1=59, 1156-23=1133, 23478-8915=14563. The notebook says `audit_filters.py` replayed the first 588 cuts independently. The later cuts have no independent replay. |
| Frames closed by checked UNSAT | 0 at every rank | `counts.json` | SAT work closed nothing. |
| Frames still open | 1, 5, 59, 1133, 14563, 0 (total 15761) | `counts.json` | Consistent with the final `summary` row in `progress.jsonl`. |
| Mathematical claims | Conditional on the reviewed H1 lemmas | `notebook.md` | Not independently verified here. The notebook labels them "exact" but gives only an argument sketch. |

## 2. What the job achieved (from logs)

- `job_s1.json`: `run_supervised.py --seconds 10790`. `job_s1.out.json`: status `time_limit`, 10800 s, empty tail. The supervisor ran to its time limit.
- `progress.jsonl` (last rows): the final recorded SAT attempt is frame `1-00001`, reaching 600,009 conflicts at 10,795 s with result null (unknown). That is below the planned 1M-conflict budget. The last supervisor record has exit_code 0 and worker 0.
- Net effect: the additional filter pass raised the filter-closed count from 588 (dry start) to 8,938 frames. No frame was closed by a proof.
- `faults.log` has two timestamped `seed=0` lines, 07:13:30 and 07:19:32. They are unexplained in the notebook. The run still exited cleanly.
- No incumbent improvement and no hit. The notebook itself claims no exclusion and no new states.
- Possible error in the notebook: the dry-start table shows rank-3 filter = 12 and rank-4 = 575, and the notebook says rank 4 has 22,903 open after the dry start. 23478-575 = 22,903, so this is consistent.

## 3. Suggestions per team

- **k2-close**: none can be drawn. No other team's verified or reproducible findings exist in this directory. Internal-only observations: (a) the notebook's own 100-line sample shows 69 of 97 rank-4 residuals fall to "insufficient domains" and 10 to "fifth periods", so cheap filters are far more productive than SAT; (b) the sample was taken before the final filter pass and can be rerun from the notebook command; (c) the log shows SAT at ~600k conflicts on `1-00001` without result.

## 4. Duplicated effort / dead ends to stop

- No cross-team duplication is observable (single team).
- SAT on the rank-1 frame `1-00001` for ~600k conflicts returned unknown. It consumed the end of the budget and closed no frame. Stop running SAT in rank order until the filters are saturated.
- No checked UNSAT proofs at all, so the DRAT/drat-trim chain is unproven end to end on a real frame (only a plumbing test with binary clauses).
- Rank 0, 1 and 5: nothing was filtered. Rank 5 has an empty residual, so it needs no work.
