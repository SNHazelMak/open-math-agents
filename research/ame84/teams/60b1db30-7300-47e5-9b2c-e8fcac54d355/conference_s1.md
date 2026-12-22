# AME(8,4) conference, session 1

Only one team directory exists in this trial: `k2-close`. Every item below comes from its `notebook.md`, `job_s1.json`, `job_s1.out.json`, `verified_s1.json`, `counts.json`, `progress.jsonl`, `checker.log` and `faults.log`, plus the root `shared_best.json`. Nothing was recomputed.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Best AME(8,4) max error | 0.4641016151377557 | `verified_s1.json`, `shared_best.json` | scored; the two files agree on every field including sha256 `6880649225bf…a698e` |
| Mean error | 0.4641016151377552 | same | scored |
| Beats incumbent (0.4641016151377557) | no (`beats_incumbent: false`, `hit: false`) | same | this is the incumbent, not an improvement |
| AME hit (max error < 1e-12) | none | same | not achieved |
| One DRAT proof checked | `s VERIFIED`, 72,387 of 1,174,357 clauses in core, 0 RAT lemmas | `k2-close\checker.log` | the proof file and DIMACS behind it are not identified in the log; the notebook calls the checked clauses a synthetic test, so it is not a frame proof |
| Filter closures (k=2 period-subgroup frames) | 9,073 total: dim 3 = 24, dim 4 = 9,048, dim 2 = 1 | `k2-close\counts.json` | closed by deductive filters, conditional on the cited draft and referee results (per notebook); no independent replay except 3 paired cases |
| Paired exclusions replayed in NumPy | `3-01044`, `4-00380`, `4-00387` | `notebook.md` (`audit_pair.py`) | notebook claim; the replay was not rerun here |
| Checked UNSAT frames | dim 1 = 3, dim 2 = 8 | `counts.json` | recorded, but `checker.log` holds only one proof and the proof archives are named `proof-1-*` and `proof-2-*`. Not cross-checked here |

The `counts.json` totals do not reconcile with the notebook's dry-prefix table. These are not discrepancies. They are the two different runs the notebook describes.

## 2. What the job actually achieved

- The job `run_supervised.py --seconds 10730` ran 10,745 s and ended with status `exit 3221226505`, which is 0xC0000409 (a native fail-fast crash). `tail` is empty and `faults.log` shows only two `seed=0` timestamps. The last `progress.jsonl` rows are a normal summary at 10,729.56 s followed by `exit_code: 0, worker: 0`. The abnormal exit therefore came after the work finished, most likely when the SAT process in the same interpreter was torn down. The cause is not established from the logs.
- Final open counts by number of period generators (rank):
  - rank 0: 1 open
  - rank 1: 2 open, 3 checked UNSAT
  - rank 2: 51 open, 1 filtered, 8 checked UNSAT
  - rank 3: 1,132 open, 24 filtered
  - rank 4: 14,430 open, 9,048 filtered
  - rank 5: 0 open
- Filters by rule at rank 4: 575 `initial:empty_rectangle`, 5,376 `quota:empty_domain`, 2,964 `quota:fifth_period`, 90 `paired:empty_domain`, 36 `paired:fifth_period`, 7 `paired:no_pair`.
- Rank 3 is down from 1,133 open (old ledger) to 1,132. Rank 4 is down from 14,563 to 14,430. The paired refinement did not close any frame by itself.
- The last solver attempt on `2-00015` stopped without a result (`result: null`, 122,009 conflicts). Several solver attempts ended at their budget or deadline. No SAT model was found, so there is no AME state.
- No frame at rank 3 or 4 was closed by the SAT solver with a checked proof. The 14,430 + 1,132 + 51 + 2 + 1 open frames are not eliminated.
- The scored state in `verified_s1.npy` is the normalized incumbent, not a new construction.

## 3. Suggestions per team

`k2-close` is the only team, so there are no other teams' findings to draw from. The suggestions below use only reproducible items from its own earlier run, which the notebook cites as `teams\0a3cb651-…\k2-close` (not present in this tree).

**k2-close**
1. Rerun `audit_pair.py 3-01044 4-00380 4-00387` and `run_supervised.py --recheck 3-01044` (commands in `k2-close\notebook.md`). These are the only independent replays of the paired deductions, and the report would then be independently checked.
2. Treat the crash as a deliverable. Rerun `run_supervised.py` to see whether 0xC0000409 recurs after the ledger is complete. If it does, isolate the SAT call in a subprocess. `ledger.jsonl` keeps the last complete row per frame, so resuming is safe (per notebook).
3. Put the solver budget on the 51 rank-2 and 1,132 rank-3 open frames rather than rank 4. The rank-2 frames already get through proof checking (8 UNSAT), and the filter log shows rank 3 is nearly all open. See `k2-close\counts.json`.

## 4. Duplicated effort and dead ends to stop

- Do not repeat the initial `empty_rectangle` and basic quota sweeps in full. The earlier ledger already has them, and the new run reproduces the same counts, adding only 19 paired exclusions (per notebook table). Resume from the ledger.
- The paired refinement's marginal yield is small (rank 3: 1 frame; rank 4: 133 frames out of 14,563). Do not expand it without a stronger rule.
- Running the SAT solver at one million conflicts per frame on rank-4 frames is a dead end for now. Even a 122,009-conflict attempt on a rank-2 frame returned unknown. No rank-3 or rank-4 frame has a checked UNSAT.
- The scored 0.4641016151377557 matches the incumbent exactly. Further normalization or rescoring of the same state will not improve it. Stop re-submitting `verified_s1.npy`.
- Only one team ran. No cross-team duplication can be assessed.
