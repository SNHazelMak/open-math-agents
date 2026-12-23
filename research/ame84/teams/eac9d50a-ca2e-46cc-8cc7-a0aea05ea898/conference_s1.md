# Conference, session 1 (AME(8,4) team trial)

Only one team directory exists: `k2-eight`. There are no other teams' findings, so cross-team suggestions (section 3) cannot be made without inventing them. Nothing was recomputed; all entries come from the files cited. "Verified" below means the team's ledger records a native drat-trim success. I did not re-run drat-trim, which is too long for this pass.

## 1. Verified results

| Item | Result | Source |
|---|---|---|
| Numerical incumbent (shared_best) | max_err 0.4641016151377557, mean_err 0.4641016151377552, sha256 6880649225bf…a698e. `beats_incumbent: false`, `hit: false`. | `shared_best.json`, `k2-eight\verified_s1.json` (identical content) |
| Frame 2-00003, basis {5461,10922} | checked_UNSAT, drat_verified, 203,358 conflicts. proof hash 4b3393…9d76 | `k2-eight\status.json`, `ledger.jsonl` |
| Frame 1-00001, basis {21845} | checked_UNSAT, drat_verified, 459,081 conflicts. proof hash fe72c7…f6 | same |
| Exact deductions (one special site per five-set, seven per site, 2,2,1 splits, distance-five graph 2-regular) | Pencil-and-paper arguments in the notebook, flagged there as "new arguments to be refereed". They are not machine-verified. | `k2-eight\notebook.md` |

Every other frame is open (see section 2). No SAT result, so no candidate support and no HIT.

## 2. What the job achieved (from its logs)

`job_s1.out.json` reports `status: time_limit`, 10800 s, empty tail. The job was `run_supervised.py --seconds 10730`. `faults.log` shows three entries, all `seed=0`, between 14:08 and 14:13. Those are the earlier smoke/launch timestamps, not mid-run crashes.

| Frame | Live cosets (notebook smoke table) | Final status | Conflicts |
|---|---:|---|---:|
| 2-00003 | 14596 | checked_UNSAT (verified) | 203,358 |
| 1-00001 | 30980 | checked_UNSAT (verified) | 459,081 |
| 2-00001 | 14596 | open, deadline | 629,602 |
| 2-00002 | 14596 | open, deadline | 614,553 |
| 2-00005 | 14596 | open, deadline | 275,063 |
| 2-00011 | 14596 | open, deadline | 339,579 |
| 1-00002 | 30980 | open, deadline | 459,595 |
| 0-00001 | 63748 | open in `status.json` (screen: joint limit 10000 nodes) | none recorded there |

- `progress.jsonl` shows that the solver returned UNSAT (`result: false`, 308,772 conflicts) for 0-00001 at 10684 s, and wrote a proof at 10690 s. There is no ledger entry or drat-trim result for it, and `status.json` still says open. The job hit the 10800 s limit first. It is therefore **UNSAT claimed by the solver, unchecked, and must not be counted**.
- `status.json` and `ledger.jsonl` entries for 2-00001, 2-00002, 2-00005, 2-00011 and 1-00002 say "deadline", but their conflict counts are far below the 10,000,000 budget. The time share ran out, not the budget.
- Numerical search: none. The only score is the rescored incumbent (0.4641016151377568 in the notebook, 0.4641016151377557 in `verified_s1.json`). No improvement.
- Net: 2 of 8 residual subgroup frames closed, plus 1 with an unchecked proof. This does not settle the 8-subgroup case, and the numerics did not move.
- Disk: `input.cnf` is 825 MB, `input.drat` is 255 MB, and three proofs total about 237 MB. `.gitignore` covers them.

## 3. Suggestions per team

`k2-eight`: none from other teams, because there are no other teams' findings. The following are internal, drawn from its own logs and file-cited only:
1. Run drat-trim on `proof-0-00001-1797988269306675600.drat.gz` with the regenerated CNF (`checker.c`, `drat-trim.c`). This is the cheapest way to close a third frame. Record the result in `ledger.jsonl` (`k2-eight\progress.jsonl` line at sec 10690).
2. Retry the five deadline frames with more time per frame rather than a larger conflict budget. Each reached only 0.28–0.63M of the 10M conflicts (`status.json`).
3. Have the notebook's new counting lemmas refereed independently before relying on them as encoded clauses (`notebook.md`).

## 4. Duplicated effort and dead ends to stop

- No cross-team duplication is possible with one team.
- Stop the per-frame 0.5 million-conflict retries at the current share. The frames that finished did so at 0.2–0.46M conflicts, while the open ones are at 0.28–0.63M with no closure.
- Stop the 60 s smoke runs. They add nothing.
- Stop rescoring the incumbent as progress. It is unchanged at 0.4641016.
