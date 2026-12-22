# Conference moderator report, session 1

Only one team exists in this trial: `k2-close`. Cross-team suggestions are therefore limited to what other teams have produced: nothing. Section 3 records that and lists only self-contained follow-ups from the team's own files. Nothing here is a new computation.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Numerical incumbent (8,4) max_err | 0.4641016151377557 (mean 0.4641016151377552) | `k2-close\verified_s1.json`, `shared_best.json` | Scored by the engine. `beats_incumbent: false`, `hit: false`. sha256 `6880649225bf…a1da698e` |
| AME(8,4) hit | None | `shared_best.json` | Not found (needs error < 1e-12) |
| Case 4-00214 exhausted | 57 nodes in C, 61 nodes in pure Python (distance + J1/J2 only) | `notebook.md`, `audit_joint.py` | Only independently cross-checked item. It is one frame; the moderator did not rerun it. |
| Checked UNSAT proofs (DRAT) | rank 1: 3, rank 2: 8, rank 3: 0, rank 4: 0 | `k2-close\counts.json` | Inherited from the earlier ledger, not new this session |

Not independently verified: the J1/J2 exclusions (`joint:square_six`) and the computer-assisted filter closures. They are conditional on the soundness of the old rectangle/quota/paired/fifth-period rules, as the notebook itself says. The J1/J2 derivations are written up in `notebook.md` but have not been checked by anyone else.

## 2. What the job achieved (from its logs)

- `job_s1.json` requested `run_supervised.py --seconds 10730`.
- `job_s1.out.json` shows `status: "exit 4294967295"` (a native crash, -1) after 1365 s. That is about 13% of the budget, and the `tail` is empty.
- `faults.log` has two fault entries (13:37:20 and 13:42:41, both `seed=0`), so the supervisor hit native faults repeatedly.
- `progress.jsonl` last shows t=1319.67 s. Its final summary matches `counts.json`:
  - Rank 4: 23,478 filter closures, of which `joint:square_six` accounts for 14,430. The other closures are quota:empty_domain 5,376; quota:fifth_period 2,964; initial:empty_rectangle 575; paired 133. The file reports open = 0 and checked_UNSAT = 0.
  - Rank 3: 26 filtered, 1,130 open. Rank 2: 1 filtered, 51 open, 8 UNSAT. Rank 1: 2 open, 3 UNSAT. Rank 0: 1 open.
- Caveat: the notebook says `counts.json` counts only ledgered closures. Its rank-4 "open: 0" reflects only that the open list was fully replayed through the filters, not a completed proof pipeline. No SAT or DRAT proof was produced at rank 3 or 4 this session, and no AME hit was claimed.
- The notebook's own dry run (60 s) tested 766 of 766 open rank-four frames, and all exhausted. All 54 open frames at ranks 0 to 2 hit the 5,000-node cap. Rank-three `[341,1578,21120]` stayed unknown at 5,000 nodes.
- The planned SAT phase (reserved about 6,000 s) was never reached. The job died first.

## 3. Suggestions per team

### k2-close
No other team's results exist, so there is nothing cross-team to cite. Suggestions below come only from its own reproducible files:
1. Rerun `run_supervised.py` for the remaining budget. Check `faults.log` and `progress.jsonl` first for the crash cause, since the notebook says a native abort means rerunning. Use `--recheck 4-00214` (see `notebook.md` Reproduce block) to confirm the crash is not data-dependent.
2. Spot-check a sample of `joint:square_six` closures with `audit_joint.py`. The 4-00214 cross-check is a single case, and the 14,430 closures are the largest unverified claim.
3. Replay the historical filters with their original reasons asserted, as the notebook says is scheduled, before any report treats rank 4 as closed.

## 4. Duplicated effort and dead ends to stop

- There is no cross-team duplication, since there is only one team.
- Stop launching the full 10,730 s job before resolving the native crash. It has already faulted twice and died at 1,365 s, which wastes the budget.
- Stop spending the 5,000-node budget on the 54 open frames at ranks 0 to 2. All of them hit the cap again, so the relaxation cannot close them.
- Stop re-scoring the numerical state. The 0.4641016 value from `evo\best_state.npy` is unchanged and does not beat the incumbent.
