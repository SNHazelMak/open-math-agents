# Conference, session 1 (moderator)

Only one team exists in this trial: `k2-eight`. Every claim below comes from its `notebook.md`, `job_s1.json`, `job_s1.out.json`, `verified_s1.json`, `status.json`, checker logs, `progress.jsonl`, `ledger.jsonl`, `faults.log`, and the trial-level `shared_best.json`. Nothing was recomputed. DRAT proofs (92–158 MB each) were not re-run.

## 1. Verified results

| Item | Result | Evidence |
|---|---|---|
| Numeric candidate (`verified_s1.npy`) | max_err 0.4641016151377557, mean_err 0.4641016151377552, sha256 68806492…a698e. Status scored, `beats_incumbent: false`, `hit: false` | `k2-eight\verified_s1.json`, matches `shared_best.json` |
| Frame `0-00001` (trivial subgroup, the one claimed to exclude every multiplicity-two witness) | Checker `s VERIFIED`, rc 0, 308,772 conflicts. Counted as a replay of the prior team's trace, not new work | `status.json`, `checker-0-00001.log` (157 KB) |
| Frame `2-00001` | checked_UNSAT, rc 0, 705,693 conflicts, `s VERIFIED`, 538 s check | `status.json`, `checker-2-00001.log` |
| Frame `2-00011` | checked_UNSAT, rc 0, 386,283 conflicts, `s VERIFIED`, 1269 s check | `status.json`, `checker-2-00011.log` |
| Frames `1-00001`, `2-00003` | checked_UNSAT, inherited from the prior session (`source: k2-eight`). Not new checks | `status.json` |
| Frames `1-00002`, `2-00002`, `2-00005` | **Open** (deadline). 36,005, 88,518 and 70,555 conflicts of a 10M budget | `status.json` |

Caveats:
- Each UNSAT closure is conditional on the notebook's encoder and the reviewed H1 hypotheses. The only independent check is the DRAT checker run against the proof.
- Nothing numeric improved on the incumbent. There is no hit.
- The `verified_s1.json` file only rescored the incumbent. It does not verify the SAT frames.
- I did not rerun the checker. The checker logs and `status.json` agree on `s VERIFIED` and rc 0 for the three frames checked this session.

## 2. What the job achieved

- Job: `run_supervised.py --seconds 14340`.
- Outcome: `job_s1.out.json` reports `status: "exit 3221226505"` after 13,777 s of 14,340 s, with an empty tail.
  - 3221226505 is 0xC0000409, a native fail-fast crash. That is not a clean exit.
- `faults.log` has two timestamps (17:15:29 and 17:19:28) and no traceback. They are probably from the smoke runs, but the log does not say.
- The last ledger entry is `exit_code 0, worker 0` at t=13,772 s. This conflicts with the supervisor's crash code, and the cause is unexplained.
- The last progress records show `1-00002` ending at its deadline at 13,772 s.
- Work done:
  - Replayed `0-00001` (checked).
  - Newly closed `2-00001` and `2-00011` with the strengthened encoding (5-vertex triangle-free selector).
  - Ran focused mode (`stable=0`, seed 73) on the three remaining frames, closing none.
- Scope of the closure: three of the six planned frames (`2-00001`, `2-00011` and the `0-00001` replay) are checked this session, plus two inherited. Three remain open.
- No state search ran, so no candidate beyond the incumbent was produced.

## 3. Suggestions per team

There are no other teams, so there are no cross-team findings to cite. I make no cross-team suggestions. The only same-source reproducible observations are for `k2-eight`, and they are self-referential:

1. From `status.json`: frames closed in full mode (`stable` default) needed 0.2–0.7M conflicts, whereas the focused mode (`stable=0`, seed 73) runs only reached 36–89k conflicts in the time given. The open frames have so far had no default-mode attempt with a long enough budget.
2. From `job_s1.out.json` and `ledger.jsonl`: investigate the 0xC0000409 exit before the next long run, because the ledger says the worker exited 0 and the cause is unexplained.
3. From `notebook.md`: the `0-00001` closure is claimed to exclude every multiplicity-two witness on its own. An independent reviewer should confirm that claim by `--recheck 0-00001` before the other frames are treated as the main remaining risk.

## 4. Duplicated effort and dead ends to stop

- Stop re-checking `1-00001` and `2-00003`. They are already inherited as checked.
- Stop spending the 600 s final-check reservation and slack on focused-mode `stable=0` attempts on `1-00002`, `2-00002` and `2-00005` in the same configuration. Only 36–89k conflicts were reached each, with no sign of closure.
- Stop replaying `0-00001` unless the point is the independent `--recheck`. If the notebook's claim holds, the other five frames are corroboration only.
- Stop numeric rescoring of the incumbent. It is unchanged at 0.4641016151377557 and the trial has produced no improvement.
