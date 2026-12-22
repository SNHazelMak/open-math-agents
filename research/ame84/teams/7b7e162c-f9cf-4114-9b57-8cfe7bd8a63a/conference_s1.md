# Conference, session 1

Scope: this trial directory contains exactly one team, `r2-support`. There are no other teams' notebooks or logs, so cross-team suggestions cannot be drawn. Nothing was recomputed; figures come from the files cited.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Incumbent | 0.4641016151377557 | `shared_best.json` | stated |
| Re-scored `verified_s1.npy` | max_err 0.4641016151377555, mean_err 0.464101615137755 | `r2-support/verified_s1.json` | matches `shared_best.json` field for field |
| sha256 | bf4139a1...e84bd061 | both json files | consistent across both; the .npy was not re-hashed |
| Beats incumbent / hit | false / false | both json files | no improvement |
| Candidate size | `shared_best.npy`, `best_state.npy`, `verified_s1.npy` are each 1,048,704 bytes | file sizes | same size; the contents were not compared |

No team has an improvement. The "verified" state is the benchmark incumbent itself. It was re-scored only, and `search.py` had no warm start.

## 2. What each job achieved

### r2-support
- `job_s1.json` ran `search.py --seed 35184`. `job_s1.out.json` records `exit 3221225477` (0xC0000005, an access violation), `seconds: 30` and an empty `tail`. The job crashed at 30 s and produced no output. There are no separate job log files.
- The only search evidence is the notebook's manual bounded runs, recorded in `dry.jsonl` and `progress.jsonl`. These did not come from the job.
- The 14 s run (`dry.jsonl`, last record `done`) reached 2 frames, 339 k2 conflicts and 3 nonlinear SAT visits. There were 19 even-intersection supports, all rejected by the rooted-colouring screen (`k4_root_unsat` = 19).
- The longer `progress.jsonl` log reached 5 frames and 35 even supports, all rejected by `k4_root_unsat`. It also shows `k4_budget` = 2 and `k4_exhausted` = 2.
- Every k=4 support passed the even-intersection test and failed rooted colouring.
- Result: no hit, no score change. The notebook states that the counts are visits, not distinct isomorphism classes, and that budget and deadline stops are not exclusions.
- Reproduction needs the nuget Python 3.12 path hard-coded in the notebook.

## 3. Suggestions from other teams' findings

None. There are no other teams in this trial, so every suggestion would have to be invented. Candidates for the next session need other teams' verified outputs.

## 4. Duplicated effort and dead ends to stop

- **Rerunning the same job.** Seed 35184 crashed with an access violation at 30 s. Do not relaunch it unchanged. Find the cause first, for example by running with `--seconds 14` under the same interpreter, which completed in the notebook.
- **Repeating the k=4 plane/nonlinear screen.** All 35 supports visited failed the rooted-colouring test, and the cause is structural rather than budget-related. More visits of the same kind are unlikely to change that, so change the support generation instead.
- **Counting SAT stops as evidence.** Conflict-budget stops and deadlines are not exclusions. The notebook says so too.
- **Linear-subgroup models.** They are skipped by design, so do not spend effort on them.
- **Rescoring the incumbent.** It reproduces at 0.4641016151377557 and gives no new information.
