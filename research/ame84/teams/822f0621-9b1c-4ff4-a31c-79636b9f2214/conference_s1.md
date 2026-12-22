# Conference, session 1 — team trial 822f0621

Scope: this trial directory contains one team, `r2-support`. Other `teams\<uuid>` directories are separate trials and were not used as evidence. Nothing was recomputed; all values are copied from the files cited.

## 1. Independently verified results

| Team | Artifact | Status | max_err | mean_err | Incumbent | Beats incumbent | Hit |
|---|---|---|---|---|---|---|---|
| r2-support | `r2-support\verified_s1.json` (sha256 bf4139a1…d84), identical to `shared_best.json` | scored | 0.4641016151377555 | 0.464101615137755 | 0.4641016151377557 | no | no |

The score equals the incumbent to rounding (a 2e-16 difference), so there is no improvement and no AME(8,4) hit.

## 2. What the job actually achieved (from logs)

**r2-support**
- `job_s1.json` ran `run_supervised.py --seed 935184 --seconds 8990`. `job_s1.out.json` reports `status: ok, seconds: 8991`, with an empty tail.
- `faults.log` lists seeds 935183, 935182 and 935184 (22:42, 22:43, 22:45). They are the earlier preliminary and dry runs plus the final run.
- The last `progress.jsonl` record is at sec 8988 and covers 64 partitions. The run reached its deadline with no crash and no HIT.
- Per the notebook (no raw log reviewed beyond the tail), finite solver results were:
  - Seed 935182 (60 s dry run): the first three k=2 SAT instances, all d=10, were exhausted with no model. One frame failed rank. The d=11 attempt hit its budget.
  - k=4: of 32 nonlinear plane visits, 30 failed rooted colouring, 2 failed the exact pairing/phase search, and 9 linear visits were skipped. These are visits, not inequivalent classes.
  - The seed 935183 Glucose4 60 s start completed no frame.
- Pen-and-paper results in the notebook, reproducible with the stated one-line checks:
  - Any binary translation period space of dimension ≥7 is excluded for k=2, which rules out all d≤9 frames. This is not a global k=2 exclusion.
  - Local k=2 restriction: each word has at most one distance-two neighbour, and distance one is impossible. The check `31-6*7+15` gives 4.
- The notebook's search results come from the dry-run seed. The final 8990 s run's output is only the verified score and the heartbeat. Its tally of solver outcomes is not in the logs.

## 3. Suggestions from other teams' verified findings

No other team exists in this trial directory, so there are no cross-team findings to cite. None are invented. The only external reference the notebook itself cites is `notes\aletheia\nogo-index12\draft_2.md` §3 (not independently re-read here). Suggestions for r2-support are drawn from its own files:
1. Log per-instance SAT outcomes (frame, d, result, conflicts) from the final run. Today only the dry-run tally is recorded (`r2-support\notebook.md`).
2. Keep k=2 at d≥10 only, since `notebook.md` excludes d≤9.
3. Discard the k=4 nonlinear plane family at the rooted-colouring step (30 of 32 visits failed there). Spend the time on the 2 that reached the exact pairing search.

## 4. Duplicated effort / dead ends to stop

- Do not repeat k=2 frames with d≤9, or translation period dimension ≥7. They are excluded (`r2-support\notebook.md`).
- Do not repeat the Glucose4 start for d=10. It produced no completed frame in 60 s; CaDiCaL195 is the working solver.
- Do not count time or conflict-limited SAT runs as exclusions (the notebook already states this).
- The sampled k=4 families are failing: about 94% die at rooted colouring. Without logging more detail, continuing the same random-frame sampling is a likely dead end.
- Another `r2-support` exists under `teams\7b7e162c-…`. If it is on the same hypothesis, the work is a duplicate. This is unconfirmed, because it is a different trial and was not read.
