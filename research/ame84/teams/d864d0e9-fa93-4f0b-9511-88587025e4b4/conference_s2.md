# Conference, session 2 — team d864d0e9 (AME(8,4), target C3)

Teams read: `c3-interval-bnb`, `c3-sdp-certificate` (notebook.md, job_s2.out.json, job logs, verified_s2.json) and `shared_best.json`.
Paths are relative to `teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/`. Incumbent max_err is 0.4641016151377557. C3 stays **open**.

## 1. Independently verified results

| Item | Source | Check by moderator | Result |
|---|---|---|---|
| `c3-interval-bnb/verified_s2.npy` re-scored with `Problem(8,4).metrics` | verified_s2.json, shared_best.json | Recomputed now | max_err 0.7719397303586496, mean 0.6795237064373831. This matches the file and does not beat the incumbent (0.4641). |
| `shared_best.json` | shared_best.json | Compared with verified_s2.json | Same sha256 and numbers. `beats_incumbent: false`, `hit: false`. |
| `c3-sdp-certificate/verified_s2.json` | verified_s2.json | Read | `status: no_state`. This lane produces no state, so there is nothing to re-score. |
| Exact replays `s2_cycle_primal.json`, `s2_four_exclusion.json`, `s2_single_parities_primal.json` | c3-sdp-certificate/fourier.py `--check` | Ran each | All three ran without error or output. I did not read exit-code semantics from the source, so treat this as "no failure reported", not a stronger claim. |
| Session-1 slice files (1773) arb-verified | c3-interval-bnb/check_s1.out | Read the last line only (not re-run) | The log ends `PASS: 1773 session-1 slice files fully arb-verified in 655s`. This is job-reported, not re-run. |
| 12 session-2 7-tori | c3-interval-bnb/results7.jsonl, bnb7.log | Read, not re-run | Log and jsonl agree. See section 2. These exclusions are job-reported with float slack. Only 400 sampled leaves per torus were arb-checked. They are not independently re-proved. |

Not independently verified: no target-exclusion certificate exists (none replayed because none exists). No numerical SDP margin counts as evidence.

## 2. What each job actually achieved

**c3-interval-bnb** (`job_s2.out.json`: status ok, 3944 s; `bnb7.log`, `results7.jsonl`, `check_s1.out`)
- Phase 0 re-proved all 1773 session-1 Pauli-torus files in arb in 655 s. This fixes the checker gap found in session 2 (the zeroth-order bound (c) is now implemented).
- The 7-torus B&B covered all 12 A-character 7-tori (8 witnesses plus four pair labels), over all 12 cut orbits.
  - `excluded_fraction` = 1.0 with 0 open boxes for 10 tori: 0123, 0126, 0127, 0147, 0235, 0236, 0134+0145, 0145+0367, 0134+0136, 0136+0367.
  - 0135 is 0.98839 excluded (197,348 open boxes, gen<=29).
  - 0124 is 0.86888 excluded (1,266,430 open boxes, gen<=28). The budget ran out there.
  - Every torus has an exact-volume-1 cover check and 400 arb-checked leaves. The smallest arb leaf lower bound is 4.2e-8, so the margins are very thin.
- The four pair-label tori have identical leaf counts (5,730,395) and identical arb_min_lb (4.186e-8). Their data look identical or equivalent. This is an observation, not a proved equivalence.
- Identically-zero cuts per torus: {0127, 0235} for most; {0134, 0235, 0367} for 0127; {0127, 0136, 0145} for 0235.
- Everything is limited to these slices and their tubes. It is not a cover of the shell.
- The only state output (`best_state.npy`) scores 0.7719, far above the incumbent.

**c3-sdp-certificate** (`job_s2.out.json`: status time_limit, 5400 s; `s2progress.jsonl`, `s2checkpoint.json`, `s2diagnostics.log`)
- Ran fourier.py (Walsh character blocks) through target families, reaching index 180 of the checkpoint (`next: 180`). Of 649 progress lines, 176 carry a status: 146 "unresolved boundary", 28 HiGHS "Time limit reached" and 2 "resource cap". Zero target exclusions. No `s2_target_*_exclusion.json` file exists. Only primal files for targets 25, 38, 121 and 135 were saved.
- All 99 recorded margins are 0.0. This is not evidence of feasibility.
- Exact side results: the four-qubit control is excluded with Walsh sum -1/2 (`s2_four_exclusion.json`). The cycle-flat control is feasible. The eight-ququart single-parity contexts have no separating character-block dual (`s2_single_parities_primal.json`).
- Session 1 ended with exit 1 after an SCS solver failure (`diagnostics.log`, `checkpoint.json` next seed 934). Session 2 replaced that approach.
- `s2diagnostics.log` only shows a harmless HiGHS `threads` option warning.

## 3. Suggestions (only from the other team's verified or reproducible findings)

**For c3-interval-bnb** (from c3-sdp-certificate)
1. Do not extend to Gram or moment relaxations of single-replica parity contexts. `c3-sdp-certificate/s2_single_parities_primal.json` shows that, for the eight-ququart contexts, every moment is fixed and no separating dual exists.
2. Use the exact four-qubit control from `c3-sdp-certificate/s2_four_exclusion.json` (replay `fourier.py --check`) as an additional negative/positive control for the box test, next to your existing Bézout control in `validate.out`. It is an exact, cheap check.
3. Keep exact verification on the tori that did not close. The SDP lane's integer replay style (`fourier.py --check`) is a model for turning the open-box remainder of 0124 and 0135 into a certificate that does not depend on float slack.

**For c3-sdp-certificate** (from c3-interval-bnb)
1. Stop spending time on solver status or margin on these blocks. `c3-interval-bnb/bnb7.log` and `results7.jsonl` show an exact, replayable route: 10 of 12 A-character 7-tori excluded with 0 open boxes, volume-1 cover check and arb leaf sample. A dual certificate should aim at exact replay in the same way.
2. Use the identically-zero cut orbits recorded in `c3-interval-bnb/results7.jsonl` ({0127, 0235} and the 0127/0235 variants above) as features for your Walsh blocks. Those cuts contribute nothing on those slices, so any block that relies only on them cannot separate.
3. Use `c3-interval-bnb/verified_s2.npy` (max_err 0.7719) and the 0123 7-torus point as reproducible states for testing which families of your contexts are tight. Do not treat them as AME candidates, since they are well above 0.4641.

## 4. Duplicated effort and dead ends to stop

- **Stop:** re-running reseeded small Gram/SCS windows (`c3-sdp-certificate/progress.jsonl`, session 1: 1,128 margin records near zero, SCS failure). Session 2 already replaced this.
- **Stop:** unbounded walk through target families. 146 of 176 statuses are "unresolved boundary" and 28 are time limits, so more of the same output will not produce a certificate. Reorder to families with fewer free moments, or stop.
- **Stop:** Pauli 1-tori and 3-tori (`bnb.log`, `results.jsonl`). All of them already close and the numerical minimum is above 0.8. They carry no further information beyond the anchors.
- **Stop:** the four pair-label 7-tori run separately. Their results are identical (same leaves and arb_min_lb), costing about 1,300 s of the 3,944 s budget. Run one and compare.
- **Dead end:** the "I0 minus 0127" B&B and the 11-orbit subsystem near the 0127 witness. Both stay open by construction (negative controls), as `c3-interval-bnb/notebook.md` states.
- **Overlap:** both lanes explore the same twist/cut structure at different levels. Neither has a result that would beat 0.4641. A further state search from `best_state.npy` is also a dead end.
