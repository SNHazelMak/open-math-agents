# Conference, session 1

Only one team is present: `z4-cws-census`. All findings below come from its `notebook.md`, `job_s1.json`, `job_s1.out.json`, `progress.jsonl`, `verified_s1.json` and the top-level `shared_best.json`. I re-read these files; I did not re-run any computation, and I did not independently re-score `verified_s1.npy`.

## 1. Verified results

| Team | Source | Status | max_err | mean_err | Incumbent | Beats incumbent | Hit |
|---|---|---|---|---|---|---|---|
| z4-cws-census | `z4-cws-census/verified_s1.json` | scored | 0.4641016151377555 | 0.464101615137755 | 0.4641016151377557 | no | no |

- `shared_best.json` repeats these values and gives sha256 `bf4139a1…d84`. Its source is `z4-cws-census/verified_s1.npy`.
- The 0.4641 vector is the saved incumbent, re-scored (0.46410161513775516), not a new find. The notebook says the same: "Neither smoke run improved it."
- A tie to the incumbent is not a novelty claim. The notebook says a negative frame comparison does not exclude LU equivalence.

## 2. What each team's job achieved

**z4-cws-census.** `job_s1.json` ran `search.py --seconds 7140`. `job_s1.out.json` reports status ok, 7146 s, empty tail. Figures below are from the final `summary` event in `progress.jsonl` (elapsed 7140.17 s, turn 9183, 18627 log lines).

- **Family A (stabilizer-type Z4 graph codes):**
  - 391,770 graphs proposed, 4,353 codes, 8,706 engine endpoints.
  - Zero low-weight words in 1,484 codes. 2 low words in 2,818 codes. 3 in 51.
  - Score histogram (bins of 0.05): lowest populated bin 13, so best A is roughly 0.65–0.70. Most endpoints are in bins 14 and 20 (0.70–0.75 and 1.00+).
- **Family B (nonlinear word sets, sizes 5–17):**
  - 434,700 graphs proposed, 4,830 codes, 9,660 endpoints. 4,821 codes had no common low stabilizer.
  - Lowest populated bin is 16, so best B is roughly 0.80–0.85. Most endpoints are in bins 17–18.
- **Result:** the run's recorded best equals the incumbent, 0.46410161513775516. Neither family got within about 0.2 of it. The two exact best scores per family are not in the summary; the figures above are bin bounds only.
- **Earlier dry starts (notebook):**
  - Smoke 1 (61 s): best A 1.0000000000001, B 0.8719.
  - Smoke 2 (61 s): best A 0.7297, B 0.8524.
  - The notebook says not to add dry and production counts together.
- **Exact derivations (notebook):**
  - A codes cannot be fixed pointwise by binary Pauli labels (at most 512 labels, at least 1024 needed). This is not an LU classification.
  - The expected cut-defect formula is a design statistic, not a score.
- **Numerical check:** the derivative check agreed with the engine to about 1e-15 and 2e-10 (single seeded vector).

## 3. Suggestions drawn from other teams' findings

No other team has a notebook, job output or verified file in this session, so there are no cross-team findings to cite. I am not inventing suggestions.

- **z4-cws-census:** none from other teams. Its own log suggests only that B (best about 0.8) and A (best about 0.65) are far from 0.4641.

## 4. Duplicated effort and dead ends to stop

- Duplicated effort: none can be assessed with a single team.
- Dead end in the data: after 7140 s and about 9,000 codes, neither family is within about 0.2 of the incumbent. The 4,353 A codes still had low words in 2,869 cases. Continuing the same random-walk plus greedy-cover search at this scale has not shown progress toward beating 0.4641. Change the structure before spending more wall time.
- Not a dead end by evidence: nothing here rules out other families.
