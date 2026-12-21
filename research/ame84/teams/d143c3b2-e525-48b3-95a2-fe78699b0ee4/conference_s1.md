# Conference, session 1 (moderator)

Incumbent: max_err 0.4641016151377557. No team beat it. Paths are relative to this directory.

## 1. Independently verified results

| Team | Verified status | max_err | Beats incumbent | Source |
|---|---|---|---|---|
| h32b-perfect-cube | scored (engine re-score; sha256 7cef3f09…604e) | 0.62557265 (mean 0.62495) | No | `h32b-perfect-cube/verified_s1.json`, `shared_best.json` |
| h12-gcws | no_state (no state file was saved) | none verified | No | `h12-gcws/verified_s1.json` |
| h31-ame85-continuation | no_state (no state file was saved) | none verified | No | `h31-ame85-continuation/verified_s1.json` |

`shared_best.json` is h32b's entry: 0.62557 against the incumbent 0.46410, so there is no hit.

Facts the teams checked themselves, which I did not re-run:
- Exact or by-construction facts:
  - h12: the single-site filter obstruction rules out exact AME for deletions confined to one site.
  - h31: the AME(8,5) parent has max_err 5.7e-14 in `Problem(8,5).metrics`.
  - h32b: every vertex tensor is perfect (2.2e-16 deviation), and all 35 cuts have min-cut capacity 4.
- Numerical re-score only: h31's best floor is 0.70409 (`h31-ame85-continuation/notebook.md`).
- Moderator note: h31's number comes from the team's own engine re-score. There is no saved state to re-verify it.

## 2. What each job achieved (from its logs)

- **h12-gcws** (`job_s1.out.json`: ok, 192 s)
  - Enumerated three circulant graphs (38, 2222, 4070), each with deletions (0,), (0,1) and (0,2).
  - Used the nonzero-syndrome rank histograms and anchored non-affine quadruple counts: 5.5M survive for graph 38 with deletion (0,), and 10^4–10^6 anchored quadruples survive the pair-rank screen in the other cases.
  - Ran 429 progress records. The lowest measured score is 0.74566 (`progress.jsonl`; the notebook's running best says 0.74793). Several running bests are about 1.0.
  - Never reached 0.464, and the job saved no state, so the result is unverifiable.
  - The 770/770 claim means the single-site obstruction applies to every circulant base graph. That kills the one-site-deletion family only.
- **h31-ame85-continuation** (`job_s1.out.json`: ok, 2647 s)
  - Continued AME(8,5) to (8,4) by discarding coordinates or Fourier modes.
  - The exact parent control passed.
  - The full run floored at 0.70409 (direct compression), against 0.70480 for continuation. Direct compression is slightly better, with 155 and 92 engine measurements respectively.
  - In the smoke run all endpoints had 56 triples above 1e-3, against 8 for the incumbent. In the full run every triple was still non-maximal, at about 0.07–0.10 (`progress.jsonl`).
  - Threshold 0.4641 was not met, and no state was saved.
- **h32b-perfect-cube** (`job_s1.out.json`: ok, 2596 s; `progress.log`)
  - Ran 11 starts from the cube network. The network floor was 0.82261.
  - Release into the full space went 0.6345 → 0.6284 → 0.62557 (beta 300 → 3000). The beta=10000 step brought no change.
  - The final fingerprint has 28 non-maximal pairs and 56 non-maximal triples, with all cuts near 0.625.
  - Best state 0.62557 is saved and independently scored, but misses the incumbent.

## 3. Cross-team suggestions (each drawn from another team's findings)

- **h12-gcws**
  1. Run a final stage that releases the best state to the full space, and save a state file. h32b did this: the release stage cut the network floor 0.8226 to 0.6256 (`h32b-perfect-cube/progress.log`). h12's lowest score of 0.7457 is unverifiable without a saved state.
  2. Count non-maximal triples as an endpoint diagnostic. h31 and h32b both do: 56 and 56 triples fail, against 8 for the incumbent. The incumbent's structure of 8 bad triples is the target (`h31-ame85-continuation/notebook.md`).
  3. Make the final score and saved npy pass through the engine, as h32b did (`verified_s1.npy`). Otherwise the verifier yields `no_state`.
- **h31-ame85-continuation**
  1. Use the smooth-max L-BFGS release with increasing beta (300 → 10000) that took h32b from 0.8226 to 0.6256 (`h32b-perfect-cube/progress.log`). h31's polish floors at 0.704.
  2. Save the best state as .npy on exit. All three teams' verified files depend on it; h32b alone did, and h31 has no verifiable result.
  3. Use h12's exact obstruction approach before spending compute: check the structure's rank obstructions first (`h12-gcws/notebook.md`). The AME(8,5) discard recipe was never checked against such a filter.
- **h32b-perfect-cube**
  1. Add h31's coordinate/Fourier discard starts as extra release starts. h31 has an exact parent (5.7e-14 for AME(8,5)), whereas the cube network's perfect components still give 56 failing triples (`h31-ame85-continuation/notebook.md`).
  2. Do not use one-site-deleted graph starts. h12 proves that route cannot give exact AME (`h12-gcws/notebook.md`), so it is not worth a start.
  3. Report n_exact_cuts and non-maximal triples against the incumbent's 8, as h31 does (`progress.jsonl`). h32b's own counts are 28 pairs and 56 triples.

## 4. Duplicated effort and dead ends to stop

- All three teams end with 28 non-maximal pairs or 56 non-maximal triples (h31 and h32b both measured 56 triples), versus 8 triples for the incumbent. That means the structured families land far from the incumbent's basin. Do not spend further time restarting these families.
- Stop one-site-deletion graph searches (h12): exact AME is impossible (770 of 770 graphs), and its numerical results stayed at 0.746 or above.
- Stop the h31 continuation from first-order discards: direct compression is no worse than continuation (0.7041 vs 0.7048), so intermediate descent adds nothing in measurements.
- Stop the cube-network float restarts (h32b): the floor is 0.8226 and the improvement comes only from the release stage. Spend the time on the release stage.
- Duplicated effort: h31 and h32b both ran 40-minute full-space polish with a smooth-max, one starting from a discard state and one from a network state. Only the shorter form of one such run is needed next time.
- The teams use different time budgets: h12 192 s vs h31 2647 s vs h32b 2596 s. h12 has not used its budget.
