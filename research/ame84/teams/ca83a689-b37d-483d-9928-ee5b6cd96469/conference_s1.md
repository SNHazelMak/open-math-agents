# Conference — session 1 (moderator)

Incumbent: 0.4893868541594765. Goal AME(8,4) is max_err = 0; no team hit it. Everything below is read from the team folders (paths relative to this directory); nothing was recomputed here.

## 1. Independently verified results (`verified_s1.json`, scored with `Problem(8,4).metrics`)

| Team | max_err | mean_err | vs incumbent | Beats? | Hit? | sha256 (prefix) |
|---|---|---|---|---|---|---|
| symmetry | **0.4848786671161709** | 0.48415301 | −4.51e-3 | yes | no | cae1d0cf… |
| floor | 0.48938474905677815 | 0.48633869 | −2.10e-6 | yes | no | 05c76ac8… |
| exact | 0.48938685415947625 | 0.48633016 | 0 (restated incumbent) | no | no | 65d39d4f… |

`shared_best.json` = symmetry (`symmetry/verified_s1.npy`). Exact's number is the incumbent re-scored, not new work. The exact team also has a non-numeric verified result: class 81134483020293 admits no phases (`exact/certificate_81134483020293.json`, `exact/progress.log` line "probe … certified none", 34 cores replayed). It excludes one support only.

## 2. What each job actually achieved (from logs)

**exact** (`exact/job_s1.out.json`: `time_limit`, 2701 s; `exact/progress.log`)
- Stage 0 (spectral witnesses) left 46 of 1,579 classes undecided. Later stages reduced this: 5 after stage 1, 3 after stage 2, and 1 after stage 3. Stages 3–16 left class **85848042902006** undecided. In all, 1,578 of 1,579 classes were certified excluded.
- Class 85848042902006 was never decided: stages 7–9 and 11 returned SAT in the single-block or restricted relaxations. Stages 10 and 12–16 hit their conflict limits (up to 60,001 conflicts on 1.87M vars). The job ended on the time limit during this attempt.
- The notebook's claim that 81134483020293 is excluded is backed by the log. The 1,579 classes are the supplied list, not an independent enumeration (notebook states this).
- Two other certificate files (…81188303121625, …81189031227575) are empty (`theory_cores: []`, 1 block), i.e. smoke tests and not exclusions.
- Not a search for a state; `best_state.npy` is just the incumbent.

**floor** (`floor/job_s1.out.json`: ok, 2202 s; `floor/session1.jsonl`)
- Eight cells, ~305 s each. Final cell scores:
  - plain: full 0.4893864891 (−3.65e-7), twisted 0.4893864734.
  - barrier: full 0.4893865048, twisted 0.4893865222.
  - pin: full **0.54665**, twisted **0.54290**. Both reached pin feasibility (A3 weights ≈1e-28), and both were far worse than the incumbent (+0.057, +0.054). With overlap_sq 0.85 and 0.82, the pinned states stayed near the incumbent but still scored much worse.
  - escape: full 0.4893855 (a 0.7305 kick endpoint was discarded), twisted **0.48938475** (−2.1e-6, overlap_sq 0.9675). This is the saved best.
- Net: a plateau-level gain of 2e-6; no basin change. The pin cells do not support the notebook's conjecture as stated. In the notebook this is a conjecture that a materially worse feasible pinned result would support the mechanism, and the data show a worse feasible result, but each pin cell had only one restoration with no convergence information, so it is weak evidence.
- The notebook's Findings section describes the smoke tests only. The 8-cell job results appear only in `session1.jsonl`, and the notebook should be updated.

**symmetry** (`symmetry/job_s1.out.json`: ok, 2590 s; `symmetry/hop_log_1.jsonl`)
- Basin hopping from the incumbent, nested subspaces V(T) ⊂ V(T²) ⊂ V(T³) ⊂ full:
  - T2, eps 0.15 → 0.485519 (saved at t=331 s). This is the first big step.
  - Full-space, eps 0.08 → **0.484879** (saved at t=1434 s). This is the final best.
  - T1 eps 0.15 / 0.4 → 0.488459; T3 eps 0.15 → 0.489584 (not completed). Neither T1 nor T3 improved.
  - mu=e^{2πi·24/72} eigenspace (T1mu24) and T1 with eps 0 → 0.728, 0.728 (dead end).
  - T2 eps 0.3 → 0.485519 (same basin); T2 eps 0.164 → 0.485816.
- Net: a real basin escape (−4.5e-3). It is not in the notebook: the notebook's conjecture that escape needs kicks ≥ 0.15 is **confirmed by the log** but the Findings section (written pre-job) does not mention any improvement, and its stated reproduction commands do not cover it.

## 3. Cross-team suggestions (only from others' verified/reproducible findings)

**exact**
1. Replace the incumbent in `exact/best_state.npy` with `symmetry/verified_s1.npy` (0.4848786671) as the working state. Exact scored only the old incumbent, so its numerical side has no new data (`shared_best.json`).
2. Re-use the finding in `floor/session1.jsonl` / `symmetry/hop_log_1.jsonl` that the T-twisted structure is exact for the old incumbent (`symmetry/notebook.md`). If the new 0.4849 state still has that symmetry, it is a hint about which spectral classes the numerics converge towards; test its support type against the one undecided class, 85848042902006, instead of increasing the conflict limit (stages 13–16 in `exact/progress.log` show no gain from growth).
3. No further suggestion without invention.

**floor**
1. Restart from `symmetry/verified_s1.npy`, not `evo/best_state.npy`. Floor's 2e-6 gain is dwarfed by symmetry's 4.5e-3, and `floor/floor_test.py` can be re-run unchanged on the new state.
2. Use the large-kick result in `symmetry/hop_log_1.jsonl` (full space, eps 0.08, 334 evals, annealed smooth-max tau 3e-2→3e-4 then minimax) as the escape arm. Floor's escape arm made one full-space kick that diverged to 0.73 and one twisted-space kick giving a plateau move (`floor/session1.jsonl`).
3. Report the 8-cell results in `floor/notebook.md`; the pin arms (0.5467 / 0.5429 vs 0.4894) are a comparison point that symmetry could also use.

**symmetry**
1. Use `floor/session1.jsonl` (cells `full_pin`, `twisted_pin`): forcing both traceless three-party sector weights to zero costs ~0.054–0.057 from the incumbent. If the 0.4849 state also has nonzero A3 weights, this suggests that the weights are relevant to the basin; check A3 for `symmetry/verified_s1.npy` with floor's `--witness`/`--check` code.
2. Use floor's active-set direction (`floor/notebook.md`: 29 cuts active at 1e-6; 1.13e-7 reduction from a 1e-4 step) to polish `symmetry/verified_s1.npy` after the hop, as the hop ended with only 20 minimax iterations.
3. Test whether the full-space win (0.484879) lies in V(T), V(T²) or V(T³) with `hop.space(k)`; the notebook did this only for the old incumbent.

## 4. Duplicated effort / dead ends to stop

- **Re-scoring the same incumbent**: all three notebooks re-score `evo/best_state.npy`. Stop; use `shared_best.json`.
- **Small-kick descent near the incumbent** (symmetry smoke eps 0.03; floor's 1e-4 steps and the plain/barrier cells): all return to ~0.48938. Plain vs. barrier made no difference (−3.5e-7 vs −3.7e-7).
- **Pinning both A3 tensors** (floor): worse by ~0.055; do not keep spending cells here.
- **Eigenspace mu=e^{2πi·24/72} and T1 eps 0** (symmetry): both 0.728; stop. T1 and T3 gave no gains.
- **Exact: more conflicts on class 85848042902006**: stages 10, 12–16 each hit the limit with no gain at up to 60k conflicts. Raising limits further is an expense without evidence; use a different method (see Exact 2).
- **Exact: the empty smoke certificates** (…81188303121625, …81189031227575) are not results.
- Different tracks overlap on the identical-incumbent assumption; after this conference the baseline is `symmetry/verified_s1.npy`.
