# AME(8,4) research report (living document)

_Curated summary, updated by the meta-reviewer each round and by the orchestrator's 2-hourly review. Raw signed logs
live in `notes/`; numbers here should be traceable to `leaderboard.jsonl` / `runs/`._

**Question.** Is there a unit vector in $(\mathbb C^4)^{\otimes 8}$ whose every 4-party marginal is maximally mixed
(AME(8,4), equivalently a pure $((8,1,5))_4$ / $((7,4,4))_4$ quantum MDS code)? Lean target:
`OpenQuantumProblem35.ame_8_4_open.R1.H1`.

## Progress

**Best error so far: max_err = 0.5212** (r4s2, GPT-6.2 Sol, hash 3d4e9ca7ad, seed 0; Σerr² 7.89; 0 = AME state,
numerical solutions reach ~1e-13). It came from the post-round-4 long-run continuation of the r4s2 basin
(run 20261209-234632_r4s2), which stopped by itself after 87 s of a 2 h budget, so it is **unconverged**. Its validation
PASS tested the seed screen, not the descent. Round 5 did not improve it.

![Best error vs round](figures/progress.png)

_Left: every (8,4) run (coloured by approach family), best per round, best so far; dashed line = best reached on
AME(8,2), which does not exist. Right: smallest $\sum_\text{cuts}\text{err}^2$. Regenerate with `py -m engine.plot`._

| round | best this round | best so far | min Σerr² | note |
|---|---|---|---|---|
| 1 | 0.6527 | 0.6527 | 13.76 | PSL(2,7)-invariant critical point (r1s3) |
| 2 | 0.6527 | 0.6527 | 6.00 | same PSL point again (r2s1); r2s3 quantized points with 28–29 exact cuts but max_err 1.0 |
| 3 | 0.6240 | 0.6240 | 9.77 | r3s2 smooth-max descent from near-stabilizer seeds (time-limited) |
| 4 | 0.5212 | 0.5212 | 7.89 | r4s2 graph-seeded minimax: 0.5848 in-round, 0.5212 in a long-run continuation |
| 5 | 0.6177 | 0.5212 | 13.09 | no improvement: exploit_r4 sampler (failing hash) 0.6177; r5s3 0.7315 = known 0.73 plateau; r5s1 0.855; r5s2/r5s4 exact, no states |

`engine.progress` lists exploit_r4 under "round 0"; it ran in round 5 (attribution bug, see System lessons).
**Stall rule S2: 1 round** with < 10% improvement since the round-4 stall review reset the count → not triggered.

## Status (after round 5)

| | |
|---|---|
| Best (8,4) max_err | **0.5212** (r4s2 long run); best validated-hash result 0.7315 (r5s3, on the 0.73 plateau) |
| (8,4) hits | none (35 logged (8,4) runs) |
| `engine.progress` | **CONTINUE**. S1 success no; S2 stagnation 1 round → no; S3 coverage 4 families (symmetry-subspace, code-support, seeded-deformation, global-stochastic) → no; S4 calibration "no" in progress, **but r5s1 (validated 2507767612) solved AME(8,5) to 8.84e-14 via the queue** (affine/stabilizer-type solution, so weak evidence); S5 budget no |
| Validated file versions (round 5) | r5s1 2507767612 (36/36, no-seed), r5s2 fbe28e2646 (exact solver), r5s3 5297778f7d (18/18, no-seed); exploit_r4 0533c811c2 **FAILS** (6,4) |
| Closed this round | index-1/2 group-code supports for (8,4) (r5s2 exhaustive, 6.2 s per run; no-gos scripted) |
| Credits | 4,652 logged through round 4 (round 5 not yet logged) |

## What works

- **Graph-seeded minimax deformation (r3s2 → r4s2 → exploit_r4)**: 0.6240 → 0.5848 → 0.5212; exploit_r4's graph starts
  reach 0.6177–0.6429 with full-rank cuts. All runs time-limited or self-stopped early, so the floor is unknown.
- **Exact enumeration with scripted no-gos (r5s2)**: exhaustive in seconds, solves (6,4) and (4,4) on non-group union
  supports, and closes index-1/2 group-code supports for (8,4).
- **Validation that tests the method**: r5s1 and r5s3 pass with no seeds (0/20 and 0/10 solved at the first point);
  skeptic reproduced (4,4)/(6,4) 8/8 on fresh seeds 5950–5951.
- **Metric**: skeptic's independent recomputation matches `engine/core.py` on all four saved round-5 (8,4) states (2e-15).

## What does not work (and why we think so)

| Approach | Result | Evidence strength |
|---|---|---|
| Cyclic / relaxed projections (ap_polar, r1s1) | AME(6,4) floor 0.56–0.94 | ~14 runs; retired |
| Random-start local descent (r1s2, r4s2 descent) | (6,4) 0.51–0.62, (4,4) 0.14 | converged restarts; retired |
| Plain PSL(2,7)/AGL(1,8) symmetry subspaces | 0.6527 / 0.73–0.78 | many converged restarts, rounds 1–3 |
| Pauli-twisted subspaces (r3s1) | 1.34–1.67 | 23 subspaces, converged; provably empty |
| Linear F_q code supports (r2s2) | 0.7205 | 2 × 150 s, 9 restarts each |
| Index-4 near-OA + full-space release (r4s3) | 0.7326 | 2 × 150 s, time-limited |
| Index-1/2 group-code supports (r4s1, r5s2) | no support exists | exhaustive enumeration + scripted no-gos (a)–(c) |
| Cyclotomic cubic phase states (r5s3) | PT 0.91–1.07, pure-phase 0.78, full-space 0.7315 | 4 restarts; PT time-limited, pure-phase stationary (|grad| ~1e-4), release time-limited |
| Half-cut syndrome ansatz on two hard-coded graphs (r5s1) | 0.855 | 4 restarts, best at t = 3 s, no improvement after ~1,900 fits |
| Random/perturbed starts in any full-space descent | 0.7285–0.7304 plateau | exploit_r4 4 × 6 min, r5s3 2 runs, r1s3/r3s1 |
| Cubic state-polynomial SDP (r5s4) | feasible for (8,4): does not decide | AME(7,2) gate passed (0.1575 > 0) |

Lesson: two attractors dominate; random starts fall into a rank-deficient 0.73 plateau, graph seeds reach full-rank
0.52–0.64 basins. Seeds matter more than optimisers.

## Mathematical observations

- **(certified, elementary)** An AME(8,4) state has ⟨P⟩ = 0 for every non-identity Pauli on ≤ 4 parties (r3s1).
- **(exact, scripted: analysis/r5s2_nogo_abc.py)** No additive (8,2^6,5)_4 code with 1–2 rank-≤1 sites, and no
  (8,2^7,5)_4 or (8,2^8,5)_4 code exist, so index-1/2 group-code OA supports cannot carry AME(8,4); not yet human-reviewed.
- **(exact, structure r4)** 34/35 F4 graph states: A = (1,0,0,0,30,720,4800,20880,39105), covering radius 4.
- **(numerical)** The 0.73 plateau: all 35 cut errors equal, A(T) constant per subset size, A_4 ≈ 35.3, ~23/256
  near-zero Schmidt values per cut. Graph-derived basins: full-rank cuts, A_4 = 25–26.5, residual 3-body defect on
  1–2 triples. One plateau state (exploit s1) is LU-invariant under (01)(23)(45)(67).
- **(numerical)** AME(6,4) has at least four non-hexacode LU classes among validation hits (invariant 16 for hexacode;
  r5s1 1/16, r5s2 10–12.25, r5s3 4/16, r4s3 1.02/4.85). r5s3's Z8-phase state was rebuilt by the skeptic (2e-15) and
  is not LU-equivalent to the hexacode (Kempe invariant 43/16384 vs 1/256), hence non-stabilizer.
- **(numerical, SDP)** The cubic (Terwilliger-level) state-polynomial SDP is feasible for (8,4) with enumerator
  (1,0,0,0,0,840,4620,21000,39075); it excludes AME(7,2) (0.1575). Quartic level is research-scale.

## Already ruled out by literature (not by us)

F4 stabilizer and additive codes (Ball–Moreno–Simoens 2025); Z4 stabilizer; canonical Z4 graph states
(Wójcik et al. 2026); minimal support (Bernal 2019). Shadow bounds do not exclude it (Huber–Grassl 2020).

## System lessons (multi-agent process)

- Rounds 1–3: duplicated descent → repeats banned; credit cap mid-round → prompts snapshotted; validation/(8,4) path
  mismatch → rules on fallbacks and calibration.
- Round 4: PASS via exact seeds (20/20 solved at the first point) → no-seed validation, relative tolerances, best-iterate
  return, enumeration over sampling.
- Round 5: (a) r5s1 hard-coded two (8,4) graphs, so its (8,4) path was unvalidated; (b) r5s3's best was a re-measured
  known floor, and two 2 h jobs were queued on it; (c) a failing sampler (exploit_r4) holds ~3 h of queue ahead of
  validated jobs; (d) CRLF→LF re-saves broke hash trust; (e) a queued AME(8,5) hit was invisible to the S4 gate;
  (f) progress puts non-`rNsM` runs in "round 0"; (g) r4s2's 2 h jobs used 87 s. Fixes: README rules F (known floors)
  and Q (queue hygiene), searcher step 6, skeptic queue audit, report `PASS~` line-ending trust and AME(8,5)-as-
  calibration. Pending for the orchestrator: progress round attribution/S4 counting, queue priorities.

## Next directions (round 6)

1. **algebraic** (extends r5s2): exhaustively classify index-4 additive supports D = B^⊥ (B an additive
   (8,2^6,5)_4 code with z = 0) and solve the per-class 35×64 K_{4,4} block conditions with the non-quadratic
   F4(a) Hadamard family; no-seed validation on the (6,4) analogue.
2. **seeded-deformation** (extends r4s2/exploit_r4): minimax from the full-rank 0.52–0.64 checkpoints with a per-cut
   log-det Schmidt-rank barrier and optional (01)(23)(45)(67) LU-equivariance, LM polish, long runs that use their budget.
3. **non-existence** (extends r5s4): block-decompose the 3-copy Gram positivity {P_u⊗P_v⊗P_{u+v}}ψ^{⊗3} and test (8,4),
   gated on excluding AME(7,2) and staying feasible on the positives.
