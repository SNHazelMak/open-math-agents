# AME(8,4) research report (living document)

_Curated summary, updated by the meta-reviewer each round and by the orchestrator's 2-hourly review. Raw signed logs
live in `notes/`; numbers here should be traceable to `leaderboard.jsonl` / `runs/`._

**Question.** Is there a unit vector in $(\mathbb C^4)^{\otimes 8}$ whose every 4-party marginal is maximally mixed
(AME(8,4), equivalently a pure $((8,1,5))_4$ / $((7,4,4))_4$ quantum MDS code)? Lean target:
`OpenQuantumProblem35.ame_8_4_open.R1.H1`.

## Progress

**Best error so far: max_err = 0.5848** (r4s2, GPT-6.2 Sol, round 4, hash 3d4e9ca7ad, seed 0; Σerr² 10.45; 0 = AME
state, numerical solutions reach ~1e-13). **Unconverged** (1 restart, time-limited at 56 s), and its validation PASS
tested the seed screen, not the descent that produced this number (see System lessons).

![Best error vs round](figures/progress.png)

_Left: every (8,4) run (coloured by approach family), best per round, best so far; dashed line = best reached on
AME(8,2), which does not exist. Right: smallest $\sum_\text{cuts}\text{err}^2$ (≈ $A_4/2$, the weight-4 defect).
Regenerate with `py -m engine.plot`._

| round | best this round | best so far | min Σerr² | note |
|---|---|---|---|---|
| 1 | 0.6527 | 0.6527 | 13.76 | PSL(2,7)-invariant critical point (r1s3) |
| 2 | 0.6527 | 0.6527 | 6.00 | same PSL point again (r2s1); r2s3 quantized points with 28–29 exact cuts but max_err 1.0 |
| 3 | 0.6240 | 0.6240 | 9.77 | r3s2 smooth-max descent from near-stabilizer seeds (time-limited); r3s1 hit 0.652668 a 3rd time |
| 4 | 0.5848 | 0.5848 | 10.45 | r4s2 continued the r3s2 basin (0.5848) and found a new equalized basin from a 34/35 F4 graph seed (0.5897); both time-limited |

**Stall rule S2: 3 rounds with < 10% improvement (4.4%, 6.3%) → triggered.**

## Status (after round 4)

| | |
|---|---|
| Best (8,4) max_err | **0.5848** (r4s2 s0); r4s2 s1 0.5897; previous 0.6240 (r3s2) |
| (8,4) hits | none (21 (8,4) runs) |
| `engine.progress` | **PAUSE & REVIEW**: S1 success no; **S2 stagnation YES (3 rounds)**; S3 coverage 3 families (symmetry-subspace, code-support, seeded-deformation) → no; S4 calibration AME(4,6) unsolved → no; S5 budget no |
| Action | run the stall review (agents/stall_review.md) before round 5; round-5 directions below are provisional |
| Validated file versions (round 4) | r4s1 (6cec6aabe5), r4s2 (3d4e9ca7ad, but 20/20 positives solved at the first logged point), r4s3 (f6016eefea) |
| Calibration AME(4,6) | best validated 0.1249 (r4s3), 0.1696 (r3s1); unsolved |
| Credits | 3,578 spent (rounds 1–4) |

## What works

- **Symmetry-reduced smooth optimisation (r1s3 lineage)** finds AME(6,4) and AME(4,4) in < 1 s.
- **Smooth-max (minimax) deformation from near-stabilizer seeds (r3s2 → r4s2)**: 0.6527 → 0.6240 → 0.5848, plus a second
  basin at 0.5897 from a 34/35 F4 graph seed. All restarts time-limited, so the floor is unknown.
- **Exact rank screen of F4 graph states (r4s2)**: finds graphs with 34/35 maximally mixed cuts in both trials.
- **Exact group-code support + mod-2^24 phase solve (r4s1)** solves (5,2), (6,2), (4,3), (4,4), (6,4) exactly
  (skeptic re-ran (6,4) on fresh seeds 4470–4471: exact 0).
- **Non-linear index-d near-OA population search (r4s3)** solves all five positive validation cases alone
  (AME_NO_FALLBACK=1; skeptic reproduced (6,4) 5.3e-14 and (4,4) 4.7e-16 on fresh seeds).
- **Validation gate + file hashes**; skeptic's independent purity recomputation matches `engine/core.py` on all four
  saved round-4 (8,4) states.

## What does not work (and why we think so)

| Approach | Result | Evidence strength |
|---|---|---|
| Cyclic alternating projections (ap_polar) | AME(6,4) stuck at 0.94 | 2 seeds × 20 s |
| DR / RRR / RAAR, averaged projections (r1s1) | AME(6,4) floor 0.56–0.60 | ~12 runs |
| Random-start L-BFGS variants (r1s2) | AME(6,4) floor 0.52–0.62 | ~10 restarts, converged |
| Plain PSL(2,7)/AGL(1,8)-invariant (8,4) | 0.6527 / 0.73–0.78 | many converged restarts, rounds 1–3 |
| Pauli-twisted Hamming / even-weight subspaces (r3s1) | 1.34–1.67 | 23 subspaces, converged; provably empty |
| Linear F_q code supports with free phases (r2s2) | 0.7205 | 2 × 150 s, 9 restarts each |
| Quantized-point deformation (r2s3) | 1.0 (28–29 exact cuts) | 2 × 150 s, 3 restarts each |
| Index-4 non-linear near-OA supports + full-space release (r4s3) | 0.7326 (0.7117 measured) | 2 × 150 s; 7/24 support runs converged, 0/6 full-space stages converged (time-limited) |
| Random index-1/2 group-code supports (r4s1) | no support with dual distance ≥ 5 | 564,669 draws, 0 passed; ~2/3 from families r4s1 says are proved empty |
| Smooth-max minimax from random starts (r4s2 descent) | (4,4) 0.140, (6,4) ~0.51 | skeptic re-test, stationary (grad_tol) |

Lesson: on d = 4 the landscape is glassy; seeds matter more than optimisers, and validation must test the method
actually used on (8,4), not its seeder.

## Mathematical observations

- **(certified, elementary)** An AME(8,4) state has ⟨P⟩ = 0 for every non-identity Pauli on ≤ 4 parties; no ansatz
  forcing an eigenspace of such a P can contain a solution (r3s1).
- **(exact, structure r4)** The 34/35 F4 graph states have A = (1, 0, 0, 0, 30, 720, 4800, 20880, 39105); all 30
  weight-4 stabilizers lie on the two halves of the one bad cut (15 each); covering radius 4 (no coset of min weight
  ≥ 5), so fixing that cut by superposing Pauli-shifted copies needs exact cross-term cancellation.
- **(numerical)** 0.5848 state: LU overlap 0.972 with the r3s2 0.624 state; 29/35 cuts in [0.5, 0.6];
  A_1..4 = 0, 0.0007, 0.17, 20.0; no LU permutation symmetry (an antiunitary relabeling reaches overlap only 0.70).
- **(numerical)** 0.5897 state: new basin, all 35 cuts in [0.566, 0.590]; weight-3 defect concentrated on triple
  {2,3,7} and A4(T) = 0 exactly on the five 4-sets containing it — the descent trades a 3-body defect for 5 cuts.
- **(numerical)** AME(6,4): r4s1/r4s2 hits are hexacode-class (invariant I = 16); two r4s3 hits (I = 1.02, 4.85) are
  not LU-equivalent to the hexacode even after relabeling; isolated vs family undecided (eigensolver unconverged).
- **(unreviewed)** r4s1 argues that index-2 group-code supports, CWS ((7,4,4))_4 with F4/Z2^2 or Z4 labels, and mixed
  Z4/Z2^2 stabilizer AME(8,4) are impossible. Only the CWS part has a saved check (`analysis/r4s1_cws.py`); the rest
  is pen-and-paper and cites a result missing from literature.md. Not citable until reviewed.
- **(proved by structure agent r3, not certified)** index-2 OA supports force a 2×2-block structure on every cut.

## Already ruled out by literature (not by us)

F4 stabilizer and additive codes (Ball–Moreno–Simoens 2025); Z4 stabilizer; canonical Z4 graph states
(Wójcik et al. 2026); minimal support (Bernal 2019). Shadow bounds do not exclude it (Huber–Grassl 2020).

## System lessons (multi-agent process)

- Round 1: duplicated "local descent" → repeats banned; CPU = wall × threads; validation keyed by file hash.
- Round 2: credit cap hit mid-round, resume re-ran searchers → prompts snapshotted per round, one model per searcher.
- Round 3: validation/(8,4) path mismatch, inherited fallbacks, calibration tuning → README rules 8–10.
- Round 4: (a) r4s2's PASS came entirely from exact seeds (20/20 positives solved at the first logged point; its
  descent fails (4,4)/(6,4) from random starts) and its absolute |grad| < 1e-5 stop cannot reach 1e-9; (b) r4s1
  sampled families its own proofs exclude, logged no max_err, returned a random fallback, and left no-go proofs
  unscripted; (c) r4s3 returned a worse iterate than it measured. Fixes: README rules 11–14, report column
  "solved@1st pt", unlogged runs excluded from "best per lineage", searcher step 7, skeptic checks. Budgets were
  respected (8.7 / ~8.7 / 8.95 CPU-min).

## Next directions (round 5, provisional pending the S2 stall review)

1. **algebraic** (extends r4s1) — exhaustively enumerate the open index-2 family (index-4 group codes with
   |B| = 64, d(B) ≥ 5, 1–2 Z4 sites, all 1024 characters) with the exact phase solve, and script no-gos (a)–(c).
2. **code-support** (new) — half-cut block ansatz around the 34/35 F4 graph states: 16 phases + pairing π with the
   bad cut fixed exactly, solved algebraically or by L-BFGS + LM polish.
3. **seeded-deformation** (extends r4s2) — 1–2 long restarts from the 0.5848/0.5897 checkpoints with A3(T) pinned to 0
   by augmented Lagrangian, relative tolerance + LM polish, validated from non-solution seeds (rule 11).
