# AME(8,4) research report (living document)

_Curated summary, updated by the meta-reviewer each round and by the orchestrator's 2-hourly review. Raw signed logs
live in `notes/`; numbers here should be traceable to `leaderboard.jsonl` / `runs/`._

**Question.** Is there a unit vector in $(\mathbb C^4)^{\otimes 8}$ whose every 4-party marginal is maximally mixed
(AME(8,4), equivalently a pure $((8,1,5))_4$ / $((7,4,4))_4$ quantum MDS code)? Lean target:
`OpenQuantumProblem35.ame_8_4_open.R1.H1`.

## Status (after round 1)

| | |
|---|---|
| Best (8,4) max_err | **0.6527** (r1s3, PSL(2,7)-invariant subspace; true critical point there). 0 = AME |
| (8,4) hits | none |
| Strategies passing validation | r1s3 (12/12 on the old suite; must be re-validated on the extended suite incl. (4,4), (8,2)) |
| Rounds / credits | 1 round, 790 credits; round 2 running (cap 1000) |

## What works

- **Symmetry-reduced smooth optimisation (r1s3).** L-BFGS on $\sum_\text{cuts}\|D\,MM^\dagger-I\|^2$ inside a
  group-invariant subspace, then Levenberg–Marquardt polish. Finds AME(6,4) in < 1 s with a PSL(2,5)-invariant ansatz
  (4/4 fresh seeds), AME(4,4) in 0.04 s. Only strategy so far that passes validation.
- **Validation gate.** Known cases separate "exists" from "doesn't" cleanly: AME(5,2), (6,2), (4,3), (4,4), (6,4) found to
  1e-13; no false hits on (4,2), (7,2), (8,2). Skeptic independently re-checked the metric (einsum, mpmath 40 digits).
- **Fast linear algebra.** Single-threaded BLAS + thread pool over cuts with polar via `eigh(MM†)`: 35-cut (8,4) sweep
  in 0.43 s instead of 5–7 s (r1s1).

## What does not work (and why we think so)

| Approach | Result | Evidence strength |
|---|---|---|
| Cyclic alternating projections (ap_polar) | AME(6,4) stuck at 0.94 | 2 seeds × 20 s |
| Douglas–Rachford / RRR / RAAR, averaged projections, continuation (r1s1) | AME(6,4) floor 0.56–0.60, every variant | ~12 runs; all cuts equally bad → basin problem, not algorithm |
| Random-start L-BFGS / log-det / real-only / phase-only (r1s2) | AME(6,4) floor 0.52–0.62 | ~10 restarts, genuine local minima (f ≈ 132–138) |
| Plain permutation-invariant (8,4): AGL(1,8) | 0.735–0.738 | ~12 restarts, converged |
| Plain permutation-invariant (8,4): PSL(2,7) | 0.653 / 0.758 / 0.780 | only 3 restarts: **inconclusive** |
| Z_8 cyclic with local twist | 0.735–0.77 | runs hit time limit: **not a dead end** |

Lesson: on d = 4 the loss landscape from random starts is glassy; the start/subspace matters more than the optimiser.

## Mathematical observations (numerical, not certified)

- (8,4) near-solutions are almost **3-uniform**: Shor–Laflamme $A_1..A_3 \approx 0$, error is almost all in $A_4$
  (26–35; AME needs 0). The problem is "kill $A_4$ while staying 3-uniform".
- Most AME(6,4) states found are **not LU-equivalent to the hexacode** (several LU classes, non-stabilizer,
  non-minimal-support) → d = 4 AME states likely form positive-dimensional non-stabilizer families, so the stabilizer
  no-go for (8,4) is weak evidence against existence. (Check: tangent-space dimension at the hexacode.)
- AME(6,4) via AME(6,2)⊗AME(6,2) is LU-equivalent to the hexacode, so (6,4) alone is weak evidence of d = 4 ability.

## Already ruled out by literature (not by us)

F4 stabilizer and additive codes (Ball–Moreno–Simoens 2025); Z4 stabilizer; canonical Z4 graph states
(Wójcik et al. 2026); minimal support (Bernal 2019). Shadow bounds do not exclude it (Huber–Grassl 2020).

## System lessons (multi-agent process)

- Round 1: two of three searchers duplicated "local descent on a purity loss" → banned repeats in the searcher prompt.
- Budget overruns from threaded runs → CPU time now counted as wall × threads.
- Notes overclaimed (means over cuts reported as over restarts; time-limited runs called dead ends) → rule 6 requires
  restart counts and convergence status; skeptic audits notes.
- Validation was keyed by strategy name → now keyed by file hash; (8,4) results marked trusted only for validated hashes.

## Next directions (round 2, running)

1. Twisted symmetry: PSL(2,7)/AGL(1,8)/Z_8 with per-site Pauli/phase twists and characters.
2. Phase ansatz supported on an F4 code of strength 4 (diagonal marginals uniform by construction).
3. Deform 3-uniform F4 [[8,0,4]] stabilizer states, minimising $A_4$, with basin hopping.
