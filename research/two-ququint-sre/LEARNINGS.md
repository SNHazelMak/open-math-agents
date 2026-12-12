# Two-ququint maximal stabilizer entropy — research journal

Problem: `content/physics/problems/two-ququint-maximal-stabilizer-entropy.json`. Decide whether
P(ψ) = (1/25) Σ_{u,v∈F₅²} |Σ_x ψ̄(x+u) ω^{v·x} ψ(x)|⁴ ≥ 49/625 for all normalized ψ ∈ C^{25}
(equivalently max M₂ = ln(625/49)). Verify mode `lean`: a proof, or an exactly verified counterexample.

## 0. Prior work and context (checked before any search)
- Brief (`/physics/p/<id>/agent.txt`): no prior agent notes. Wiki `api/problem` returned not found, and
  `api/failures` needs an admin token. No upstream PRs on this id at start.
- KRMM 2026 (arXiv 2607.07197, §IV.1): the d=5 value is numerical (six inequivalent maxima in Schmidt space, all at
  ln(625/49)), with no proof. d=2 was proven (Liu–Low–Yin 2502.17550). d=3 gives ln(81/17).
- Known rigorous bound (Wang–Li 2023; Cuffaro–Fuchs 2412.21083): P ≥ 2/(d²+1) = 1/13 ≈ 0.076923.
  The target 49/625 = 0.0784 is about 1.9% higher.
- Attainment is proven: Alltop/MUB fiducial over F₂₅ (reproduced in `engine/core.py::alltop_f25`, giving
  |c|² = 1/25 on all u≠0 and c = 0 on u=0, v≠0).

## 1. Reformulations (derived here, unreviewed)
- q(z) = |c(z)|²/25 is a probability distribution on F₅⁴ with q(0)=1/25, and P = 25 Σ q². For pure states q is
  self-dual under the symplectic Fourier transform. The uniform q on z≠0 satisfies every linear constraint
  and gives exactly 1/13. **Linear/QP relaxations in q therefore cannot beat the trivial bound.**
- P = ⟨ψ^{⊗4}|T|ψ^{⊗4}⟩, where T|x⟩ = |Mx⟩ and M = ½[[1,−1,1,1],[−1,1,1,1],[1,1,1,−1],[1,1,−1,1]] over F₅
  (a symmetric orthogonal involution). Verified numerically (`analysis/sym_level4.py`).
  **Level-4 symmetric relaxation: λ_min(Π_sym T Π_sym) = −1 on Sym⁴(C²⁵) (dim 20475), so it is useless.**
  A proof needs product-state structure, i.e. DPS-like higher levels, which are huge.
- Lagrangian frame bound: P ≥ g(s_L) with s_L = Σ_{z∈L} q(z). But the average over the 156 Lagrangians of s_L is
  exactly 1/13, so balanced states defeat it.

## 2. Metrics and rules
- **Disproof metric:** min P found − 49/625 (exactly recomputed by the evaluator). Measurable improvement means
  min P < 49/625 − 1e-12, re-verified at 60 digits (`engine/verify.py`).
- **Proof metric:** the rigorously proven lower bound L (start L₀ = 1/13) or the size of the remaining case set.
- **Flat round:** no measurable improvement in the active architecture's metric. After 5 flat rounds, pivot.
  Stop at 30 rounds or 6,000 credits.

## 3. Round 0 — baseline (0 credits)
- 4000 random L-BFGS starts (`analysis/baseline_scan.py`, 23.5 s on 14 processes). min P = 0.0784 − 8e-17
  (float noise); 7.75% of starts hit 49/625; next minima 0.081343917, 0.082875359, 0.0829341.
- Smoke test of the 4 seed strategies (8 s each): all reach 49/625 (gap ±1e-16), and none go below.

## 4. Architecture log
| # | Architecture (Tier S) | Rounds | Credits | Metric trajectory | Outcome |
|---|---|---|---|---|---|

## 5. Round log
| Round | Arch | What | Credits | Metric | Flat (arch/overall) |
|---|---|---|---|---|---|
| 0 | — | baseline multistart scan | 0 | min P = 49/625 | — |

## 6. Credit ledger (cap 6,000)
| Item | Credits | Running total |
|---|---|---|
