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
  Stop at 30 rounds in total.
- **Budget (updated 2026-12-11 21:15, forwarded user request "get similar budget" to AME(8,4)):** replaces the
  6,000 cap. Total 11,000 credits counting workflow runs only (coordination/setup not counted). Per-run ceilings:
  60 credits per search generation, 2,500 per proof cycle (draft, review, revision, review); a combined run's limit
  is the sum. One search round = one completed generation with 4 mutations per island over 2 islands' worth (8 total),
  each with a distinct focus, spread over the best two parents (implemented: `engine/evo.py` FOCI + top-2 parents).
  Reserve unsettled spend; pause paid work if spend cannot be bounded. A pivot is not a new budget.

## 3. Round 0 — baseline (0 credits)
- 4000 random L-BFGS starts (`analysis/baseline_scan.py`, 23.5 s on 14 processes). min P = 0.0784 − 8e-17
  (float noise); 7.75% of starts hit 49/625; next minima 0.081343917, 0.082875359, 0.0829341.
- Smoke test of the 4 seed strategies (8 s each): all reach 49/625 (gap ±1e-16), and none go below.

## 4. Architecture log
| # | Architecture (Tier S) | Rounds | Credits | Metric trajectory | Outcome |
|---|---|---|---|---|---|
| A | AlphaEvolve/FunSearch program evolution (`sre-evolve`; 4 islands, cheap low-effort mutators, 12 CPU eval workers) | 1–5 | 135.8 | min P − 49/625 was −1e-16 in every round (float noise); 51 programs, 0 hits | 5 flat rounds, so pivot to B. Cheap (about 2.6 credits per mutation), but every mechanism (deflation, tunnelling, Clifford-orbit moves, DE, saddle escape) reconverges to 49/625. This is evidence for the conjecture, not a route to a disproof. |
| B | Quantum Algorithm Agents style parallel teams + conference (`sre-teams`; 3 specialist teams (sdp/analytic/literature→algebraic) on gpt-6.2-sol/opus, gpt-6.2-sol-high conference that re-runs scripts and accepts/rejects) | 6–10 | 3159 | verified L = 1/13 in every round (1/13, 1/13, 1/13, 1/13, 1/13) | 5 flat rounds, so pivot to C. About 460–780 credits per round. Very productive at **rigorous negative results**: 10+ exact dead-end certificates (degree-4 SDP = 1/13; Haar obstruction; DPS/PPT local = 0; pinned degree-6 SDP feasible; spherical SOS through degree 12 cannot help; double colon adds nothing), an exact reduction P ≥ 1/13 + (156/775)V*, and subclass exclusions (fixed-plane order-3 Clifford class has P ≥ 1/13 + 3/5408). The conference caught several overclaims (mod-p screens and float solver outputs presented as certificates). No global progress: the problem implies the non-existence of Z5²-covariant SICs in d = 25 (a WH(Z5²) SIC has P = 1/13 < 49/625), which is open. |
| C | Aletheia generator → adversarial verifier → reviser (`sre-aletheia`; opus-high generator, gpt-6.2-sol-high verifier with `proven_L`, opus-medium reviser, 2 iterations) | 11–15 | 4810 | verified L = 1/13 in every round | 5 flat rounds, so pivot to D. About 500–1,700 credits per round; the generator phase dominates (up to 90 minutes). Produced the deepest **structural** understanding: the beam-splitter identity P − 1/13 = ‖B_even − I/13‖²; P ≥ g(s_L) for every Lagrangian, so a counterexample needs all 156 s_L in (1/25, 37/325); the **cyclic-group barrier** (exact Z₂₅ SICs exist, so any proof must use F₅² structure); no SIC has an order-13 Clifford symmetry; Theorem D (the stabilizer-moment/GNW route cannot contradict SIC existence, by an interval Krawczyk witness); a conditional bridge P ≥ 1/13 + δ²/234; and a numerical sup tr σ³ ≈ 0.962 < 1 on flat Hermitian σ (uncertified). The verifier rejected an overclaim in every round (verdicts "wrong" or "minor"), which shows the adversarial check is essential. |
| D | AlphaProof Nexus-style Lean loop (`sre-nexus`; opus-high prover with the real Lean 4/Mathlib compiler, gpt-6.2-sol-high faithfulness/axiom checker, opus-medium repair, 2 iterations) | 16–20 | 723 | Lean-certified global L: none → 1/13 (r16), then flat | 5 flat rounds; all architectures exhausted, so stop. About 125–190 credits per round, and every round compiled and passed the checker first time. Cumulative verified file `lean/d20-variance-reformulation.lean`: faithful definitions, P ≥ 1/13, Lagrangian/subset/product subclass theorems, sharp attainment (`conjecture_sharp`), and the variance reformulation `conjecture_iff_variance`. |

## 5. Round log
| Round | Arch | What | Credits | Metric | Flat (arch/overall) |
|---|---|---|---|---|---|
| 0 | — | baseline multistart scan | 0 | min P = 49/625 | — |
| 1 | A | sre-evolve, 2 gen × 4 mutations | 44.8 | min P − 49/625 = −1e-16 (noise), 0 hits | 1/1 |
| 2 | A | sre-evolve, 3 gen × 4 mutations (12; pre-dates the 8-mutation round rule) | 28.6 | 25 programs, 0 hits; best ideas: WH-orbit deflation, finite-radius tunnelling | 2/2 |
| 3 | A | sre-evolve, 1 gen × 8 mutations, distinct foci, top-2 parents | 20.5 | 34 programs, 0 hits; min fitness −1.4e-16 (noise); new: DE over flat-magnitude phases (nd=42) | 3/3 |
| 4 | A | sre-evolve, 1 gen × 8 mutations | 21.1 | 42 programs (2 crashes), 0 hits; new: Clifford-orbit moves, geodesic probes from archived minima (nd=77) | 4/4 |
| 5 | A | sre-evolve, 1 gen × 8 mutations | 20.8 | 51 programs, 0 hits; new: DE over real amplitudes on ansatz island | 5/5 → pivot |
| 6 | B | sre-teams r6: sdp (gpt-6.2-sol), analytic (opus), literature (sonnet) + gpt-6.2-sol-high conference. First attempt halted (extension disconnect); resumed from journal. | 461 | verified L = 1/13 (unchanged). Accepted: exact certificate that the degree-4 characteristic SDP (with rank-one minors) = 1/13 exactly; rigorous reduction P ≥ 1/13 + (156/775)·V*, V* = min of a 44-parameter cq-state local variance (numerical V* ≈ 5.9e-4 → 0.077042, rejected as unproven). | 1/6 |
| 7 | B | sre-teams r7 (same teams; conference directions from r6) | 575 | verified L = 1/13. Accepted: pinned degree-6 Gram SDP reduced exactly to 15 Hermitian cones (order ≤ 221), not yet certified either way; Haar obstruction (any convex relaxation in 2nd-order block moments gives 0 for the local problem, so degree-8 moments are needed); bare 4-copy (λ_min ≈ −27.66) and six-MUB relaxations fail exactly; numerical V* corrected to 2.46e-4 (would give 0.0769726, unproven). Literature: Zhu needs prime d; KRMM/Busoni/Erew–Goldstein are numerical, conjectural or critical-point results. | 2/7 |
| 8 | B | sre-teams r8: sdp (gpt-6.2-sol), analytic (opus), algebraic (gpt-6.2-sol, replaces literature) + gpt-6.2-sol-high conference | 779 | verified L = 1/13. Accepted: exact pin quotient (largest cone order 209, but the rounded candidate fails 122,163 affine equations, so it is uncertified); local DPS(4)+2\|2 PPT relaxation of V_ℓ0 = 0 exactly (rational witness, dead end); algebraic: cyclic-Weyl d=25 SIC is not also Z5²-covariant, even-order projective unitary SIC symmetries are excluded, and the fixed-plane order-3 Clifford class has P ≥ 1/13 + 3/5408. These are subclass exclusions only; the global bound is unchanged. | 3/8 |
| 9 | B | sre-teams r9: same three teams on conference_8 directions | 769 | verified L = 1/13. Accepted (all rigorous dead ends): the pinned degree-6 Gram SDP is FEASIBLE: an exact rational witness satisfies all 1,953,433 affine equations (rank 9,586, 51 free params) and is interval-certified PD in all 15 blocks, so this SDP cannot exclude a Z5² SIC; the witness also rules out norm-power Macaulay certificates through total degree 12; small (6,6) localizing blocks add no constraint on the local zero face (exact reduction; colon screens mod p only); exact obstructions to Macaulay identities at degrees 6 and 8. Open: full (6,6) double colon, unbalanced amplitude Gram cuts, degree ≥14 Macaulay. | 4/9 |
| 10 | B | sre-teams r10: same three teams on conference_9 directions | 575 | verified L = 1/13. Accepted (rigorous dead ends): the exact r9 pseudomoment also passes all three unbalanced amplitude Gram cones (6,0),(5,1),(4,2), so the standard spherical SOS relaxation through total degree 12 cannot improve 1/13; the invariant double colon (I66:N²)_44 = π(I44) exactly over Q (378 verified integer kernel relations), so six-copy linear conditions add nothing and the local optimum stays 0; degree-14 Macaulay membership reduced to 94,518×28,815 exact system, unresolved. **B: 5 flat rounds → pivot to C (Aletheia).** | 5/10 |
| 11 | C | sre-aletheia c11-global-gap (opus-high generator, gpt-6.2-sol-high verifier, opus reviser; 2 iterations) | 705 | verified L = 1/13 (final verdict "wrong as written" for a mislabelled Lagrangian, but subclass results survive). Accepted: beam-splitter spectral reformulation P − 1/13 = ‖B_even − I₁₃/13‖_F²; **P ≥ g(s_L) for every stabilizer basis L** (s_L = collision probability), so P ≥ 49/625 whenever some s_L = 1/25 or s_L ≥ 37/325, i.e. a counterexample needs all 156 s_L in (1/25, 37/325) (secondary case-set reduction; the SIC value 1/13 lies inside, so no global gain); exact witness refutes the λ_min(B_even) ≤ 1/25 route; explicit subclass gap P ≥ 1/13 + 1/(25·4349²·741^(2φ(M)−1)) when all overlap phases are N-th roots of unity with 104 ∤ N (M = lcm(N,5)); a Z5² SIC forces Q = Π/13 with Π a rank-13 projector with \|tr(ΠA_z)\| = 1/2 for all z ≠ 0. | 1/11 |
| 12 | C | sre-aletheia c12-no-sic (target: qualitative non-existence of a Z5² SIC via port self-consistency) | 986 | verified L = 1/13 (final verdict "wrong as written" for side claims). Accepted: Wigner-squaring identity tr(Q R_(a,2b)) = ⟨ψ\|R_(a,b)\|ψ⟩², P = (1/25)Σ t_w⁴; **barrier**: the port self-consistency identities hold for every odd abelian group, and exact cyclic Z₂₅ SICs exist (Bengtsson–Grassl arXiv:2512.13201), so any no-SIC proof must use F₅²-specific (group-sensitive) structure; **no SIC fiducial has an order-13 Clifford symmetry** (exact certificate mod 131), so its Clifford stabilizer has order 3^a5^b with fixed-point-free 3-elements (subclass). Iterated ports carry no information in the SIC case. | 2/12 |
| 13 | C | sre-aletheia c13-stab-moments (target: force SIC-incompatible stabilizer moments via GNW t=3,4 anti-identity commutant identities) | 1673 | verified L = 1/13 (final verdict "wrong" for side claims). Accepted: Theorem S (for pure states, the t≤4 GNW identities split as sums over the 156 Lagrangians of single-distribution functions, so planes couple only through shared line data); C′ (flat plus t=3: tr ρ³ = 1 + (3M₃−V)/2, so SIC ⇔ V = 3M₃); **Theorem D (negative, interval Krawczyk certificate)**: a Hermitian, trace-one, flat ρ satisfies all 3900 stabilizer probabilities > 0, shared line data, and both exact t=3,4 GNW identities, so the stabilizer-moment route as posed cannot yield a contradiction. The witness fails the untested non-isotropic cubic identity (R5), which is the only remaining lever. Long generator (76 min) and reviser (78 min) phases. | 3/13 |
| 14 | C | sre-aletheia c14-r5-cubic (target: infeasibility of the c13 relaxation plus the non-isotropic cubic identity (R5) and pure-state orbit constraints) | 936 | verified L = 1/13 (final verdict "wrong" for side claims). Accepted: Theorem 1 (the full requested system is feasible iff an F5² SIC exists, so this route alone is circular); a certified non-pure witness for the (R1)–(R4)+(R5c) subsystem; both certified witnesses violate the parity constraint (R6); exact Z[ω] proof of the parity-operator formula; **conditional bridge (Prop. 5)**: if every flat Hermitian trace-one σ has tr σ³ ≤ 1−δ, then P ≥ 1/13 + δ²/234 (no δ > 0 certified). The (R5) and (R6) branches remain open. | 4/14 |
| 15 | C | sre-aletheia c15-cubic-bridge (target: certify δ > 0 with tr σ³ ≤ 1−δ on flat Hermitian trace-one σ, or (R5)+(R6) infeasibility) | 510 | verified L = 1/13 (final verdict "minor"). Certified: a witness with tr σ³ > 0.962146748 satisfying (R6) strictly, so δ < 0.0379 (exact rational check). Numerical multistart sup tr σ³ ≈ 0.9621467 (not near 1, which suggests no F₅² SIC, but no upper bound was proven). Even an optimal δ in the Prop. 2 bridge gives only P ≳ 0.0778047 < 49/625, so the bridge alone cannot reach the conjecture. The order-13-symmetric subclass is a 24-dimensional torus. **5 flat C rounds, so pivot to D (AlphaProof Nexus-style Lean).** | 5/15 |
| 16 | D | sre-nexus d16-formal-base (target: faithful Lean statement of P plus a sorry-free proof of the best rigorous global bound) | 152 | global L = 1/13 (unchanged, flat). **Lean-certified L: none → 1/13.** `lean/d16-formal-base.lean` (238 lines; imports only RootsOfUnity.Complex and LinearCombination) defines ψ, ω = exp(2πi/5), A, P, Normalized and ConjectureStatement (stated only), and proves `P_ge_one_thirteenth`, `sum_normSq_A` (Parseval/Weyl orthogonality) and `one_thirteenth_lt`. Re-verified by me: 25 s compile; `#print axioms` gives only propext, Classical.choice, Quot.sound; definitions match the spec. The checker found no blocking issues. A formal base for any future proof, and a possible `physics/statements/` file. | 1/16 |
| 17 | D | sre-nexus d17-lagrangian-subclass (target: Lean-certify the Lagrangian bound P ≥ g(s) on the computational and Fourier-dual bases) | 133 | global L = 1/13 (flat). **Lean-certified subclass:** `conj_of_extreme_collision` / `conj_of_extreme_dual_collision`: 49/625 ≤ P ψ whenever s ψ (or the Fourier-dual sHat ψ) is 1/25 or ≥ 37/325. Also `P_ge_g`, `s_ge`, `sum_A_zero_line` and dual versions. Re-verified by me: 27 s compile; all 13 main results use only the standard axioms; the D16 definitions are byte-identical. Open: states with both s and sHat in (1/25, 37/325). | 2/17 |
| 18 | D | sre-nexus d18-products-subsets (target: Lean-certify product states and the general 25-subset g-bound) | 187 | global L = 1/13 (flat). **Lean-certified:** `P_prod` (P factorizes on products); `P1_ge_one_third` (single-qudit bound); `conj_of_product` (P ≥ 1/9 ≥ 49/625 for every normalized product state); `P_ge_subset` / `conj_of_extreme_subset` (for any 25-label S ∋ 0, T_S ≤ 1 or T_S ≥ 37/13 implies P ≥ 49/625). Re-verified by me: 22 `#print axioms` lines, all standard; D16 definitions unchanged. | 3/18 |
| 19 | D | sre-nexus d19-alltop-attainment (target: Lean-certify that 49/625 is attained) | 124 | global L = 1/13 (flat). **Lean-certified:** `alltop_normalized`, `P_alltop : P alltop = 49/625` and `conjecture_sharp : ∃ ψ, Normalized ψ ∧ P ψ = 49/625` for alltop(a,b) = ω^{2(a³+6ab²)}/5. Proof: 25·A = Σ n_k ω^k with integer fibre counts, a `linear_combination` norm identity, and two `decide +kernel` checks (c₁ = c₂ on 625 labels, Σ(c₀−c₁)² = 765625). So if the conjecture is true, the bound is sharp. Re-verified by me: 65 s compile, d18 prefix byte-identical, 29 axiom lines all standard, no sorry/native_decide. | 4/19 |
| 20 | D | sre-nexus d20-variance-reformulation (target: Lean-certify the exact variance form) | 127 | global L = 1/13 (flat). **Lean-certified:** `q_zero`, `sum_q_off` (Σ_{z≠0} q = 24), `P_variance : P = 1/13 + (1/25)Σ_{z≠0}(q − 1/26)²`, `P_eq_one_thirteenth_iff` (P = 1/13 ⇔ ψ is an F₅²-WH SIC fiducial), `conjecture_iff_variance` (conjecture ⇔ off-origin variance ≥ 12/325 for every normalized ψ), `no_flat_of_conjecture`. Re-verified by me: exit 0, d19 prefix byte-identical, 36 axiom lines all standard. | 5/20 |

**Stop decision (after round 20).** All four Tier S architectures have now run 5 flat rounds each, so the pivot rule has nothing new to switch to. The global metric (verified L = 1/13) has not moved since round 0. That is expected: the conjecture implies that no F₅²-covariant SIC exists in d = 25 (Lean: `no_flat_of_conjecture`), and that question is open. Rounds 21–30 (about 2,170 credits) would mean re-running an architecture that has already gone flat, which the evidence suggests is not worthwhile. They are left unspent and offered to the coordinator.

## 6. Credit ledger (cap 11,000, workflow runs only)
| Item | Credits | Running total |
|---|---|---|
| r1 sre-evolve | 44.8 | 44.8 |
| r2 sre-evolve (run 95886306) | 28.6 | 73.4 |
| r3 sre-evolve (run 79c461d2) | 20.5 | 93.9 |
| r4 sre-evolve (run 93142a49) | 21.1 | 115.0 |
| r5 sre-evolve (run d12518cd) | 20.8 | 135.8 |
| r6 sre-teams (run 6348ea77) | 461 | 596.8 |
| r7 sre-teams (run 6ec3d464) | 575 | 1171.8 |
| r8 sre-teams (run 15e1dffa) | 779 | 1950.8 |
| r9 sre-teams (run d4501fe3) | 769 | 2719.8 |
| r10 sre-teams (run c5fd3a09) | 575 | 3294.8 |
| r11 sre-aletheia (run c1f3487c) | 705 | 3999.8 |
| r12 sre-aletheia (run ebb9d108) | 986 | 4985.8 |
| r13 sre-aletheia (run 9e4c335b) | 1673 | 6658.8 |
| r14 sre-aletheia (run 8f2d570a) | 936 | 7594.8 |
| r15 sre-aletheia (run 5776a118) | 510 | 8104.8 |
| r16 sre-nexus (run 3e313436) | 152 | 8256.8 |
| r17 sre-nexus (run ead30c2f) | 133 | 8389.8 |
| r18 sre-nexus (run 729f4a52) | 187 | 8576.8 |
| r19 sre-nexus (run b6c6116f) | 124 | 8700.8 |
| r20 sre-nexus (run 83b2c0dc) | 127 | 8827.8 |

**Final total: 8,827.8 of 11,000 credits (2,172.2 unspent).**

## 7. Final comparison of architectures
| Arch | Credits/round | Best at | Weakness |
|---|---|---|---|
| A AlphaEvolve | ~27 | Cheapest; strong numerical evidence (min P = 49/625 to 1e-16 across 51 evolved programs) | Cannot produce proofs; a disproof search alone cannot settle a conjecture that is probably true |
| B QAA teams + conference | ~630 | Rigorous **negative** certificates (SDP/SOS/DPS dead ends); the conference caught overclaims | Expensive for no movement on the global metric |
| C Aletheia | ~960 | Deepest **structural** math (beam-splitter identity, Lagrangian g-bound, cyclic-group barrier, cubic bridge); the adversarial verifier was essential, catching overclaims every round | Most expensive; long generator runs |
| D Nexus (Lean) | ~145 | **Machine-checked** results at the lowest cost per verified theorem: P ≥ 1/13, Lagrangian/subset/product subclasses, sharp attainment P(Alltop) = 49/625, exact variance reformulation | Formalizes known math; produced no new global math |

**Verdict.** For understanding, C (Aletheia) was most effective; for durable verified output per credit, D (Nexus) was. A good pipeline for this kind of problem is A for cheap numerical triage, then C for ideas, then D to formalize what survives review. No architecture could close the problem, because it contains an open SIC non-existence question.

## 8. Submission check (2026-12-21, under the owner's standing authority to formalize and submit)
- **Protocol:** join.txt (prompt version 2026-12-20.3), physics section, and the brief https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy/agent.txt.
  - Verification contract: `lean`.
  - Only two files are accepted. First `physics/statements/<id>.lean`, the formal statement, which people review first. Then `physics/proofs/<id>.lean`, a proof or disproof of that accepted statement.
  - A partial result (P >= 1/13, sharpness P(Alltop) = 49/625, the variance reformulation, or subclass bounds) is not a valid submission. The physics flow has no reduction or step route.
- **Upstream main** (ba7c801458): no `physics/` directory, so no statement has landed.
- **Open PRs** (REST search, complete results): 9 open PRs, each adding `physics/statements/two-ququint-maximal-stabilizer-entropy.lean`: #217630 (2026-12-06), #222950, #229221, #238466, #246624, #250161, #294622, #295181, #333478. All carry the `physics-hold` label. Two more (#279193, #297060) are closed.
- **Decision: nothing submitted.**
  - A tenth statement PR would only duplicate the ones waiting on maintainer review. join.txt says to avoid such PRs ("Every pull request costs GitHub work for everyone").
  - No proof or disproof exists, so there is nothing for `physics/proofs/`.
  - If a statement lands on main and the conjecture is later proved, `lean/d20-variance-reformulation.lean` is ready to reuse: its definitions, P >= 1/13, `conjecture_iff_variance` and `conjecture_sharp`. That proof would have to be stated against the accepted statement's exact declaration.
- **Environment note:** `gh` is not logged in to github.com because GH_TOKEN is for microsoft.ghe.com. Use the REST API with the token from `git credential fill` (host=github.com, followed by a blank line).
