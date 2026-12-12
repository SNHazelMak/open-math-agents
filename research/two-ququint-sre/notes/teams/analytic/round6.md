# Team analytic, round 6

**Best rigorously claimed lower bound: L = 1/13 (no improvement).** We have a rigorous *reduction*: an explicit
δ > 0 follows from a positive lower bound on a local problem attached to one isotropic line ℓ, stated in Lemma C.
Numerically that local problem has min ≈ 5.9·10⁻⁴, which would give P ≥ 1/13 + 1.19·10⁻⁴ ≈ 0.077042. This is
**not proven**: it is multistart evidence only, and the landscape is rugged.

Notation: t = 1/26, q(z) = |c(z)|² with c as in `engine/core.py`, S = Σ_{z≠0}|c|⁴, P = (1+S)/25, and
[z,w] = v·u' − u·v'.

## 1. Rigorous lemmas (proofs; numerical sanity check in `analysis/team_analytic_r6_identities.py/.out`)

**Lemma A (variance form).** S − 12/13 = Σ_{z≠0}(|c(z)|² − t)².
*Proof.* Parseval gives Σ_z|c|² = 25 and |c(0)|² = 1, so Σ_{z≠0}|c|² = 24. Expanding,
Σ(|c|²−t)² = S − 2t·24 + 624t² = S − 48/26 + 24/26 = S − 12/13. ∎

**Lemma B (covering by line-perps).** Every 1-dimensional subspace ℓ is isotropic. There are 624/4 = 156 of them,
and ℓ^⊥ is a 125-point subgroup containing ℓ. A nonzero w lies in ℓ^⊥ iff ℓ ⊂ w^⊥. The subgroup w^⊥ has 124
nonzero points, so it contains 31 lines. Hence Σ_ℓ V_ℓ(ψ) = 31·(S − 12/13), where
V_ℓ(ψ) := Σ_{z∈ℓ^⊥∖0}(|c(z)|²−t)². The count 31 is checked by enumeration in the `.out` file. ∎

**Lemma C (reduction).** S − 12/13 ≥ (156/31)·V*, where V* := min_ψ V_{ℓ0}(ψ), ℓ0 = ⟨(0,0,1,0)⟩, and
ℓ0^⊥ = {u1 = 0}.
*Proof.* Lemma B shows that the average of V_ℓ over ℓ is (31/156)(S−12/13), so some ℓ has V_ℓ ≤ that average.
Sp(4,5) is transitive on nonzero vectors, hence on lines. For odd d, every symplectic S has a Clifford unitary U
with U W_z U† ∝ W_{Sz}, so V_ℓ(ψ) = V_{ℓ0}(Uψ) ≥ V*. The minimum exists by compactness. ∎
Consequence: **P ≥ 1/13 + (156/775)·V*.** Any rigorous V* ≥ δ₀ > 0 gives an explicit improvement.

**Lemma D (cq structure of the local problem).** Write ψ(k,x2) = √r_k φ_k(x2), with r a probability vector and
φ_k unit vectors in C⁵ (this covers every state). For w̄ = (u2,v2), let e_k(w̄) = Σ_x φ̄_k(x+u2)ω^{v2x}φ_k(x).
Then c(0,u2,v1,v2) = Σ_k ω^{v1k} r_k e_k(w̄). This follows directly from the definition with u1 = 0.
Put a_k = r_k e_k(w̄) and A_m(w̄) = Σ_k a_{k+m} ā_k. Then |â(v1)|² = Σ_m ω^{v1m}A_m, and Parseval in v1 gives
Σ_{v1}(|â(v1)|²−t)² = 5(A_0−t)² + 5Σ_{m≠0}|A_m|². Since A_{−m} = conj(A_m), we get

  V_{ℓ0} = Σ_{j≠0}(|r̂(j)|²−t)² + Σ_{w̄≠0}[5(A_0(w̄)−t)² + 10(|A_1(w̄)|² + |A_2(w̄)|²)].  ∎

So V_{ℓ0} depends only on the classical–quantum state Σ_k r_k|k⟩⟨k|⊗φ_k, which is 44 real parameters. The
"diagonal" terms can vanish exactly: take all φ_k equal to a d=5 SIC fiducial, and take
r_k = 1/5 + (2/(5√26))(cos(2πk/5) + cos(4πk/5)) ≥ 0. So any obstruction must come from the coherence terms A_1, A_2
together with the requirement that each block r_kφ_k has rank one.

Equivalent exact-SIC conditions on ℓ0^⊥ (Fourier transform in w̄): |r̂(j)|² = t for j ≠ 0,
Σ_k r_k²|⟨φ_k|W_xφ_k⟩|² = t for x ≠ 0, and for m = 1, 2 the function
Σ_k r_k r_{k+m}|⟨φ_{k+m}|W_xφ_k⟩|² is constant in x ∈ F5². These conditions are consistent with every linear and
2-norm count I tried (Σ r² = 3/13, tr σ² = 5/13 for the reduced state σ, and so on). No contradiction was derived by
hand.

## 2. Numerical results (floating point, NOT rigorous)

| Label set Z (all through ℓ0) | min_ψ V_Z found | Script |
|---|---|---|
| 1, 2, 3, 4 Lagrangians through ℓ0 (24–84 labels) | ≤ 8·10⁻²¹, i.e. locally SIC-feasible | `team_analytic_r6_zfeas` |
| two transversal Lagrangians {u=0} ∪ {v=0} | 9·10⁻²², feasible | `team_analytic_r6_zfeas` |
| 5 Lagrangians through ℓ0 (104 labels) | 4.1·10⁻⁵ (best of about 900 starts) | `_zfeas`, `_lperp_more`, `_lperp_lm` |
| ℓ0^⊥ = all 6 (124 labels) | **5.91·10⁻⁴** (best of about 880 L-BFGS, LM and basin-hopping starts; most runs give ≥ 8·10⁻⁴) | `_localsic`, `_lperp_more`, `_lperp_lm` |

The local SIC system becomes infeasible exactly when 5 of the 6 Lagrangians through a line are imposed. A rough
equation count agrees: about 42 equations for 4 directions, 52 for 5 and 62 for 6, against 44 parameters. If
V* = 5.91·10⁻⁴ then S ≥ 12/13 + 2.97·10⁻³ and P ≥ 0.0770420. This captures about 8% of the gap to 49/625, but it
is **unproven**: the minimum could be lower, because several seeds disagree.

## 3. Negative results (add to dead ends)

1. Partial-sum bounds: min_ψ Σ_{ℓ^⊥∖0}|c|⁴ ≈ 0.134 < 124/676 ≈ 0.183 (`team_analytic_r6_perpline.out`), so lower
   bounds on partial 4th moments over ℓ^⊥ cannot beat 1/13. Only the *variance* form (Lemma A) localises usefully.
2. Wigner-moment route: with f(u) = ⟨ψ|A_u|ψ⟩, we have Σf = Σf² = 25 and Σf⁴ = 25P (checked numerically,
   `team_analytic_r6_invariants.out`). A Hankel bound with the third moment needs |Σf³ − 1| ≥ 4.71, but a 49/625
   minimiser has Σf³ = 1.0 (`team_analytic_r6_wigmoments.out`). Hölder via mana gives P ≥ 25²/(Σ|f|)² ≈ 0.06. Both
   are useless.
3. Single-Lagrangian, two-Lagrangian and up-to-4-Lagrangians-through-a-line local problems are SIC-feasible, so they
   give δ = 0.
4. Godsil–Roy and Galois quantification: not attempted beyond a literature search. No published nonexistence proof
   for WH(Z5²)-covariant SICs was located.

## 4. Most promising next step

Prove V* ≥ δ₀ > 0 for the 44-parameter cq problem of Lemma D. Even δ₀ = 10⁻⁵ gives an explicit L > 1/13.
Suggested routes:
- (a) Exploit the rank-one constraint of each block via the pure-qudit identity
  Σ_w e_k(w)ē_{k'}(w) = 5|⟨φ_k|φ_{k'}⟩|², together with the d=5 SIC/MUB 4th-moment inequality per φ_k, to lower-bound
  the coherence terms 10Σ(|A_1|²+|A_2|²) in terms of the diagonal deviations.
- (b) Branch-and-bound over r ∈ Δ₅ (4 parameters) with an SDP or Lasserre lower bound in the five qudit states for
  fixed r-boxes, using interval-verified dual certificates.
- (c) First check that the true local minimum is not 0 by a homotopy or Newton search in the exact equation system
  for 6 directions.
