# Team analytic, round 7

**Best rigorously claimed lower bound: L = 1/13 (unchanged).** I did not obtain a certificate for V* > 0. This
round produced the following:
1. A rigorous **Haar obstruction**. Every relaxation of the ℓ0^⊥ local problem that is convex in the
   second-order block moments ρ_a⊗ρ_b has value exactly 0. This holds with r fixed anywhere on the two-circle
   torus, so the "interval B&B over the weight simplex + inner relaxation" plan cannot work unless the inner
   bound reaches degree 8 in ψ.
2. Two numerical negative results. The symmetric 4-copy (DPS level 1) relaxation has λ_min = −27.66 ≈ −4675/169.
   The classical six-MUB relaxation with the per-row purity identity reaches 0 to machine precision.
3. A **corrected numerical estimate** V* ≈ 2.4636·10⁻⁴, not the 5.91·10⁻⁴ reported in round 6. The minimiser is
   strict modulo symmetry and has visible extra symmetry. If V* were certified, the bound would be
   P ≥ 1/13 + 4.96·10⁻⁵ ≈ 0.0769726. This is **not proven**.

Notation as in round 6 and the notebook: t = 1/26, ℓ0^⊥ = {u1 = 0}, V = V_{ℓ0} = Σ_{z∈ℓ0^⊥∖0}(|c(z)|²−t)², and
P ≥ 1/13 + (156/775)V* (accepted Lemma C).

## 1. Rigorous statements

**Lemma E (five flat matrices).** Write the rows as ρ_k = r_k|φ_k⟩⟨φ_k| and set X_j = Σ_k ω^{jk}ρ_k for j ∈ F5. With
the qudit-2 operators O_w|x⟩ = ω^{v x}|x+u⟩ (w = (u,v)), Lemma D gives c(0,u2,v1,v2) = tr(X_{v1}O_{(u2,v2)}) up to the
fixed conjugation convention of `engine/core.py`. Hence V = 0 holds iff:
- X_0 = σ (the qudit-2 reduced state) satisfies |tr σO_w|² = t for w ≠ 0;
- each X_j (j ≠ 0) satisfies |tr X_jO_w|² = t for all 25 w, including w = 0, where tr X_j = r̂(j);
- every ρ_k = (1/5)Σ_j ω^{−jk}X_j is PSD and rank one.

*Proof.* This is Lemma D read through the Fourier transform in k: Σ_k ω^{v1 k} r_k e_k(w) = tr(X_{v1}O_w). ∎

Consequences (all exact): ‖X_j‖_F² = (1/5)Σ_w|tr X_jO_w|² = 5t for j ≠ 0, and ‖σ‖_F² = 5/13. The Fourier image of
the rank-one identity ρ_k² = r_kρ_k is Σ_{j1+j2=j}X_{j1}X_{j2} = Σ_{j1+j2=j}tr(X_{j1})X_{j2} for each j. Taking traces
reproduces only the known consistent counts (Σr_k² = 3/13), so no contradiction follows from traces.

**Lemma H (Haar obstruction; rigorous).**
(a) Let ν be the unitarily invariant probability measure on unit ψ ∈ C²⁵. Then Y_ν := E_ν[(ψψ*)^{⊗2}] = (I+F)/650,
where F is the swap. For z ≠ 0, tr O_z = 0 and tr(O_zO_z†) = 25, so
E_ν|c(z)|² = tr(Y_ν(O_z⊗O_z†)) = (|tr O_z|² + tr O_zO_z†)/650 = 1/26 = t.
(b) Fix any weight vector r with |r̂(j)|² = t for j ≠ 0; the two-circle torus is exactly this set. Take
φ_1,…,φ_5 independent and Haar-distributed in C⁵. Then E[ρ̃_a⊗ρ̃_b] = I/25 for a ≠ b and (I+F)/30 for a = b. So
E e_k(w) = 0 and E|e_k(w)|² = 5/30 = 1/6 for w ≠ 0. Hence the averaged block moments give A_m(w) = 0 for m ≠ 0, and
A_0(w) = (Σr_k²)/6 = ((1+4t)/5)/6 = t for w ≠ 0.

*Consequence.* Let R be any relaxation whose variables are the 4th-order moments Y = ψψ*⊗ψψ*, or their blocks
ρ_a⊗ρ_b. Suppose R has a convex feasible set containing all pure-state points, and evaluates V by substituting Y
into the quantities |c(z)|² = tr(Y(O_z⊗O_z†)), which are linear in Y (the r-term depends on r alone). Then R has
optimum 0, attained at Y_ν in case (a) and at the product-Haar average in case (b). By (b) this holds on **every** r
in the two-circle torus. So interval B&B over the 4-dimensional weight simplex, using an inner bound of degree 4
in the row states, returns 0 on every box that meets the torus. Any certificate must linearise V at degree 8 in ψ
(4th order in the ρ_k) and must use constraints that the 4-copy Haar moment violates. Exact checks:
`analysis/team_analytic_r7_haar.py/.out` (all nonzero two-qudit and one-qudit labels are traceless; A_0 = t exactly).
The proof of (a) and (b) is the standard 2-design formula E[(ψψ*)^{⊗2}] = (I+F)/(d(d+1)), with d = 25 and d = 5. ∎

This is also why the SDP team's degree-four characteristic SDP is flat on ℓ0^⊥: its degree-2 marginal is exactly
Y_ν.

## 2. Numerical results (floating point, NOT rigorous)

| Experiment | Result | Files |
|---|---|---|
| Symmetric 4-copy relaxation: λ_min of Π_sym H Π_sym on Sym⁴(C²⁵) (dim 20475), H the homogenised V | **−27.66272189 ≈ −4675/169** (the first two eigenvalues agree), against V ≥ 0. Useless without PPT/product constraints. Sanity check ⟨ψ^{⊗4}|H|ψ^{⊗4}⟩ = direct V to 1e-15. | `analysis/team_analytic_r7_dps1.py/.out` |
| Classical six-MUB relaxation (the joint distributions r_kP_k^ℓ̄(s) on the 6 Lagrangians through ℓ0, flat Fourier, common marginal, per-row identity Σ_ℓ̄‖P_k^ℓ̄‖² = 2; PSD dropped) | residual ≤ 1e-30 in all 10 starts, so it is zero-feasible. The obstruction needs the single-ququint PSD structure (phases), not only MUB statistics. | `analysis/team_analytic_r7_mubrelax.py/.out` |
| Multistart LM with analytic Jacobian on V (4 × 8 min, about 8300 runs) | best **V = 2.463622957703·10⁻⁴**, reached independently by 3 of 4 workers. The fourth worker stopped at 5.9087·10⁻⁴, the round-6 value, which is therefore a non-global local minimum. | `analysis/team_analytic_r7_lm.py/.out`, `_lmbest.npy` |
| Hessian at the best point (tangent to the sphere) | gradient 4.5e-11. There are exactly 6 near-zero eigenvalues: 5 block phases plus the radial direction, which is already projected out. All other eigenvalues are ≥ 0.061, so this is a strict nondegenerate local minimum modulo the U(1)⁵ symmetry. | `analysis/team_analytic_r7_hess.py/.out` |

Structure of the best point (from `team_analytic_r7_lmbest.npy`):
- r = (a,a,a,b,a) with a = 0.159734 and b = 0.361063. So |r̂(j)|² = (b−a)² = 1.0539t for every j ≠ 0, which is
  **off** the two-circle torus.
- The four light rows have identical characteristic profiles |e_k|². This suggests an order-4 symmetry: the affine
  map k ↦ 3+2(k−3) on rows combined with an order-4 qudit-2 Clifford.
- The heavy row has a 4-fold-degenerate profile with a zero pair.
- The full P of this ψ is 0.0963, so the point is irrelevant to the global problem except through V*.

If V* = 2.4636·10⁻⁴ were certified, Lemma C would give P ≥ 1/13 + 4.959·10⁻⁵ ≈ 0.0769726, about 3.4% of the gap.
**Unproven.**

## 3. What failed and why (proposed dead ends)
- **B&B over r with degree-4 inner bounds (conference direction 2, as literally posed):** Lemma H(b) makes every
  inner relaxation that is convex in ρ_a⊗ρ_b vanish on the whole two-circle torus. This is rigorous.
- **Symmetric-extension (DPS-1) relaxation at degree 8:** λ_min ≈ −27.7 (numerical, with a huge margin).
- **Classical MUB-statistics relaxations with purity:** zero-feasible (numerical). Quantum PSD consistency of each
  row is essential.
- **Hand derivation of a contradiction at exact zero from trace/Parseval identities of Lemma E:** every trace
  identity is consistent (Σr² = 3/13, ‖X_j‖² = 5t, ‖σ‖² = 5/13).
- Round 6's numerical V* ≈ 5.91·10⁻⁴ was a local minimum. Use 2.46·10⁻⁴.

## 4. Most promising next step
A certificate needs degree-8 moments in ψ **plus** product/PPT-type constraints that the 4-design moment violates.
Concretely:
- Build a **symmetry-reduced DPS(4)+PPT relaxation** of the local problem.
- Twirling by the U(1)⁵ row phases splits Sym⁴(C²⁵) into 70 charge sectors of sizes 70–625. The qudit-2 Weyl
  group splits each sector further, by about 25.
- Add partial-transpose PSD constraints across 2|2 copies.
- If the value is positive, rationalise the dual and verify the PSD margin exactly.

Alternatively, exploit the apparent symmetry of the minimiser for a reduced-parameter exact analysis. This gives
evidence only and does not cover all ψ. B&B over r alone is not viable.

**Claimed L = 1/13 (rigorous; no improvement).**
