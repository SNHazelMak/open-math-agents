# d16-formal-base — attempt 1 (PROVER)

File: `lean/d16-formal-base.lean` (imports only `Mathlib.RingTheory.RootsOfUnity.Complex`,
`Mathlib.Tactic.LinearCombination`). Compiles with **no errors and no warnings**.
Compile time: ~3 min cold (first run, import loading), ~25 s warm.

## Definitions (faithful to the spec)
- `V := ZMod 5 × ZMod 5`; `omega := Complex.exp (2 * Real.pi * Complex.I / 5)`.
- `A psi u v := ∑ x, conj (psi (x + u)) * omega ^ (v.1.val * x.1.val + v.2.val * x.2.val) * psi x`.
- `P psi := (1/25) * ∑ u, ∑ v, Complex.normSq (A psi u v) ^ 2`  (|z|⁴ = normSq z ²).
- `ConjectureStatement : Prop := ∀ psi, ∑ x, normSq (psi x) = 1 → (49:ℝ)/625 ≤ P psi` (stated, NOT proved).
- Faithfulness lemma `weyl_phase_eq_dot`: the ℕ-exponent encoding equals `omega ^ (v.1*x.1 + v.2*x.2 : ZMod 5).val`,
  i.e. ω^{v·x} with the dot product mod 5.

## Proved (sorry-free)
- `omega_prim` (primitive 5th root), `conj_omega` (conj ω = ω⁴), `char_sum_1d` (Σ_t ω^{t·c} = 5·[c=0], shift trick).
- `orth`: Σ_v W v x · conj(W v y) = 25·[x=y];  `parseval`: Σ_v |Σ_x f x W v x|² = 25 Σ_x |f x|².
- `sum_normSq_A`: Σ_{u,v} |A(u,v)|² = 25 (Σ|ψ|²)²;  `A_zero_zero`: A ψ 0 0 = 1 for normalized ψ.
- **`P_ge_one_thirteenth : ∀ psi, ∑ x, normSq (psi x) = 1 → (1:ℝ)/13 ≤ P psi`**
  (via Σ_z (a_z − 1/26)² ≥ (a_0 − 1/26)² = (25/26)², equivalent to the Cauchy–Schwarz step).
- `one_thirteenth_lt : (1:ℝ)/13 < 49/625`.

## Not proved
- `ConjectureStatement` (P ≥ 49/625) — open; nothing here claims it.

## #print axioms
```
'TwoQuquint.P_ge_one_thirteenth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.one_thirteenth_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.sum_normSq_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.weyl_phase_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, no `axiom`, no `native_decide`. **lean_L = 1/13.**
