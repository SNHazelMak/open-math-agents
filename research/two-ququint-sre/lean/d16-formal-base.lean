/-
Two-ququint stabilizer purity: faithful definitions and the global bound P ≥ 1/13.

Problem spec: content/physics/problems/two-ququint-maximal-stabilizer-entropy.json
  P(ψ) = (1/25) Σ_{u,v ∈ F₅²} |Σ_x conj(ψ(x+u)) ω^{v·x} ψ(x)|⁴,  ω = exp(2πi/5).
Conjecture (stated, not proved): P ψ ≥ 49/625 for every normalized ψ.
Proved here: P ψ ≥ 1/13 for every normalized ψ, and 1/13 < 49/625.
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

noncomputable section

open Complex Finset

namespace TwoQuquint

/-- Computational basis labels of two ququints (25 labels). Weyl labels `(u, v)`
range over `V × V` (625 labels). -/
abbrev V := ZMod 5 × ZMod 5

/-- ω = exp(2πi/5). -/
def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- Weyl overlap A_ψ(u,v) = Σ_x conj(ψ(x+u)) ω^{v·x} ψ(x). -/
def A (psi : V → ℂ) (u v : V) : ℂ :=
  ∑ x : V, (starRingEnd ℂ) (psi (x + u)) *
    omega ^ (v.1.val * x.1.val + v.2.val * x.2.val) * psi x

/-- Stabilizer purity P(ψ) = (1/25) Σ_{u,v} |A_ψ(u,v)|⁴, with |z|⁴ = normSq(z)². -/
def P (psi : V → ℂ) : ℝ :=
  (1 / 25) * ∑ u : V, ∑ v : V, Complex.normSq (A psi u v) ^ 2

/-- Normalization Σ_x |ψ(x)|² = 1. -/
def Normalized (psi : V → ℂ) : Prop := ∑ x : V, Complex.normSq (psi x) = 1

/-- The open conjecture (stated only; NOT proved here). -/
def ConjectureStatement : Prop :=
  ∀ psi : V → ℂ, ∑ x : V, Complex.normSq (psi x) = 1 → (49 : ℝ) / 625 ≤ P psi

/-! ### Roots of unity -/

lemma omega_prim : IsPrimitiveRoot omega 5 := by
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  simpa [omega] using h

lemma omega_pow_five : omega ^ 5 = 1 := omega_prim.pow_eq_one

lemma omega_pow_mod (n : ℕ) : omega ^ n = omega ^ (n % 5) := by
  conv_lhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, omega_pow_five, one_pow, mul_one]

lemma omega_pow_eq {m n : ℕ} (h : (m : ZMod 5) = (n : ZMod 5)) : omega ^ m = omega ^ n := by
  rw [omega_pow_mod m, omega_pow_mod n, (ZMod.natCast_eq_natCast_iff' m n 5).1 h]

lemma conj_omega : (starRingEnd ℂ) omega = omega ^ 4 := by
  have h1 : (starRingEnd ℂ) omega = omega⁻¹ := by
    rw [omega, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [map_div₀, Complex.conj_ofReal, map_ofNat]
    ring
  rw [h1]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', omega_pow_five]

lemma conj_omega_pow (n : ℕ) : (starRingEnd ℂ) (omega ^ n) = omega ^ (4 * n) := by
  rw [map_pow, conj_omega, ← pow_mul]

/-- Faithfulness check: the exponent encoding equals ω^{(v·x mod 5)}, the dot product in ZMod 5. -/
lemma weyl_phase_eq_dot (v x : V) :
    omega ^ (v.1.val * x.1.val + v.2.val * x.2.val) = omega ^ (v.1 * x.1 + v.2 * x.2).val := by
  apply omega_pow_eq
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]

/-! ### Character sums -/

/-- One-dimensional character sum: Σ_t ω^{t·c} = 5·[c = 0]. -/
lemma char_sum_1d (c : ZMod 5) :
    ∑ t : ZMod 5, omega ^ (t.val * c.val) = if c = 0 then 5 else 0 := by
  split_ifs with hc
  · subst hc
    simp
  · set S := ∑ t : ZMod 5, omega ^ (t.val * c.val) with hS
    have hshift : omega ^ c.val * S = S := by
      rw [hS, Finset.mul_sum]
      have : ∀ t : ZMod 5, omega ^ c.val * omega ^ (t.val * c.val)
          = omega ^ ((t + 1).val * c.val) := by
        intro t
        rw [← pow_add]
        apply omega_pow_eq
        push_cast
        simp only [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      simp_rw [this]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod 5)) (fun t => omega ^ (t.val * c.val))
    have hne : omega ^ c.val ≠ 1 :=
      omega_prim.pow_ne_one_of_pos_of_lt (by simpa [ZMod.val_eq_zero] using hc) (ZMod.val_lt c)
    have : (omega ^ c.val - 1) * S = 0 := by rw [sub_mul, hshift, one_mul, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h

/-- Weyl phase W v x = ω^{v·x}. -/
def W (v x : V) : ℂ := omega ^ (v.1.val * x.1.val + v.2.val * x.2.val)

/-- Orthogonality of characters on F₅²: Σ_v W v x · conj (W v y) = 25·[x = y]. -/
lemma orth (x y : V) :
    ∑ v : V, W v x * (starRingEnd ℂ) (W v y) = if x = y then 25 else 0 := by
  have hterm : ∀ v : V, W v x * (starRingEnd ℂ) (W v y)
      = omega ^ (v.1.val * (x.1 - y.1).val) * omega ^ (v.2.val * (x.2 - y.2).val) := by
    intro v
    rw [W, W, conj_omega_pow, ← pow_add, ← pow_add]
    apply omega_pow_eq
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination (v.1 * y.1 + v.2 * y.2) * h5
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [char_sum_1d, char_sum_1d]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have : x = y := Prod.ext h1 h2
    simp [this]
    norm_num
  · have : x ≠ y := fun h => h2 (by rw [h])
    simp [this, sub_eq_zero, h2]
  · have : x ≠ y := fun h => h1 (by rw [h])
    simp [this, sub_eq_zero, h1]
  · have : x ≠ y := fun h => h1 (by rw [h])
    simp [this, sub_eq_zero, h1]

/-- Parseval for the F₅² Fourier transform. -/
lemma parseval (f : V → ℂ) :
    ∑ v : V, Complex.normSq (∑ x : V, f x * W v x) = 25 * ∑ x : V, Complex.normSq (f x) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj]
  calc ∑ v : V, (∑ x : V, f x * W v x) * (starRingEnd ℂ) (∑ x : V, f x * W v x)
      = ∑ v : V, ∑ x : V, ∑ y : V,
          f x * (starRingEnd ℂ) (f y) * (W v x * (starRingEnd ℂ) (W v y)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul]
        ring
    _ = ∑ x : V, ∑ y : V,
          f x * (starRingEnd ℂ) (f y) * ∑ v : V, (W v x * (starRingEnd ℂ) (W v y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : V, f x * (starRingEnd ℂ) (f x) * 25 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [orth, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
    _ = 25 * ∑ x : V, f x * (starRingEnd ℂ) (f x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

/-! ### Identities for A -/

lemma A_eq (psi : V → ℂ) (u v : V) :
    A psi u v = ∑ x : V, ((starRingEnd ℂ) (psi (x + u)) * psi x) * W v x := by
  unfold A W
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Σ_{u,v} |A(u,v)|² = 25 (Σ_x |ψ(x)|²)². -/
lemma sum_normSq_A (psi : V → ℂ) :
    ∑ u : V, ∑ v : V, Complex.normSq (A psi u v)
      = 25 * (∑ x : V, Complex.normSq (psi x)) ^ 2 := by
  simp_rw [A_eq, parseval, map_mul, Complex.normSq_conj]
  rw [← Finset.mul_sum, Finset.sum_comm, sq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, ← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) (fun u => Complex.normSq (psi u))

lemma A_zero_zero (psi : V → ℂ) (h : Normalized psi) : A psi 0 0 = 1 := by
  unfold A
  have : ∀ x : V, (starRingEnd ℂ) (psi (x + 0)) *
      omega ^ ((0 : V).1.val * x.1.val + (0 : V).2.val * x.2.val) * psi x
        = ((Complex.normSq (psi x) : ℝ) : ℂ) := by
    intro x
    rw [← Complex.mul_conj]
    simp [mul_comm]
  simp_rw [this]
  rw [← Complex.ofReal_sum, h, Complex.ofReal_one]

/-! ### Main theorems -/

theorem P_ge_one_thirteenth :
    ∀ psi : V → ℂ, ∑ x, Complex.normSq (psi x) = 1 → (1 : ℝ) / 13 ≤ P psi := by
  intro psi hpsi
  set a : V → V → ℝ := fun u v => Complex.normSq (A psi u v) with ha
  have hsum : ∑ u : V, ∑ v : V, a u v = 25 := by
    simp only [ha]
    rw [sum_normSq_A, hpsi]
    norm_num
  have h00 : a 0 0 = 1 := by
    simp only [ha]
    rw [A_zero_zero psi hpsi, Complex.normSq_one]
  set c : ℝ := 1 / 26 with hc
  have hlow : (a 0 0 - c) ^ 2 ≤ ∑ u : V, ∑ v : V, (a u v - c) ^ 2 := by
    calc (a 0 0 - c) ^ 2 ≤ ∑ v : V, (a 0 v - c) ^ 2 :=
          Finset.single_le_sum (f := fun v => (a 0 v - c) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      _ ≤ ∑ u : V, ∑ v : V, (a u v - c) ^ 2 :=
          Finset.single_le_sum (f := fun u => ∑ v : V, (a u v - c) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hexp : ∑ u : V, ∑ v : V, (a u v - c) ^ 2
      = ∑ u : V, ∑ v : V, a u v ^ 2 - 2 * c * ∑ u : V, ∑ v : V, a u v + 625 * c ^ 2 := by
    have h : ∀ u v, (a u v - c) ^ 2 = a u v ^ 2 - 2 * c * a u v + c ^ 2 := by
      intros; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card]
    ring
  have hP : P psi = (1 / 25) * ∑ u : V, ∑ v : V, a u v ^ 2 := rfl
  rw [hexp, hsum, h00] at hlow
  rw [hP]
  rw [hc] at hlow
  nlinarith [hlow]

theorem one_thirteenth_lt : (1 : ℝ) / 13 < 49 / 625 := by norm_num

end TwoQuquint

#print axioms TwoQuquint.P_ge_one_thirteenth
#print axioms TwoQuquint.one_thirteenth_lt
#print axioms TwoQuquint.sum_normSq_A
#print axioms TwoQuquint.orth
#print axioms TwoQuquint.weyl_phase_eq_dot
