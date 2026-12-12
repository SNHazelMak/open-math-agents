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

/-! ## d17: Lagrangian subclass (appended; the d16 base above is unchanged) -/

namespace TwoQuquint

/-- Collision probability of the computational-basis distribution, s(ψ) = Σ_x |ψ(x)|⁴. -/
def s (psi : V → ℂ) : ℝ := ∑ x : V, Complex.normSq (psi x) ^ 2

lemma card_V : Fintype.card V = 25 := by
  simp [Fintype.card_prod, ZMod.card]

/-- Parseval along the computational-basis Lagrangian u = 0. -/
theorem sum_A_zero_line (psi : V → ℂ) :
    ∑ v : V, Complex.normSq (A psi 0 v) = 25 * s psi := by
  simp_rw [A_eq, parseval, map_mul, Complex.normSq_conj, add_zero]
  unfold s
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Elementary Cauchy–Schwarz / power-mean form: Σ f² ≥ 2cΣf − |S|c². -/
lemma sum_sq_ge {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ) :
    2 * c * ∑ i ∈ S, f i - (S.card : ℝ) * c ^ 2 ≤ ∑ i ∈ S, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ S, (f i - c) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∑ i ∈ S, (f i - c) ^ 2
      = ∑ i ∈ S, f i ^ 2 - 2 * c * ∑ i ∈ S, f i + (S.card : ℝ) * c ^ 2 := by
    have : ∀ i, (f i - c) ^ 2 = f i ^ 2 - 2 * c * f i + c ^ 2 := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  linarith

/-- For normalized ψ, s(ψ) ≥ 1/25 (Cauchy–Schwarz over the 25 outcomes). -/
theorem s_ge (psi : V → ℂ) (h : Normalized psi) : (1 : ℝ) / 25 ≤ s psi := by
  have key := sum_sq_ge (Finset.univ : Finset V) (fun x => Complex.normSq (psi x)) (1 / 25)
  rw [Finset.card_univ, card_V] at key
  unfold Normalized at h
  unfold s
  rw [h] at key
  norm_num at key ⊢
  linarith

/-- Block split of the 625 labels: (0,0), the 24 with u = 0, v ≠ 0, and the 600 with u ≠ 0. -/
lemma block_bound (a : V → V → ℝ) (t : ℝ) (h00 : a 0 0 = 1)
    (hline : ∑ v : V, a 0 v = 25 * t) (htot : ∑ u : V, ∑ v : V, a u v = 25) :
    1 + (25 * t - 1) ^ 2 / 24 + (25 - 25 * t) ^ 2 / 600 ≤ ∑ u : V, ∑ v : V, a u v ^ 2 := by
  have hcard1 : ((Finset.univ.erase (0 : V)).card : ℝ) = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V]
    norm_num
  have hcard2 :
      (((Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset V)).card : ℝ) = 600 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_V]
    norm_num
  have hs1 : ∑ v : V, a 0 v = a 0 0 + ∑ v ∈ Finset.univ.erase 0, a 0 v :=
    (Finset.add_sum_erase _ (fun v => a 0 v) (Finset.mem_univ _)).symm
  have hs2 : ∑ v : V, a 0 v ^ 2 = a 0 0 ^ 2 + ∑ v ∈ Finset.univ.erase 0, a 0 v ^ 2 :=
    (Finset.add_sum_erase _ (fun v => a 0 v ^ 2) (Finset.mem_univ _)).symm
  have hs3 : ∑ u : V, ∑ v : V, a u v
      = ∑ v : V, a 0 v + ∑ p ∈ (Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset V),
          a p.1 p.2 := by
    rw [Finset.sum_product, Finset.add_sum_erase _ (fun u => ∑ v : V, a u v) (Finset.mem_univ _)]
  have hs4 : ∑ u : V, ∑ v : V, a u v ^ 2
      = ∑ v : V, a 0 v ^ 2 + ∑ p ∈ (Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset V),
          a p.1 p.2 ^ 2 := by
    rw [Finset.sum_product,
      Finset.add_sum_erase _ (fun u => ∑ v : V, a u v ^ 2) (Finset.mem_univ _)]
  have b1 := sum_sq_ge (Finset.univ.erase (0 : V)) (fun v => a 0 v) ((25 * t - 1) / 24)
  have b2 := sum_sq_ge ((Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset V))
    (fun p => a p.1 p.2) ((25 - 25 * t) / 600)
  rw [hcard1] at b1
  rw [hcard2] at b2
  have hT1 : ∑ v ∈ Finset.univ.erase 0, a 0 v = 25 * t - 1 := by linarith
  have hT2 : ∑ p ∈ (Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset V), a p.1 p.2
      = 25 - 25 * t := by linarith
  rw [hT1] at b1
  rw [hT2] at b2
  rw [hs4, hs2, h00]
  nlinarith [b1, b2]

/-- P(ψ) ≥ g(s(ψ)), g(s) = (1/25)(1 + (25s−1)²/24 + (25−25s)²/600). -/
theorem P_ge_g (psi : V → ℂ) (h : Normalized psi) :
    (1 / 25) * (1 + (25 * s psi - 1) ^ 2 / 24 + (25 - 25 * s psi) ^ 2 / 600) ≤ P psi := by
  have h00 : (fun u v => Complex.normSq (A psi u v)) 0 0 = 1 := by
    simp [A_zero_zero psi h]
  have htot : ∑ u : V, ∑ v : V, (fun u v => Complex.normSq (A psi u v)) u v = 25 := by
    simp only []
    rw [sum_normSq_A]
    unfold Normalized at h
    rw [h]
    norm_num
  have hb := block_bound (fun u v => Complex.normSq (A psi u v)) (s psi) h00
    (sum_A_zero_line psi) htot
  unfold P
  linarith

/-- Lean-certified subclass: the conjecture holds whenever the computational-basis
collision probability is extreme (s = 1/25 or s ≥ 37/325). -/
theorem conj_of_extreme_collision (psi : V → ℂ) (h : Normalized psi)
    (hs : s psi = 1 / 25 ∨ 37 / 325 ≤ s psi) : (49 : ℝ) / 625 ≤ P psi := by
  have hg := P_ge_g psi h
  have hprod : 0 ≤ (s psi - 1 / 25) * (s psi - 37 / 325) := by
    rcases hs with hs | hs
    · rw [hs]; norm_num
    · apply mul_nonneg <;> linarith
  nlinarith [hg, hprod]

/-! ### Fourier-dual Lagrangian v = 0 -/

/-- Unitary Fourier transform ψ̂(k) = (1/5) Σ_x conj(ω^{k·x}) ψ(x). -/
def psiHat (psi : V → ℂ) (k : V) : ℂ := (1 / 5) * ∑ x : V, (starRingEnd ℂ) (W k x) * psi x

/-- Collision probability of the Fourier-basis distribution, Σ_k |ψ̂(k)|⁴. -/
def sHat (psi : V → ℂ) : ℝ := ∑ k : V, Complex.normSq (psiHat psi k) ^ 2

lemma W_add (k z u : V) : W k (z + u) = W k z * W k u := by
  unfold W
  rw [← pow_add]
  apply omega_pow_eq
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, Prod.fst_add, Prod.snd_add]
  ring

lemma W_comm (k u : V) : W k u = W u k := by
  unfold W
  congr 1
  ring

lemma W_zero_left (x : V) : W 0 x = 1 := by
  simp [W]

/-- Σ_k |ψ̂(k)|² ω^{k·u} = conj(A_ψ(u,0)). -/
lemma dual_key (psi : V → ℂ) (u : V) :
    ∑ k : V, ((Complex.normSq (psiHat psi k) : ℝ) : ℂ) * W k u
      = (starRingEnd ℂ) (A psi u 0) := by
  have hc : (starRingEnd ℂ) (1 / 5 : ℂ) = 1 / 5 := by
    rw [map_div₀, map_one, map_ofNat]
  have hk : ∀ k : V, ((Complex.normSq (psiHat psi k) : ℝ) : ℂ) * W k u
      = ∑ y : V, ∑ z : V, (1 / 25) * (psi y * (starRingEnd ℂ) (psi z)) *
          (W k (z + u) * (starRingEnd ℂ) (W k y)) := by
    intro k
    rw [← Complex.mul_conj, psiHat, map_mul, hc, map_sum]
    have hr : ∀ X Y : ℂ, 1 / 5 * X * (1 / 5 * Y) * W k u = (X * Y) * (W k u / 25) :=
      fun X Y => by ring
    rw [hr, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.conj_conj, W_add]
    ring
  simp_rw [hk]
  rw [Finset.sum_comm]
  have hstep : ∀ y : V, ∑ k : V, ∑ z : V, (1 / 25) * (psi y * (starRingEnd ℂ) (psi z)) *
        (W k (z + u) * (starRingEnd ℂ) (W k y))
      = ∑ z : V, (1 / 25) * (psi y * (starRingEnd ℂ) (psi z)) *
        ∑ k : V, (W k (z + u) * (starRingEnd ℂ) (W k y)) := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hstep, orth, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [A_eq, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [W_zero_left, mul_one, map_mul, Complex.conj_conj]
  ring

/-- Parseval along the Fourier-dual Lagrangian v = 0. -/
theorem sum_A_dual_line (psi : V → ℂ) :
    ∑ u : V, Complex.normSq (A psi u 0) = 25 * sHat psi := by
  have h : ∀ u : V, Complex.normSq (A psi u 0)
      = Complex.normSq (∑ k : V, ((Complex.normSq (psiHat psi k) : ℝ) : ℂ) * W u k) := by
    intro u
    rw [← Complex.normSq_conj (A psi u 0), ← dual_key]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [W_comm]
  simp_rw [h, parseval, Complex.normSq_ofReal]
  unfold sHat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sHat_ge (psi : V → ℂ) (h : Normalized psi) : (1 : ℝ) / 25 ≤ sHat psi := by
  have h1 : Complex.normSq (A psi 0 0) ≤ ∑ u : V, Complex.normSq (A psi u 0) :=
    Finset.single_le_sum (f := fun u => Complex.normSq (A psi u 0))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
  rw [sum_A_dual_line, A_zero_zero psi h, Complex.normSq_one] at h1
  linarith

/-- P(ψ) ≥ g(ŝ(ψ)) for the Fourier-dual Lagrangian. -/
theorem P_ge_g_dual (psi : V → ℂ) (h : Normalized psi) :
    (1 / 25) * (1 + (25 * sHat psi - 1) ^ 2 / 24 + (25 - 25 * sHat psi) ^ 2 / 600)
      ≤ P psi := by
  have h00 : (fun u v => Complex.normSq (A psi v u)) 0 0 = 1 := by
    simp [A_zero_zero psi h]
  have htot : ∑ u : V, ∑ v : V, (fun u v => Complex.normSq (A psi v u)) u v = 25 := by
    simp only []
    rw [Finset.sum_comm, sum_normSq_A]
    unfold Normalized at h
    rw [h]
    norm_num
  have hb := block_bound (fun u v => Complex.normSq (A psi v u)) (sHat psi) h00
    (sum_A_dual_line psi) htot
  have hswap : ∑ u : V, ∑ v : V, Complex.normSq (A psi v u) ^ 2
      = ∑ u : V, ∑ v : V, Complex.normSq (A psi u v) ^ 2 := Finset.sum_comm
  rw [hswap] at hb
  unfold P
  linarith

/-- Lean-certified subclass (Fourier-dual Lagrangian). -/
theorem conj_of_extreme_dual_collision (psi : V → ℂ) (h : Normalized psi)
    (hs : sHat psi = 1 / 25 ∨ 37 / 325 ≤ sHat psi) : (49 : ℝ) / 625 ≤ P psi := by
  have hg := P_ge_g_dual psi h
  have hprod : 0 ≤ (sHat psi - 1 / 25) * (sHat psi - 37 / 325) := by
    rcases hs with hs | hs
    · rw [hs]; norm_num
    · apply mul_nonneg <;> linarith
  nlinarith [hg, hprod]

end TwoQuquint

#print axioms TwoQuquint.sum_A_zero_line
#print axioms TwoQuquint.s_ge
#print axioms TwoQuquint.P_ge_g
#print axioms TwoQuquint.conj_of_extreme_collision
#print axioms TwoQuquint.sum_A_dual_line
#print axioms TwoQuquint.sHat_ge
#print axioms TwoQuquint.P_ge_g_dual
#print axioms TwoQuquint.conj_of_extreme_dual_collision
