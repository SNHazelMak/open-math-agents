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

/-! ## d18: product states and general 25-label subsets (appended; d16/d17 above unchanged) -/

namespace TwoQuquint

/-! ### (A) Product states -/

/-- Product state (φ ⊗ χ)(x) = φ(x₁) χ(x₂). -/
def prod (phi chi : ZMod 5 → ℂ) : V → ℂ := fun x => phi x.1 * chi x.2

/-- Single-qudit Weyl overlap A₁_f(a,b) = Σ_y conj(f(y+a)) ω^{b·y} f(y). -/
def A1 (f : ZMod 5 → ℂ) (a b : ZMod 5) : ℂ :=
  ∑ y : ZMod 5, (starRingEnd ℂ) (f (y + a)) * omega ^ (b.val * y.val) * f y

/-- Single-qudit stabilizer purity P₁(f) = (1/5) Σ_{a,b} |A₁_f(a,b)|⁴. -/
def P1 (f : ZMod 5 → ℂ) : ℝ :=
  (1 / 5) * ∑ a : ZMod 5, ∑ b : ZMod 5, Complex.normSq (A1 f a b) ^ 2

/-- The Weyl overlap factorizes on product states. -/
theorem A_prod (phi chi : ZMod 5 → ℂ) (u v : V) :
    A (prod phi chi) u v = A1 phi u.1 v.1 * A1 chi u.2 v.2 := by
  unfold A A1 prod
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, map_mul, pow_add]
  ring

/-- Purity is multiplicative on product states. -/
theorem P_prod (phi chi : ZMod 5 → ℂ) : P (prod phi chi) = P1 phi * P1 chi := by
  unfold P P1
  have h1 : ∀ u : V, ∑ v : V, Complex.normSq (A (prod phi chi) u v) ^ 2
      = (∑ b : ZMod 5, Complex.normSq (A1 phi u.1 b) ^ 2) *
          (∑ d : ZMod 5, Complex.normSq (A1 chi u.2 d) ^ 2) := by
    intro u
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [A_prod, Complex.normSq_mul, mul_pow]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ X Y : ℝ, 1 / 5 * X * (1 / 5 * Y) = 1 / 25 * (X * Y) := fun X Y => by ring
  rw [h2, Finset.sum_mul_sum]

/-- The product state has norm² equal to the product of the norms². -/
theorem sum_normSq_prod (phi chi : ZMod 5 → ℂ) :
    ∑ x : V, Complex.normSq (prod phi chi x)
      = (∑ y : ZMod 5, Complex.normSq (phi y)) * (∑ y : ZMod 5, Complex.normSq (chi y)) := by
  unfold prod
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.normSq_mul]

/-- A product of normalized single-qudit states is a normalized two-ququint state. -/
theorem prod_normalized (phi chi : ZMod 5 → ℂ)
    (hphi : ∑ y : ZMod 5, Complex.normSq (phi y) = 1)
    (hchi : ∑ y : ZMod 5, Complex.normSq (chi y) = 1) : Normalized (prod phi chi) := by
  unfold Normalized
  rw [sum_normSq_prod, hphi, hchi, one_mul]

/-! ### Single-qudit Parseval -/

/-- Single-qudit phase W₁ b y = ω^{b·y}. -/
def W1 (b y : ZMod 5) : ℂ := omega ^ (b.val * y.val)

lemma orth1 (x y : ZMod 5) :
    ∑ b : ZMod 5, W1 b x * (starRingEnd ℂ) (W1 b y) = if x = y then 5 else 0 := by
  have hterm : ∀ b : ZMod 5, W1 b x * (starRingEnd ℂ) (W1 b y)
      = omega ^ (b.val * (x - y).val) := by
    intro b
    rw [W1, W1, conj_omega_pow, ← pow_add]
    apply omega_pow_eq
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination (b * y) * h5
  simp_rw [hterm]
  rw [char_sum_1d]
  simp only [sub_eq_zero]

lemma parseval1 (g : ZMod 5 → ℂ) :
    ∑ b : ZMod 5, Complex.normSq (∑ y : ZMod 5, g y * W1 b y)
      = 5 * ∑ y : ZMod 5, Complex.normSq (g y) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj]
  calc ∑ b : ZMod 5, (∑ y : ZMod 5, g y * W1 b y) * (starRingEnd ℂ) (∑ y : ZMod 5, g y * W1 b y)
      = ∑ b : ZMod 5, ∑ x : ZMod 5, ∑ y : ZMod 5,
          g x * (starRingEnd ℂ) (g y) * (W1 b x * (starRingEnd ℂ) (W1 b y)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul]
        ring
    _ = ∑ x : ZMod 5, ∑ y : ZMod 5,
          g x * (starRingEnd ℂ) (g y) * ∑ b : ZMod 5, (W1 b x * (starRingEnd ℂ) (W1 b y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : ZMod 5, g x * (starRingEnd ℂ) (g x) * 5 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [orth1, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
    _ = 5 * ∑ x : ZMod 5, g x * (starRingEnd ℂ) (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

lemma A1_eq (f : ZMod 5 → ℂ) (a b : ZMod 5) :
    A1 f a b = ∑ y : ZMod 5, ((starRingEnd ℂ) (f (y + a)) * f y) * W1 b y := by
  unfold A1 W1
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Σ_{a,b} |A₁(a,b)|² = 5 (Σ_y |f(y)|²)². -/
theorem sum_normSq_A1 (f : ZMod 5 → ℂ) :
    ∑ a : ZMod 5, ∑ b : ZMod 5, Complex.normSq (A1 f a b)
      = 5 * (∑ y : ZMod 5, Complex.normSq (f y)) ^ 2 := by
  simp_rw [A1_eq, parseval1, map_mul, Complex.normSq_conj]
  rw [← Finset.mul_sum, Finset.sum_comm, sq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, ← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) (fun u => Complex.normSq (f u))

lemma A1_zero_zero (f : ZMod 5 → ℂ) (h : ∑ y : ZMod 5, Complex.normSq (f y) = 1) :
    A1 f 0 0 = 1 := by
  unfold A1
  have : ∀ y : ZMod 5, (starRingEnd ℂ) (f (y + 0)) * omega ^ ((0 : ZMod 5).val * y.val) * f y
      = ((Complex.normSq (f y) : ℝ) : ℂ) := by
    intro y
    rw [← Complex.mul_conj]
    simp [mul_comm]
  simp_rw [this]
  rw [← Complex.ofReal_sum, h, Complex.ofReal_one]

/-- Single-qudit bound: P₁(f) ≥ 1/3 for normalized f
(Parseval + Cauchy–Schwarz over the 24 nonzero labels). -/
theorem P1_ge_one_third (f : ZMod 5 → ℂ) (h : ∑ y : ZMod 5, Complex.normSq (f y) = 1) :
    (1 : ℝ) / 3 ≤ P1 f := by
  have htot : ∑ p : ZMod 5 × ZMod 5, Complex.normSq (A1 f p.1 p.2) = 5 := by
    rw [Fintype.sum_prod_type, sum_normSq_A1, h]
    norm_num
  have h0 : Complex.normSq (A1 f (0 : ZMod 5 × ZMod 5).1 (0 : ZMod 5 × ZMod 5).2) = 1 := by
    rw [Prod.fst_zero, Prod.snd_zero, A1_zero_zero f h, Complex.normSq_one]
  have hsq : ∑ p : ZMod 5 × ZMod 5, Complex.normSq (A1 f p.1 p.2) ^ 2
      = ∑ a : ZMod 5, ∑ b : ZMod 5, Complex.normSq (A1 f a b) ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hs1 := (Finset.add_sum_erase Finset.univ
    (fun p : ZMod 5 × ZMod 5 => Complex.normSq (A1 f p.1 p.2)) (Finset.mem_univ 0)).symm
  have hs2 := (Finset.add_sum_erase Finset.univ
    (fun p : ZMod 5 × ZMod 5 => Complex.normSq (A1 f p.1 p.2) ^ 2) (Finset.mem_univ 0)).symm
  have hcard : ((Finset.univ.erase (0 : ZMod 5 × ZMod 5)).card : ℝ) = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card]
  have b := sum_sq_ge (Finset.univ.erase (0 : ZMod 5 × ZMod 5))
    (fun p : ZMod 5 × ZMod 5 => Complex.normSq (A1 f p.1 p.2)) (1 / 6)
  rw [hcard] at b
  beta_reduce at hs1 hs2 b
  rw [h0] at hs1 hs2
  unfold P1
  rw [← hsq]
  nlinarith [b, hs1, hs2, htot]

/-- For normalized φ, χ, the product state has P ≥ 1/9. -/
theorem P_prod_ge_one_ninth (phi chi : ZMod 5 → ℂ)
    (hphi : ∑ y : ZMod 5, Complex.normSq (phi y) = 1)
    (hchi : ∑ y : ZMod 5, Complex.normSq (chi y) = 1) :
    (1 : ℝ) / 9 ≤ P (prod phi chi) := by
  rw [P_prod]
  have h1 := P1_ge_one_third phi hphi
  have h2 := P1_ge_one_third chi hchi
  nlinarith [h1, h2]

/-- Lean-certified subclass: the conjecture holds on product states. -/
theorem conj_of_product (phi chi : ZMod 5 → ℂ)
    (hphi : ∑ y : ZMod 5, Complex.normSq (phi y) = 1)
    (hchi : ∑ y : ZMod 5, Complex.normSq (chi y) = 1) :
    (49 : ℝ) / 625 ≤ P (prod phi chi) :=
  le_trans (by norm_num) (P_prod_ge_one_ninth phi chi hphi hchi)

/-! ### (B) General 25-label subset bound -/

/-- Mass of |A|² on a label set S ⊆ V × V: T_S(ψ) = Σ_{z∈S} |A_ψ(z)|². -/
def T (psi : V → ℂ) (S : Finset (V × V)) : ℝ := ∑ z ∈ S, Complex.normSq (A psi z.1 z.2)

lemma card_VV : Fintype.card (V × V) = 625 := by
  simp [Fintype.card_prod, ZMod.card]

/-- Generic split: (0), S \ {0} (24 labels) and Sᶜ (600 labels). -/
lemma subset_block_bound (a : V × V → ℝ) (S : Finset (V × V)) (h0S : (0 : V × V) ∈ S)
    (hS : S.card = 25) (h00 : a 0 = 1) (htot : ∑ z, a z = 25) :
    1 + ((∑ z ∈ S, a z) - 1) ^ 2 / 24 + (25 - ∑ z ∈ S, a z) ^ 2 / 600
      ≤ ∑ z, a z ^ 2 := by
  have hc1 : ((S.erase 0).card : ℝ) = 24 := by
    rw [Finset.card_erase_of_mem h0S, hS]
    norm_num
  have hc2 : ((Sᶜ).card : ℝ) = 600 := by
    rw [Finset.card_compl, hS, card_VV]
    norm_num
  have hs1 := (Finset.add_sum_erase S a h0S).symm
  have hs2 := (Finset.add_sum_erase S (fun z => a z ^ 2) h0S).symm
  have hs3 := (Finset.sum_add_sum_compl S a).symm
  have hs4 := (Finset.sum_add_sum_compl S (fun z => a z ^ 2)).symm
  have b1 := sum_sq_ge (S.erase 0) a (((∑ z ∈ S, a z) - 1) / 24)
  have b2 := sum_sq_ge Sᶜ a ((25 - ∑ z ∈ S, a z) / 600)
  rw [hc1] at b1
  rw [hc2] at b2
  rw [h00] at hs1 hs2
  have hT1 : ∑ z ∈ S.erase 0, a z = (∑ z ∈ S, a z) - 1 := by linarith
  have hT2 : ∑ z ∈ Sᶜ, a z = 25 - ∑ z ∈ S, a z := by linarith
  rw [hT1] at b1
  rw [hT2] at b2
  rw [hs4, hs2]
  nlinarith [b1, b2]

/-- General subset bound: for any S ∋ 0 with |S| = 25,
P ψ ≥ (1/25)(1 + (T−1)²/24 + (25−T)²/600), T = Σ_{z∈S} |A_ψ(z)|². -/
theorem P_ge_subset (psi : V → ℂ) (h : Normalized psi) (S : Finset (V × V))
    (h0S : (0 : V × V) ∈ S) (hS : S.card = 25) :
    (1 / 25) * (1 + (T psi S - 1) ^ 2 / 24 + (25 - T psi S) ^ 2 / 600) ≤ P psi := by
  have h00 : (fun z : V × V => Complex.normSq (A psi z.1 z.2)) 0 = 1 := by
    simp [A_zero_zero psi h]
  have htot : ∑ z : V × V, (fun z : V × V => Complex.normSq (A psi z.1 z.2)) z = 25 := by
    simp only []
    rw [Fintype.sum_prod_type, sum_normSq_A]
    unfold Normalized at h
    rw [h]
    norm_num
  have hb := subset_block_bound (fun z : V × V => Complex.normSq (A psi z.1 z.2)) S h0S hS
    h00 htot
  beta_reduce at hb
  have hP : ∑ z : V × V, Complex.normSq (A psi z.1 z.2) ^ 2
      = ∑ u : V, ∑ v : V, Complex.normSq (A psi u v) ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [hP] at hb
  unfold P T
  linarith

/-- Lean-certified subclass: the conjecture holds whenever some 25-label set S ∋ 0
has extreme mass, T_S ≤ 1 or T_S ≥ 37/13. -/
theorem conj_of_extreme_subset (psi : V → ℂ) (h : Normalized psi) (S : Finset (V × V))
    (h0S : (0 : V × V) ∈ S) (hS : S.card = 25)
    (hT : T psi S ≤ 1 ∨ 37 / 13 ≤ T psi S) : (49 : ℝ) / 625 ≤ P psi := by
  have hg := P_ge_subset psi h S h0S hS
  have hprod : 0 ≤ (T psi S - 1) * (13 * T psi S - 37) := by
    rcases hT with hT | hT
    · apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
    · apply mul_nonneg <;> linarith
  nlinarith [hg, hprod]

end TwoQuquint

#print axioms TwoQuquint.A_prod
#print axioms TwoQuquint.P_prod
#print axioms TwoQuquint.prod_normalized
#print axioms TwoQuquint.sum_normSq_A1
#print axioms TwoQuquint.P1_ge_one_third
#print axioms TwoQuquint.P_prod_ge_one_ninth
#print axioms TwoQuquint.conj_of_product
#print axioms TwoQuquint.P_ge_subset
#print axioms TwoQuquint.conj_of_extreme_subset

/-! ## D19: attainment by the Alltop fiducial

The Alltop/MUB fiducial ψ(x) = (1/5)·ω^{2(x₁³ + 6x₁x₂²)} has |A(u,v)| = 1/5 on 600 labels,
A = 0 on the other 24 labels (u,v) ≠ 0, and A(0,0) = 1, so P = 49/625. The proof writes
25·A(u,v) = Σ_k n_k ω^k with integer fibre counts n_k (computed by kernel `decide`) and uses
|Σ_k n_k ω^k|² = c₀ − c₁ whenever the autocorrelations satisfy c₁ = c₂.
-/

namespace TwoQuquint

/-- The Alltop/MUB fiducial. -/
def alltop : V → ℂ := fun x => (1/5 : ℂ) * omega ^ ((2 * (x.1^3 + 6 * x.1 * x.2^2) : ZMod 5).val)

/-- Phase exponent of the fiducial. -/
def fA (x : V) : ZMod 5 := 2 * (x.1^3 + 6 * x.1 * x.2^2)

lemma alltop_eq (x : V) : alltop x = (1/5 : ℂ) * omega ^ (fA x).val := rfl

lemma norm_omega : ‖omega‖ = 1 := omega_prim.norm'_eq_one (by norm_num)

lemma normSq_omega_pow (n : ℕ) : Complex.normSq (omega ^ n) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_pow, norm_omega]
  simp

lemma normSq_one_fifth : Complex.normSq (1/5 : ℂ) = 1/25 := by
  rw [show (1/5 : ℂ) = ((1/5 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
  norm_num

theorem alltop_normalized : Normalized alltop := by
  unfold Normalized
  have h : ∀ x : V, Complex.normSq (alltop x) = 1/25 := by
    intro x
    rw [alltop_eq, Complex.normSq_mul, normSq_omega_pow, normSq_one_fifth, mul_one]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, card_V]
  norm_num

/-- Total phase exponent of the (u,v) overlap summand at x. -/
def eA (u v x : V) : ZMod 5 := 4 * fA (x + u) + (v.1 * x.1 + v.2 * x.2) + fA x

lemma A_alltop (u v : V) : A alltop u v = (1/25 : ℂ) * ∑ x : V, omega ^ (eA u v x).val := by
  unfold A
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [alltop_eq, alltop_eq, map_mul, conj_omega_pow]
  have h1 : (starRingEnd ℂ) (1/5 : ℂ) = 1/5 := by simp [map_ofNat]
  have h2 : omega ^ (4 * (fA (x + u)).val) * omega ^ (v.1.val * x.1.val + v.2.val * x.2.val)
      * omega ^ (fA x).val = omega ^ (eA u v x).val := by
    rw [← pow_add, ← pow_add]
    apply omega_pow_eq
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, eA]
  rw [h1, ← h2]
  ring

/-- Fibre counts n_k = #{x : eA u v x = k}. -/
def cntA (u v : V) (k : ZMod 5) : ℕ := (Finset.univ.filter (fun x : V => eA u v x = k)).card

/-- Autocorrelations c₀, c₁, c₂ of the count vector. -/
def ac0 (u v : V) : ℕ :=
  cntA u v 0 ^ 2 + cntA u v 1 ^ 2 + cntA u v 2 ^ 2 + cntA u v 3 ^ 2 + cntA u v 4 ^ 2
def ac1 (u v : V) : ℕ :=
  cntA u v 0 * cntA u v 1 + cntA u v 1 * cntA u v 2 + cntA u v 2 * cntA u v 3
    + cntA u v 3 * cntA u v 4 + cntA u v 4 * cntA u v 0
def ac2 (u v : V) : ℕ :=
  cntA u v 0 * cntA u v 2 + cntA u v 1 * cntA u v 3 + cntA u v 2 * cntA u v 4
    + cntA u v 3 * cntA u v 0 + cntA u v 4 * cntA u v 1

/-- Kernel computation: c₁ = c₂ for every Weyl label. -/
theorem alltop_ac1_eq_ac2 : ∀ u : V, ∀ v : V, ac1 u v = ac2 u v := by decide +kernel

/-- Kernel computation: Σ_{u,v} (c₀ − c₁)² = 625² + 600·25². -/
theorem alltop_sum_sq : (∑ u : V, ∑ v : V, ((ac0 u v : ℤ) - ac1 u v) ^ 2) = 765625 := by
  decide +kernel

lemma sum_fiber (u v : V) :
    ∑ x : V, omega ^ (eA u v x).val = ∑ k : ZMod 5, (cntA u v k : ℂ) * omega ^ k.val := by
  rw [← Finset.sum_fiberwise Finset.univ (eA u v) (fun x => omega ^ (eA u v x).val)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [cntA, Finset.sum_congr rfl (g := fun _ => omega ^ k.val)
    (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]

lemma sum_zmod5 (g : ZMod 5 → ℂ) : ∑ k : ZMod 5, g k = g 0 + g 1 + g 2 + g 3 + g 4 :=
  Fin.sum_univ_five g

lemma S_expand (n : ZMod 5 → ℕ) :
    ∑ k : ZMod 5, (n k : ℂ) * omega ^ k.val
      = n 0 + n 1 * omega + n 2 * omega ^ 2 + n 3 * omega ^ 3 + n 4 * omega ^ 4 := by
  rw [sum_zmod5]
  have h0 : (0 : ZMod 5).val = 0 := rfl
  have h1 : (1 : ZMod 5).val = 1 := rfl
  have h2 : (2 : ZMod 5).val = 2 := rfl
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have h4 : (4 : ZMod 5).val = 4 := rfl
  rw [h0, h1, h2, h3, h4]
  ring

lemma omega_geom : 1 + omega + omega ^ 2 + omega ^ 3 + omega ^ 4 = 0 := by
  have h := omega_prim.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

/-- |a + bω + cω² + dω³ + eω⁴|² = c₀ − c₁ when the autocorrelations satisfy c₁ = c₂. -/
lemma normSq_five (a b c d e : ℕ)
    (h : a*b + b*c + c*d + d*e + e*a = a*c + b*d + c*e + d*a + e*b) :
    Complex.normSq ((a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3 + e * omega ^ 4)
      = ((a^2 + b^2 + c^2 + d^2 + e^2 : ℕ) : ℝ) - ((a*b + b*c + c*d + d*e + e*a : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj]
  have hc : (starRingEnd ℂ) ((a : ℂ) + b * omega + c * omega ^ 2 + d * omega ^ 3 + e * omega ^ 4)
      = a + e * omega + d * omega ^ 2 + c * omega ^ 3 + b * omega ^ 4 := by
    simp only [map_add, map_mul, map_natCast, map_pow, conj_omega]
    linear_combination ((c : ℂ) * omega ^ 3 + d * omega ^ 2 * (omega ^ 5 + 1)
      + e * omega * (omega ^ 10 + omega ^ 5 + 1)) * omega_pow_five
  rw [hc]
  have h' : ((a*b + b*c + c*d + d*e + e*a : ℕ) : ℂ) = ((a*c + b*d + c*e + d*a + e*b : ℕ) : ℂ) := by
    rw [h]
  push_cast at h' ⊢
  linear_combination ((b : ℂ)^2 + c^2 + d^2 + e^2 + (b*c + c*d + d*e) * omega
      + (b*d + c*e) * omega ^ 2 + b*e * omega ^ 3) * omega_pow_five
    + ((a : ℂ)*b + b*c + c*d + d*e + e*a) * omega_geom - (omega ^ 2 + omega ^ 3) * h'

theorem normSq_A_alltop (u v : V) :
    Complex.normSq (A alltop u v) = ((ac0 u v : ℝ) - ac1 u v) / 625 := by
  rw [A_alltop, sum_fiber, S_expand, Complex.normSq_mul]
  have h := alltop_ac1_eq_ac2 u v
  unfold ac1 ac2 at h
  rw [normSq_five _ _ _ _ _ h]
  have h25 : Complex.normSq (1/25 : ℂ) = 1/625 := by
    rw [show (1/25 : ℂ) = ((1/25 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
    norm_num
  rw [h25, ac0, ac1]
  ring

/-- Attainment: the Alltop fiducial has P = 49/625 exactly. -/
theorem P_alltop : P alltop = 49 / 625 := by
  unfold P
  simp_rw [normSq_A_alltop, div_pow, div_eq_mul_inv, ← Finset.sum_mul]
  have h := congrArg (Int.cast : ℤ → ℝ) alltop_sum_sq
  push_cast at h
  rw [h]
  norm_num

/-- The conjectured value 49/625 is attained by a normalized state. -/
theorem conjecture_sharp : ∃ psi : V → ℂ, Normalized psi ∧ P psi = 49 / 625 :=
  ⟨alltop, alltop_normalized, P_alltop⟩

end TwoQuquint

#print axioms TwoQuquint.alltop_normalized
#print axioms TwoQuquint.A_alltop
#print axioms TwoQuquint.alltop_ac1_eq_ac2
#print axioms TwoQuquint.alltop_sum_sq
#print axioms TwoQuquint.normSq_A_alltop
#print axioms TwoQuquint.P_alltop
#print axioms TwoQuquint.conjecture_sharp

/-! ## D20: exact variance reformulation

Write q(z) = |A_ψ(z)|² for z = (u, v) ∈ V × V and let `off` be the 624 labels z ≠ 0.
For normalized ψ: q(0) = 1 and Σ_{z≠0} q(z) = 24, hence
  P ψ = 1/13 + (1/25) Σ_{z≠0} (q(z) − 1/26)².
So P ψ = 1/13 iff q is flat (= 1/26) off the origin, i.e. ψ is a Weyl–Heisenberg F₅²-covariant
SIC fiducial, and the conjecture P ≥ 49/625 is equivalent to the variance bound
Σ_{z≠0} (q(z) − 1/26)² ≥ 25·(49/625 − 1/13) = 12/325. In particular the conjecture implies
that no F₅² SIC exists. Nothing here proves the conjecture: lean_L stays 1/13.
-/

namespace TwoQuquint

/-- q_ψ(z) = |A_ψ(u,v)|² for the Weyl label z = (u, v). -/
def q (psi : V → ℂ) (z : V × V) : ℝ := Complex.normSq (A psi z.1 z.2)

/-- The 624 nonzero Weyl labels z = (u, v) ≠ (0, 0). -/
def off : Finset (V × V) := Finset.univ.erase 0

lemma mem_off (z : V × V) : z ∈ off ↔ z ≠ 0 := by simp [off]

lemma card_off : off.card = 624 := by
  rw [off, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Fintype.card_prod, ZMod.card]

lemma sum_univ_eq_add_off (f : V × V → ℝ) : ∑ z, f z = f 0 + ∑ z ∈ off, f z :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm

theorem q_zero (psi : V → ℂ) (h : Normalized psi) : q psi 0 = 1 := by
  simp [q, A_zero_zero psi h]

lemma sum_q (psi : V → ℂ) (h : Normalized psi) : ∑ z : V × V, q psi z = 25 := by
  unfold q
  rw [Fintype.sum_prod_type, sum_normSq_A]
  unfold Normalized at h
  rw [h]
  norm_num

theorem sum_q_off (psi : V → ℂ) (h : Normalized psi) : ∑ z ∈ off, q psi z = 24 := by
  have h1 := sum_univ_eq_add_off (q psi)
  rw [sum_q psi h, q_zero psi h] at h1
  linarith

lemma P_eq_sum_q (psi : V → ℂ) : P psi = (1 / 25) * ∑ z : V × V, q psi z ^ 2 := by
  unfold P q
  simp only [Fintype.sum_prod_type]

lemma sum_sq_off_expand (psi : V → ℂ) :
    ∑ z ∈ off, (q psi z - 1 / 26) ^ 2
      = ∑ z ∈ off, q psi z ^ 2 - (1 / 13) * ∑ z ∈ off, q psi z + 624 * (1 / 26 : ℝ) ^ 2 := by
  have hc : (624 : ℝ) = (off.card : ℝ) := by rw [card_off]; norm_num
  rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Exact variance reformulation: P ψ = 1/13 + (1/25) Σ_{z≠0} (q(z) − 1/26)². -/
theorem P_variance (psi : V → ℂ) (h : Normalized psi) :
    P psi = 1 / 13 + (1 / 25) * ∑ z ∈ off, (q psi z - 1 / 26) ^ 2 := by
  have hP := P_eq_sum_q psi
  have hs : ∑ z, q psi z ^ 2 = q psi 0 ^ 2 + ∑ z ∈ off, q psi z ^ 2 :=
    sum_univ_eq_add_off (fun z => q psi z ^ 2)
  rw [q_zero psi h] at hs
  have hS1 := sum_q_off psi h
  have hexp := sum_sq_off_expand psi
  linear_combination hP + (1 / 25) * hs - (1 / 25) * hexp + (1 / 325) * hS1

/-- Equality case: P ψ = 1/13 iff |A_ψ(z)|² = 1/26 for all z ≠ 0 (a WH F₅²-covariant SIC fiducial). -/
theorem P_eq_one_thirteenth_iff (psi : V → ℂ) (h : Normalized psi) :
    P psi = 1 / 13 ↔ ∀ z : V × V, z ≠ 0 → q psi z = 1 / 26 := by
  rw [P_variance psi h]
  constructor
  · intro hP z hz
    have hzero : ∑ z ∈ off, (q psi z - 1 / 26) ^ 2 = 0 := by linarith
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => sq_nonneg (q psi z - 1 / 26))).1 hzero z ((mem_off z).2 hz)
    have := (pow_eq_zero_iff two_ne_zero).1 hz2
    linarith
  · intro hq
    have hzero : ∑ z ∈ off, (q psi z - 1 / 26) ^ 2 = 0 :=
      Finset.sum_eq_zero fun z hz => by rw [hq z ((mem_off z).1 hz)]; norm_num
    rw [hzero]
    norm_num

/-- Pointwise form: 49/625 ≤ P ψ iff the off-origin variance is at least 12/325. -/
theorem P_ge_iff_variance (psi : V → ℂ) (h : Normalized psi) :
    (49 : ℝ) / 625 ≤ P psi ↔ ∑ z ∈ off, (q psi z - 1 / 26) ^ 2 ≥ 12 / 325 := by
  rw [P_variance psi h]
  constructor <;> intro h1 <;> linarith

/-- The conjecture is equivalent to the variance bound Σ_{z≠0} (q(z) − 1/26)² ≥ 12/325. -/
theorem conjecture_iff_variance :
    ConjectureStatement ↔
      ∀ psi : V → ℂ, Normalized psi → ∑ z ∈ off, (q psi z - 1 / 26) ^ 2 ≥ 12 / 325 := by
  constructor
  · intro hc psi h
    exact (P_ge_iff_variance psi h).1 (hc psi h)
  · intro hv psi h
    exact (P_ge_iff_variance psi h).2 (hv psi h)

/-- The conjecture implies that no Weyl–Heisenberg F₅²-covariant SIC fiducial exists. -/
theorem no_flat_of_conjecture (hc : ConjectureStatement) :
    ¬ ∃ psi : V → ℂ, Normalized psi ∧ ∀ z : V × V, z ≠ 0 → q psi z = 1 / 26 := by
  rintro ⟨psi, h, hq⟩
  have h1 := hc psi h
  rw [(P_eq_one_thirteenth_iff psi h).2 hq] at h1
  norm_num at h1

end TwoQuquint

#print axioms TwoQuquint.q_zero
#print axioms TwoQuquint.sum_q_off
#print axioms TwoQuquint.P_variance
#print axioms TwoQuquint.P_eq_one_thirteenth_iff
#print axioms TwoQuquint.P_ge_iff_variance
#print axioms TwoQuquint.conjecture_iff_variance
#print axioms TwoQuquint.no_flat_of_conjecture
