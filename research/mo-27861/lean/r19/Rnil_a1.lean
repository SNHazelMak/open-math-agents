import Mathlib

-- BEGIN DEFS
namespace OMA.S_mo_27861

/-- The automorphism tower of `G` (verbatim from `statements/mo-27861.lean`). -/
def tower (G : Type) [Group G] : ℕ → Σ H : Type, Group H
  | 0 => ⟨G, inferInstance⟩
  | (n + 1) =>
    letI := (tower G n).2
    ⟨MulAut (tower G n).1, inferInstance⟩

end OMA.S_mo_27861

namespace MO27861Skel

open OMA.S_mo_27861

/-- `G` is finite, `Aut G ≇ G`, and `Aut⁽ⁿ⁾ G ≅ G` for some `n ≥ 2` (exactly the body of `main`). -/
def OnCycle (G : Type) [Group G] : Prop :=
  Finite G ∧ IsEmpty (MulAut G ≃* G) ∧
    ∃ n : ℕ, 2 ≤ n ∧
      letI := (tower G n).2
      Nonempty ((tower G n).1 ≃* G)

/-- A complete group: trivial centre and every automorphism inner. -/
def IsCompleteGroup (K : Type) [Group K] : Prop :=
  Subgroup.center K = ⊥ ∧ Function.Surjective (MulAut.conj : K →* MulAut K)

/-- `G ≅ K × N` with `K` complete and `N` nilpotent (an "all-direct" member, S1/D1). -/
def DirectShape (G K N : Type) [Group G] [Group K] [Group N] : Prop :=
  Nonempty (G ≃* K × N) ∧ IsCompleteGroup K ∧ Group.IsNilpotent N

-- END DEFS

namespace NilReduction

variable {G H : Type} [Group G] [Group H]

abbrev Level (G : Type) [Group G] (i : ℕ) := (tower G i).1

local instance levelGroup (G : Type) [Group G] (i : ℕ) : Group (Level G i) :=
  (tower G i).2

theorem levelCongr (e : G ≃* H) (i : ℕ) : Nonempty (Level G i ≃* Level H i) := by
  induction i with
  | zero => exact ⟨e⟩
  | succ i ih =>
    obtain ⟨f⟩ := ih
    exact ⟨MulAut.congr f⟩

theorem levelAdd (G : Type) [Group G] (i j : ℕ) :
    Nonempty (Level G (i+j) ≃* Level (Level G i) j) := by
  induction j with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ j ih =>
    obtain ⟨f⟩ := ih
    exact ⟨MulAut.congr f⟩

theorem levelShift (G : Type) [Group G] (i : ℕ) :
    Nonempty (Level G (i+1) ≃* Level (MulAut G) i) := by
  rw [Nat.add_comm]
  exact levelAdd G 1 i

theorem autCycle (hc : OnCycle G) : OnCycle (MulAut G) := by
  obtain ⟨hf, hem, n, hn, ⟨e⟩⟩ := hc
  obtain ⟨s⟩ := levelShift G n
  refine ⟨inferInstance, ⟨fun a => ?_⟩, n, hn, ⟨s.symm.trans (MulAut.congr e)⟩⟩
  have aux : ∀ m : ℕ, 1 ≤ m → Nonempty (MulAut (Level G m) ≃* Level G m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _
      cases m with
      | zero => exact ⟨a⟩
      | succ m =>
        obtain ⟨f⟩ := ih (Nat.succ_pos _)
        exact ⟨MulAut.congr f⟩
  obtain ⟨f⟩ := aux n (by omega)
  exact hem.false (((MulAut.congr e).symm.trans f).trans e)

theorem levelCycle (hc : OnCycle G) (i : ℕ) : OnCycle (Level G i) := by
  induction i with
  | zero => exact hc
  | succ i ih => exact autCycle ih

theorem nilBack (h : Group.IsNilpotent (MulAut G)) : Group.IsNilpotent G := by
  apply Subgroup.isNilpotent_of_ker_le_center (MulAut.conj : G →* MulAut G)
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hxy : x * y * x⁻¹ = y :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y
  exact (mul_inv_eq_iff_eq_mul.mp hxy).symm

theorem nilBackMany (G : Type) [Group G] (n : ℕ)
    (h : Group.IsNilpotent (Level G n)) : Group.IsNilpotent G := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (nilBack (G := Level G n) h)

theorem levelNil (hc : OnCycle G) (h : Group.IsNilpotent G) (i : ℕ) :
    Group.IsNilpotent (Level G i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨_, _, n, hn, ⟨e⟩⟩ := levelCycle hc i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨s⟩ := levelShift (Level G i) m
    exact nilBackMany (MulAut (Level G i)) m
      ((Group.isNilpotent_congr (e.symm.trans s)).mp ih)

end NilReduction

theorem R_nil (G : Type) [Group G] (hG : OnCycle G) (hnil : Group.IsNilpotent G)
    (hnp : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  sorry

end MO27861Skel
