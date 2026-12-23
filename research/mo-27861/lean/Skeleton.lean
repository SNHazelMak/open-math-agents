import Mathlib

/-!
# mo-27861 Lean skeleton (Draft–Sketch–Prove phase)

Target direction: `OMA.disproof : ¬ main` — no finite group has a nonconstant periodic automorphism tower.

Every `sorry` below is one node of the minimal-cycle case tree. The convergence metric is the number of `sorry`s
(see `research/mo-27861/LEARNINGS.md`, "Lean-skeleton phase"). Two kinds:

* formalisation nodes (`R_nil`, `R_direct`): mathematics verified informally (S1, D1, A2), Lean work only;
* research leaves (`L_two`, `L_odd`, `L_twist`, `L_nondirect`): OPEN. Our finite-range results (2-group members
  ≥ 2048, 3-group members ≥ 3⁹, nondirect ≥ 18432, twisted ≥ 2²²) are GAP computations over all groups of
  orders up to 2¹⁰ and are NOT Lean-feasible without `native_decide`; a leaf can only close by a uniform argument.

The case split itself (`disproof` at the bottom) is sorry-free.
-/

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

/-! ## Formalisation nodes (mathematics verified, Lean open) -/

/-- S1 (g15) + A2 (g18): a nilpotent cycle member that is not of prime-power order has a Sylow component whose
own automorphism tower is a nonconstant periodic tower of `p`-groups. -/
theorem R_nil (G : Type) [Group G] (hG : OnCycle G) (hnil : Group.IsNilpotent G)
    (hnp : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  sorry

/-- D1 (g14): for an all-direct member `K × N` with `|K^ab|` odd every varying Sylow component of `N` is untwisted
(`A_p = 1`), hence an ordinary nonconstant periodic `p`-group tower. -/
theorem R_direct (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (hodd : Odd (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  sorry

/-! ## Research leaves (OPEN) -/

/-- No nonconstant periodic tower of finite 2-groups. Known: every member has order ≥ 2048 (P7), ≥ 4096 pending P8. -/
theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G := by
  sorry

/-- No nonconstant periodic tower of finite odd `p`-groups. Known: members ≥ p⁸, ≥ 3⁹ for p = 3 (O8). -/
theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G := by
  sorry

/-- No all-direct member `K × N` with `|K^ab|` even on a cycle (contains every twisted 2-orbit; known ≥ 6·2²²). -/
theorem L_twist (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (heven : Even (Nat.card (Abelianization K))) : False := by
  sorry

/-- No non-nilpotent cycle member outside the all-direct shape (S1 "nondirect component"; known ≥ 18432). -/
theorem L_nondirect (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  sorry

/-! ## Assembly (sorry-free) -/

theorem pgroup_case (p : ℕ) (H : Type) [Group H] (hp : p.Prime) (hH : OnCycle H) (hP : IsPGroup p H) :
    False := by
  by_cases h2 : p = 2
  · subst h2
    exact L_two H hH hP
  · exact L_odd p H hp h2 hH hP

theorem disproof :
    ¬ (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsEmpty (MulAut G ≃* G) ∧
      ∃ n : ℕ, 2 ≤ n ∧
        letI := (tower G n).2
        Nonempty ((tower G n).1 ≃* G)) := by
  rintro ⟨G, _, hfin, hemp, hn⟩
  have hc : OnCycle G := ⟨hfin, hemp, hn⟩
  by_cases hpg : ∃ p : ℕ, p.Prime ∧ IsPGroup p G
  · obtain ⟨p, hp, hP⟩ := hpg
    exact pgroup_case p G hp hc hP
  have hnp : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G := fun p hp hP => hpg ⟨p, hp, hP⟩
  by_cases hnil : Group.IsNilpotent G
  · obtain ⟨p, H, _, hp, hH, hP⟩ := R_nil G hc hnil hnp
    exact pgroup_case p H hp hH hP
  by_cases hds : ∃ (K N : Type) (_ : Group K) (_ : Group N), DirectShape G K N
  · obtain ⟨K, N, _, _, hd⟩ := hds
    rcases Nat.even_or_odd (Nat.card (Abelianization K)) with he | ho
    · exact L_twist G K N hc hd he
    · obtain ⟨p, H, _, hp, hH, hP⟩ := R_direct G K N hc hd ho
      exact pgroup_case p H hp hH hP
  · exact L_nondirect G hc hnil fun K N _ _ hd => hds ⟨K, N, inferInstance, inferInstance, hd⟩

end MO27861Skel
