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

namespace PG

-- BEGIN PGDEFS
/-! ## Invariants (Lp5b, "Claim" and §0–§2 notation)

All invariants are honest definitions for an arbitrary group `P` and a prime `p`;
they are only *used* for finite `p`-groups. -/

open Subgroup

/-- `H` is elementary abelian of exponent dividing `p`. -/
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

/-- `a(P)`: the largest dimension of an elementary abelian `p`-subgroup (Lp5b, Claim). -/
noncomputable def eaRank (p : ℕ) (P : Type) [Group P] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}

/-- A *maximum*: an elementary abelian subgroup of dimension `a(P)`. -/
def IsMaximum (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsElemAb p M ∧ Nat.card M = p ^ eaRank p P

/-- The cost of `M`: `log_p |(⟨M^P⟩)'|`. -/
noncomputable def maxCost (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  Nat.log p (Nat.card ↥⁅normalClosure (M : Set P), normalClosure (M : Set P)⁆)

/-- `q(P) = min` of the cost over all maxima (Lp5b, Claim). -/
noncomputable def qInv (p : ℕ) (P : Type) [Group P] : ℕ :=
  sInf {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c}

/-- Exponent of the centre (P3 §1). -/
noncomputable def zExp (P : Type) [Group P] : ℕ := Monoid.exponent (center P)

/-- `|S|` for `S = Z(P)[p]`; thus `r = log_p (sCard p P)` and `r ≥ 2 ↔ p < sCard p P`. -/
noncomputable def sCard (p : ℕ) (P : Type) [Group P] : ℕ :=
  Nat.card {z : P // z ∈ center P ∧ z ^ p = 1}

/-- The centre is elementary abelian (`S = Z(P)`, Lp5b §5 end / §6). -/
def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1

/-- `S = Z(P)[p] ≤ Φ(P)` (Lp5b §1). -/
def SLeFrat (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ z ∈ center P, z ^ p = 1 → z ∈ frattini P

/-- A normal maximum. -/
def IsNormalMax (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsMaximum p M ∧ M.Normal

/-- The large-centralizer alternative of Lp5b §4–§5: a normal maximum `M` with `C_P(M) > M`. -/
def BigCent (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, IsNormalMax p M ∧ M < centralizer (M : Set P)

/-- Lp5b §5 conclusion "T is the unique subgroup of order p in W = P/M", phrased without
quotients: for every normal maximum `M` with `C_P(M) > M` there is exactly one subgroup `H ≥ M`
with `|H : M| = p`. -/
def UniqAbove (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsNormalMax p M → M < centralizer (M : Set P) →
    ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M

/-- A nonabelian *equality edge* `P → Aut P` of `p`-groups (Lp5b §1): `P`, `Aut P` are `p`-groups,
`P` is nonabelian and `a(Aut P) = a(P)`. -/
def Edge (p : ℕ) (P : Type) [Group P] : Prop :=
  IsPGroup p P ∧ IsPGroup p (MulAut P) ∧ ¬ IsMulCommutative P ∧ eaRank p (MulAut P) = eaRank p P

-- END PGDEFS

variable {p : ℕ} {P : Type} [Group P]

namespace CenterElem

theorem primeQuotient {G H : Type} [Group G] [Group H] [Finite G] [Nontrivial G]
    [hp : Fact p.Prime] (hg : IsPGroup p G) (hh : Nat.card H = p) :
    ∃ f : G →* H, Function.Surjective f := by
  obtain ⟨n, hn, he⟩ := hg.nontrivial_iff_card.mp (inferInstance : Nontrivial G)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨L, hL⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := m)
    (by rw [he, pow_succ]; exact dvd_mul_right _ _)
  have hi : L.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := L))
    rw [L.index_mul_card, hL, he, pow_succ, Nat.mul_comm]
  have hmin := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
  have heq := (Nat.prime_dvd_prime_iff_eq hmin hp.out).mp
    (hmin.dvd_of_dvd_pow (show (Nat.card G).minFac ∣ p ^ (m+1) by
      exact (Nat.minFac_dvd (Nat.card G)).trans (dvd_of_eq he)))
  have : L.Normal := normal_of_index_eq_minFac_card (hi.trans heq.symm)
  let e := mulEquivOfPrimeCardEq (G := G ⧸ L) (L.index_eq_card.symm.trans hi) hh
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' L),
    e.surjective.comp (QuotientGroup.mk'_surjective L)⟩

theorem displacement {a : MulAut P} (ha : a ∈ center (MulAut P)) (x : P) :
    x⁻¹ * a x ∈ center P := by
  have ce : MulAut.conj (a x) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    obtain ⟨w,rfl⟩ := a.surjective y
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun (mem_center_iff.mp ha (MulAut.conj x)).symm w
  have one : MulAut.conj (x⁻¹ * a x) = 1 := by rw [map_mul, map_inv, ce, inv_mul_cancel]
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show (x⁻¹ * a x) * y * (x⁻¹ * a x)⁻¹ = y from
      DFunLike.congr_fun one y)).symm

/-- A shear from the quotient by a central line onto that line forces every
element of the centre of the automorphism group to preserve the line. -/
theorem preserveLine [Finite P] [Fact p.Prime] (hP : IsPGroup p P) (hn : ¬ IsCyclic P)
    {a : MulAut P} (ha : a ∈ center (MulAut P)) {z : P} (hc : z ∈ center P)
    (ho : orderOf z = p) : a z ∈ zpowers z := by
  have hle : zpowers z ≤ center P := zpowers_le.mpr hc
  have : (zpowers z).Normal := by
    constructor
    intro y hy w
    rw [mem_center_iff.mp (hle hy) w, mul_inv_cancel_right]
    exact hy
  have : Nontrivial (P ⧸ zpowers z) := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨z,QuotientGroup.subgroup_eq_top_of_subsingleton (zpowers z) h⟩)
  obtain ⟨u,hu⟩ := primeQuotient (hP.to_quotient (zpowers z)) ((Nat.card_zpowers z).trans ho)
  let v := u.comp (QuotientGroup.mk' (zpowers z))
  let f := (zpowers z).subtype.comp v
  have hf (x : P) : f x ∈ zpowers z := (v x).property
  have hk (x : P) : f (f x) = 1 := by
    have e : QuotientGroup.mk' (zpowers z) (f x) = 1 := (QuotientGroup.eq_one_iff _).mpr (hf x)
    change (zpowers z).subtype (u (QuotientGroup.mk' (zpowers z) (f x))) = 1
    rw [e, map_one, map_one]
  let b : MulAut P :=
    { toFun := fun x => x * f x
      invFun := fun x => x / f x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (hle (hf x)) y,
          mul_assoc] }
  obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective (zpowers z))) ⟨z,mem_zpowers _⟩
  have hx' : f x = z := congrArg Subtype.val hx
  have eq : a x * f (a x) = a (x * f x) := DFunLike.congr_fun (mem_center_iff.mp ha b) x
  rw [hx', map_mul, mul_right_inj] at eq
  rw [← eq]
  exact hf _

/-- On a line of order `p`, raising the scalar to a `p`-power does not change it. -/
theorem fixedLine [Fact p.Prime] (hA : IsPGroup p (MulAut P)) {a : MulAut P} {z : P}
    (ho : orderOf z = p) (h : a z ∈ zpowers z) : a z = z := by
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp h
  have iter (n : ℕ) : (a ^ n) z = z ^ (m ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' a, MulAut.mul_apply, ih, map_zpow, ← hm, ← zpow_mul, pow_succ' m]
  obtain ⟨k,hk⟩ := hA a
  calc
    a z = z ^ m := hm.symm
    _ = z ^ (m ^ (p ^ k)) := by
      rw [zpow_eq_zpow_iff_modEq, ho, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow,
        ZMod.pow_card_pow]
    _ = z := by rw [← iter, hk, MulAut.one_apply]

end CenterElem

theorem center_elem_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) (hz : ZElem p P) : ZElem p (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha
  apply MulEquiv.ext
  intro x
  let z := x⁻¹ * a x
  have hc : z ∈ center P := CenterElem.displacement ha x
  have ht := hz z hc
  have hf : a z = z := by
    by_cases h : z = 1
    · rw [h, map_one]
    have ho : orderOf z = p := orderOf_eq_prime_iff.mpr ⟨ht,h⟩
    exact CenterElem.fixedLine hA ho (CenterElem.preserveLine hP hn ha hc ho)
  have hx : a x = x * z := by simp [z]
  have iter (n : ℕ) : (a ^ n) x = x * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, hx, map_pow, hf, mul_assoc, ← pow_succ']
  rw [iter, ht, mul_one, MulAut.one_apply]

end PG
end MO27861Skel
