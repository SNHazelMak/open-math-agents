import Mathlib
/- PARTIAL (attempt 1). `gaschutz_order` is proved from ONE sorried helper:
   * `MO27861Skel.PG.gaschutz_core` : a finite nonabelian p-group with |Z(P)| ≤ p in which every
     central endomorphism f : P →* P (values in Z(P)) is a commutator map x ↦ x⁻¹ c x c⁻¹
     (i.e. all central automorphisms are inner) has a p-subgroup of Aut P not inside Inn P.
     This is Gaschütz (1966) in the remaining case; GAP shows cocycles relative to maximal
     subgroups M (Z(M)-valued, P/M cyclic) do not suffice in general (SmallGroup(32,6),
     SmallGroup(128,764/836), SmallGroup(729,70/76)); Gaschütz's proof uses
     H^1(P/Φ(P), Z(Φ(P))) for the noncyclic quotient P/Φ (Tate cohomological triviality).
   Proved here: |Inn P|·|Z(P)| = |P|; any p-subgroup of Aut P not inside Inn P gives
   p·|Inn P| ≤ |Aut P|; the central case (a non-commutator central endomorphism yields a
   noninner automorphism of order p, using that central endomorphisms kill Z(P) when |Z(P)| = p). -/-- BEGIN DEFS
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

section GaschutzOrder
variable {p : ℕ} {P : Type} [Group P]

theorem conj_range_normal : (MulAut.conj : P →* MulAut P).range.Normal := by
  refine ⟨fun n hn φ => ?_⟩
  obtain ⟨g, rfl⟩ := hn
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem conj_ker_eq_center : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := congrArg (fun φ : MulAut P => φ x) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h x]; group

theorem card_inn_mul_center [Finite P] :
    Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) = Nat.card P := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MonoidHom.ker (MulAut.conj : P →* MulAut P))
  have h2 : Nat.card (P ⧸ MonoidHom.ker (MulAut.conj : P →* MulAut P)) =
      Nat.card (MulAut.conj : P →* MulAut P).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have h3 : Nat.card (MonoidHom.ker (MulAut.conj : P →* MulAut P)) = Nat.card (center P) := by
    rw [conj_ker_eq_center]
  rw [h1, h2, h3]

/-- Any `p`-subgroup of `Aut P` not contained in `Inn P` forces `p * |Inn P| ≤ |Aut P|`. -/
theorem p_mul_inn_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H : Subgroup (MulAut P))
    (hH : IsPGroup p H) (hn : ¬ H ≤ (MulAut.conj : P →* MulAut P).range) :
    p * Nat.card (MulAut.conj : P →* MulAut P).range ≤ Nat.card (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (MulAut.conj : P →* MulAut P).range
  have : I.Normal := conj_range_normal
  have hI : IsPGroup p I :=
    hP.of_surjective (MulAut.conj : P →* MulAut P).rangeRestrict
      (MulAut.conj : P →* MulAut P).rangeRestrict_surjective
  have hS : IsPGroup p (I ⊔ H : Subgroup (MulAut P)) := hI.to_sup_of_normal_left hH
  obtain ⟨n, hn'⟩ := hI.exists_card_eq
  obtain ⟨m, hm⟩ := hS.exists_card_eq
  have hle : I ≤ I ⊔ H := le_sup_left
  have hdvd : Nat.card I ∣ Nat.card (I ⊔ H : Subgroup (MulAut P)) := Subgroup.card_dvd_of_le hle
  have hne : Nat.card I ≠ Nat.card (I ⊔ H : Subgroup (MulAut P)) := by
    intro he
    apply hn
    have := Subgroup.eq_of_le_of_card_ge hle he.ge
    rw [this]; exact le_sup_right
  rw [hn', hm] at hdvd hne
  have hnm : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hnm' : n < m := lt_of_le_of_ne hnm (fun h => hne (h ▸ rfl))
  calc p * Nat.card I = p ^ (n + 1) := by rw [hn', pow_succ, mul_comm]
    _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hnm'
    _ = Nat.card (I ⊔ H : Subgroup (MulAut P)) := hm.symm
    _ ≤ Nat.card (MulAut P) := Subgroup.card_le_card_group _

theorem gz_center_card [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card (center P) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hn ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  have hc : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨k, hk⟩ := (hP.to_subgroup (center P)).exists_card_eq
  have h1 : 1 < Nat.card (center P) := Finite.one_lt_card_iff_nontrivial.mpr hc
  rw [hk] at h1 hz ⊢
  have hk0 : k ≠ 0 := by rintro rfl; simp at h1
  apply le_antisymm hz
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)

/-- A central endomorphism of `P` kills the centre (else `P = Z(P) × ker f` would have a larger
centre, or be abelian). -/
theorem gz_central_sq [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P) :
    ∀ x, f (f x) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ := gz_center_card hp hP hn hz
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hZK : center P ⊓ f.ker = ⊥ := by
    have hle : center P ⊓ f.ker ≤ center P := inf_le_left
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hZ, Nat.dvd_prime hp] at hdvd
    rcases hdvd with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · exfalso
      have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [h, hZ])
      have hm : f x0 ∈ center P ⊓ f.ker := by rw [heq]; exact hf x0
      exact hx0 hm.2
  have hinj : ∀ a ∈ center P, f a = 1 → a = 1 := fun a ha h1 => by
    have hm : a ∈ center P ⊓ f.ker := ⟨ha, h1⟩
    rw [hZK] at hm
    exact hm
  let g : center P → center P := fun a => ⟨f a, hf a⟩
  have ginj : Function.Injective g := by
    intro a b hab
    have hab' : f a = f b := congrArg Subtype.val hab
    apply Subtype.ext
    have hm : (a : P) * (b : P)⁻¹ ∈ center P := (center P).mul_mem a.2 ((center P).inv_mem b.2)
    have := hinj _ hm (by rw [map_mul, map_inv, hab', mul_inv_cancel])
    exact mul_inv_eq_one.mp this
  have gsurj := Finite.injective_iff_surjective.mp ginj
  have hKc : ∀ k ∈ f.ker, (∀ k' ∈ f.ker, k * k' = k' * k) → k = 1 := by
    intro k hk hcomm
    have hkZ : k ∈ center P := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨⟨z, hz⟩, hgz⟩ := gsurj ⟨f x, hf x⟩
      have hfz : f z = f x := congrArg Subtype.val hgz
      have hk' : x * z⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hfz, mul_inv_cancel]
      have h1 := hcomm _ hk'
      have h2 : k * z = z * k := (Subgroup.mem_center_iff.mp hz k)
      calc x * k = (x * z⁻¹) * (z * k) := by group
        _ = (x * z⁻¹) * (k * z) := by rw [h2]
        _ = (k * (x * z⁻¹)) * z := by rw [← mul_assoc, ← h1]
        _ = k * x := by group
    exact hinj k hkZ hk
  have hKbot : f.ker = ⊥ := by
    by_contra hK
    have : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot _).mpr hK
    have hpk : IsPGroup p f.ker := hP.to_subgroup f.ker
    have : Nontrivial (center f.ker) := hpk.center_nontrivial
    obtain ⟨⟨k, hk⟩, hk1⟩ := exists_ne (1 : center f.ker)
    apply hk1
    have hk2 := hKc k k.2 (fun k' hk' =>
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨k', hk'⟩)).symm)
    exact Subtype.ext (Subtype.ext hk2)
  apply hn
  have finj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hKbot
  refine ⟨⟨fun a b => finj ?_⟩⟩
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hf b) (f a)

/-- The central automorphism `x ↦ x * f x` (copied from `NilReduction.autPow`/`shear`). -/
theorem gz_autPow (a : MulAut P) {x z : P} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']

theorem gz_shear (f : P →* P) (h : ∀ x, f x ∈ center P) (hk : ∀ x, f (f x) = 1)
    (ht : ∀ x, f x ^ p = 1) :
    ∃ a : MulAut P, a ^ p = 1 ∧ ∀ x, a x = x * f x := by
  let a : MulAut P :=
    { toFun := fun x => x * f x
      invFun := fun x => x / f x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y,
          mul_assoc] }
  refine ⟨a, MulEquiv.ext fun x => ?_, fun _ => rfl⟩
  have hz : a (f x) = f x := by change f x * f (f x) = _; rw [hk, mul_one]
  rw [gz_autPow a (x := x) rfl hz, ht, mul_one, MulAut.one_apply]

/-- Central case: a central endomorphism that is not a commutator map yields a noninner
automorphism of order dividing `p`. -/
theorem gz_central_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P)
    (hnc : ¬ ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  have hZ := gz_center_card hp hP hn hz
  have ht : ∀ x, f x ^ p = 1 := by
    intro x
    have h1 : (⟨f x, hf x⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
    rw [hZ] at h1
    exact congrArg Subtype.val h1
  obtain ⟨a, hap, ha⟩ := gz_shear f hf (gz_central_sq hp hP hn hz f hf) ht
  refine ⟨Subgroup.zpowers a, IsPGroup.of_card_dvd_pow (n := 1) ?_, ?_⟩
  · rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hap
  · intro hle
    obtain ⟨c, hc⟩ := hle (Subgroup.mem_zpowers a)
    apply hnc
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun φ : MulAut P => φ x) hc
    simp only [MulAut.conj_apply] at this
    rw [this, ha x]; group

/-- **Remaining core (Gaschütz 1966, case `|Z(P)| = p`, all central automorphisms inner).**
A finite nonabelian `p`-group with `|Z(P)| ≤ p` in which every central endomorphism is a
commutator map `x ↦ x⁻¹ c x c⁻¹` has a `p`-subgroup of `Aut P` not contained in `Inn P`. -/
theorem gaschutz_core [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  sorry

theorem gaschutz_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  by_cases hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)
  · exact gaschutz_core hp hP hn hz hc
  · push Not at hc
    obtain ⟨f, hf, hnc⟩ := hc
    exact gz_central_outer hp hP hn hz f hf (by push Not; exact hnc)

theorem gaschutz_order [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card P ≤ Nat.card (MulAut P) := by
  obtain ⟨H, hH, hn'⟩ := gaschutz_outer hp hP hn hz
  have h1 := card_inn_mul_center (P := P)
  have h2 := p_mul_inn_le hp hP H hH hn'
  calc Nat.card P = Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) := h1.symm
    _ ≤ Nat.card (MulAut.conj : P →* MulAut P).range * p := Nat.mul_le_mul_left _ hz
    _ = p * Nat.card (MulAut.conj : P →* MulAut P).range := mul_comm _ _
    _ ≤ Nat.card (MulAut P) := h2

end GaschutzOrder
end PG
end MO27861Skel




