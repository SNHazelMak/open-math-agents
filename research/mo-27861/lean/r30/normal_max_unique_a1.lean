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

/- We bound the obstruction using a first-order twist over the prime field.
The large-centralizer argument uses a larger normal subgroup instead of cyclic freeness. -/
namespace Unique30

open scoped commutatorElement

variable {p : ℕ} {P : Type} [Group P]

private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)

variable {N L K M B R J : Subgroup P}

abbrev inn (H : Subgroup P) := H.map (MulAut.conj : P →* MulAut P)

/-- The properties of the shifts used in the restriction count. -/
structure Shifts (p : ℕ) (N L K : Subgroup P) (D : Subgroup (MulAut P)) : Prop where
  elem : IsElemAb p D
  move : ∀ a ∈ D, ∀ g : P, a g * g⁻¹ ∈ L
  central : ∀ a ∈ D, ∀ n ∈ N, a n * n⁻¹ ∈ center P
  fixK : ∀ a ∈ D, ∀ k ∈ K, a k = k

lemma displacement_mul (a b : MulAut P) (x : P) (hf : a (b x * x⁻¹) = b x * x⁻¹) :
    (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) := by
  rw [map_mul, map_inv] at hf
  rw [MulAut.mul_apply, ← hf, mul_assoc, inv_mul_cancel_left]

/-- Full displacement group. Use `K` for all restrictions and a hyperplane
`J` over `K` for the restrictions proportional to one character. -/
def shiftGroup (N L K : Subgroup P) (lk : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ g : P, a g * g⁻¹ ∈ L) ∧
    (∀ n ∈ N, a n * n⁻¹ ∈ center P) ∧ ∀ k ∈ K, a k = k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have he (x : P) := displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
    exact ⟨fun g => (he g).symm ▸ L.mul_mem (hb.1 g) (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).mul_mem (hb.2.1 n hn) (ha.2.1 n hn),
      fun k hk => by rw [MulAut.mul_apply, hb.2.2 k hk, ha.2.2 k hk]⟩
  inv_mem' := by
    intro a ha
    have he (x : P) : a⁻¹ x * x⁻¹ = (a x * x⁻¹)⁻¹ := by
      apply a.injective
      rw [map_mul, MulAut.apply_inv_self, map_inv, map_inv, ha.2.2 _ (lk (ha.1 x)),
        mul_inv_rev, inv_inv]
    refine ⟨fun g => (he g).symm ▸ L.inv_mem (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).inv_mem (ha.2.1 n hn), ?_⟩
    intro k hk
    apply a.injective
    rw [MulAut.apply_inv_self, ha.2.2 k hk]

lemma shift_properties (hl : IsElemAb p L) (lk : L ≤ K) (N : Subgroup P) :
    Shifts p N L K (shiftGroup N L K lk) := by
  have he (a : MulAut P) (ha : a ∈ shiftGroup N L K lk)
      (b : MulAut P) (hb : b ∈ shiftGroup N L K lk) (x : P) :
      (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) :=
    displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
  refine ⟨⟨?_, ?_⟩, fun _ ha => ha.1, fun _ ha => ha.2.1, fun _ ha => ha.2.2⟩
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [he a ha b hb, he b hb a ha, hl.1 _ (hb.1 x) _ (ha.1 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have hh (i : ℕ) : (a ^ i) x * x⁻¹ = (a x * x⁻¹) ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, he _ ((shiftGroup N L K lk).pow_mem ha i) _ ha, ih, ← pow_succ']
    exact mul_inv_eq_one.mp ((hh p).trans (hl.2 _ (ha.1 x)))

/-- A nontrivial normal subgroup contains a central line. -/
lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center P ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Nat.card N := hcard.symm ▸ dvd_pow_self _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N from fun g => smul_one g)
  have hc : (z : P) ∈ center P := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g * (z : P) * g⁻¹ = (z : P) from
      congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have hz' : (z : P) ≠ 1 := fun h => hz1 (Subtype.ext h.symm)
  exact ⟨_, N.pow_mem z.property _, (center P).pow_mem hc _,
    orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hP.dvd_orderOf hz')⟩

/-- Lift one central line in `N/M`. The lift is normal in `P`, including
when `N` is a proper normal subgroup. -/
lemma central_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : M.Normal) (hn : N.Normal) (hlt : M < N) :
    ∃ x : P, let J := zpowers x ⊔ M
             M < J ∧ J ≤ N ∧ J.Normal ∧ Nat.card J = Nat.card M * p ∧
               ⁅(⊤ : Subgroup P), J⁆ ≤ M ∧ ∀ y ∈ J, y ^ p ∈ M := by
  let f := QuotientGroup.mk' M
  have hk : f.ker = M := QuotientGroup.ker_mk' _
  have hn' : N.map f ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, hk]
    exact hlt.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩, hxc, ho⟩ :=
    central_line hp (hP.to_quotient M) (hn.map f (QuotientGroup.mk'_surjective M)) hn'
  let J := zpowers x ⊔ M
  have hmj : M ≤ J := le_sup_right
  have hi : M.relIndex J = p := by
    have h := relIndex_ker (zpowers x) f
    rw [hk, MonoidHom.map_zpowers, Nat.card_zpowers, ho] at h
    exact (relIndex_sup_right _ _).trans h
  have hc : J.map f = zpowers (f x) := by
    rw [show J = zpowers x ⊔ M from rfl, Subgroup.map_sup, MonoidHom.map_zpowers,
      (Subgroup.map_eq_bot_iff M).mpr hk.ge, sup_bot_eq]
  have hcomm : ⁅(⊤ : Subgroup P), J⁆ ≤ M := by
    apply commutator_le.mpr
    intro g _ y hy
    have hy' : f y ∈ center (P ⧸ M) :=
      (hc.le.trans (zpowers_le.mpr hxc)) (mem_map_of_mem f hy)
    rw [← hk, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp hy' _
  refine ⟨x, ⟨hmj, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩,
    sup_le (zpowers_le.mpr hx) hlt.le, commutator_top_left_le_iff.mp (hcomm.trans hmj),
    ?_, hcomm, ?_⟩
  · simpa only [relIndex_bot_left, hi] using
      (relIndex_mul_relIndex ⊥ M J bot_le hmj).symm
  · intro y hy
    rw [← hk, MonoidHom.mem_ker, map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (hc.le (mem_map_of_mem f hy))).trans ho.dvd)

lemma size_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (ha : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le (show k ≤ eaRank p P from
    le_csSup (rankSet_bddAbove hp) ⟨M, ha, hk⟩)

lemma card_index (h : M ≤ N) : Nat.card M * M.relIndex N = Nat.card N := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ M N bot_le h

lemma card_inf_index (M K : Subgroup P) :
    Nat.card ↥(M ⊓ K) * K.relIndex M = Nat.card M := by
  rw [← inf_relIndex_left M K, card_index inf_le_left]

lemma card_join (hc : M ≤ centralizer (K : Set P)) :
    Nat.card ↥(M ⊔ K) = Nat.card K * K.relIndex M := by
  let := normal_subgroupOf_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  let := normal_subgroupOf_sup_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  have he : K.relIndex (M ⊔ K) = K.relIndex M :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient M K
      (hc.trans (centralizer_le_normalizer _))).toEquiv.symm
  rw [← he, card_index le_sup_right]

lemma ea_join (hm : IsElemAb p M) (hk : IsElemAb p K)
    (hc : M ≤ centralizer (K : Set P)) : IsElemAb p (M ⊔ K) := by
  have comm : M ⊔ K ≤ centralizer (↑(M ⊔ K) : Set P) := by
    have h1 : M ≤ centralizer (M : Set P) := fun _ hx _ hy => hm.1 _ hy _ hx
    have h2 : K ≤ centralizer (K : Set P) := fun _ hx _ hy => hk.1 _ hy _ hx
    exact sup_le (le_centralizer_iff.mpr (sup_le h1 (le_centralizer_iff.mp hc)))
      (le_centralizer_iff.mpr (sup_le hc h2))
  refine ⟨fun x hx y hy => comm hy x hx, ?_⟩
  intro x hx
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M K
    (hc.trans (centralizer_le_normalizer _))] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [(show Commute y z from (hc hy z hz).symm).mul_pow, hm.2 y hy, hk.2 z hz, one_mul]

lemma adjoin_elem (hm : IsElemAb p M) {y : P} (hy : y ^ p = 1)
    (hc : y ∈ centralizer (M : Set P)) : IsElemAb p (zpowers y ⊔ M) := by
  refine ea_join ⟨?_, ?_⟩ hm (zpowers_le.mpr hc)
  · rintro x hx z hz
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hz
    exact ((Commute.refl y).zpow_left i |>.zpow_right j).eq
  · exact fun x hx => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers hx).trans (orderOf_dvd_of_pow_eq_one hy))

lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hm : IsMaximum p M)
    {y : P} (hy : y ^ p = 1) (hc : y ∈ centralizer (M : Set P)) : y ∈ M := by
  have he : M = zpowers y ⊔ M := eq_of_le_of_card_ge le_sup_right
    ((size_le hp hP (adjoin_elem hm.1 hy hc)).trans hm.2.ge)
  exact (he.ge : zpowers y ⊔ M ≤ M) (mem_sup_left (mem_zpowers y))

lemma conj_kernel : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · exact fun h y => (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · exact fun h => MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm

lemma conj_comm {a : MulAut P} {y : P} (hz : a y * y⁻¹ ∈ center P) :
    MulAut.conj y * a = a * MulAut.conj y := by
  rw [← conj_kernel, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hz
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulAut.mul_apply]
  conv_lhs => rw [← hz]
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

lemma shifts_comm {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    inn N ≤ centralizer (D : Set (MulAut P)) := by
  rintro _ ⟨n, hn, rfl⟩ a ha
  exact (conj_comm (d.central a ha n hn)).symm

lemma s_gt_one [Finite P] (hp : p.Prime) (hE : Edge p P) : 1 < sCard p P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hE.2.2.1 ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have := hE.1.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center P)
  have hz' : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
  have ho := orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hE.1.dvd_orderOf hz')
  obtain ⟨he, hn⟩ := orderOf_eq_prime_iff.mp ho
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨_, (center P).pow_mem z.property _, he⟩, ⟨1, one_mem _, one_pow _⟩,
      fun h => hn (congrArg Subtype.val h)⟩⟩

lemma inn_ea (hm : IsElemAb p M) : IsElemAb p (inn M) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hm.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hm.2 x hx, map_one]

lemma shift_product {D : Subgroup (MulAut P)} (d : Shifts p N L K D)
    (hm : IsMaximum p M) (hmn : M ≤ N) :
    IsElemAb p (inn M ⊔ D) ∧ Nat.card ↥(inn M ⊔ D) =
      Nat.card D * (D.comap MulAut.conj).relIndex M := by
  have hc := (map_mono hmn).trans (shifts_comm d)
  exact ⟨ea_join (inn_ea hm.1) d.elem hc, by rw [card_join hc, relIndex_comap]⟩

lemma idx_pos [Finite P] (K M : Subgroup P) : 0 < K.relIndex M :=
  Nat.pos_of_ne_zero (fun h => (Nat.card_pos (α := M)).ne' (by
    have he := card_inf_index M K
    rw [h, mul_zero] at he
    exact he.symm))

lemma shift_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card D ≤ Nat.card ↥(M ⊓ D.comap MulAut.conj) := by
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  apply Nat.le_of_mul_le_mul_right _ (idx_pos (D.comap MulAut.conj) M)
  rw [card_inf_index, ← hcard, hm.2, ← hE.2.2.2]
  exact size_le hp hE.2.1 hea

section Plane

variable {W V : Type} [Group W] [Group V]

def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)

def Fibre (ρ : W →* MulAut V) (β γ : W → W → ZMod p) (t : V) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) =
      z.1 ^ (β x y).val * t ^ (γ x y).val * z.2 (x * y)}

instance [Finite W] [Finite V] (ρ : W →* MulAut V)
    (β γ : W → W → ZMod p) (t : V) : Finite (Fibre ρ β γ t) := by
  unfold Fibre
  infer_instance

/-! ## Regular modules. The right translation action makes coefficients multiply
in the opposite order, as in L2p4 §1. -/

abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)

section Regular

variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}

noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))

noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)

noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))

structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0

structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)

section Orbit
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]

omit [Fintype W] in
/-- A stable subspace containing no nonzero invariant vector vanishes. -/
lemma orbit_detection (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u))
    (S : Submodule (ZMod p) U) (stable : ∀ x u, u ∈ S → T x u ∈ S)
    (detect : ∀ u ∈ S, (∀ x, T x u = u) → u = 0) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  let _ : MulAction W S := {
    smul := fun x u => ⟨T x u, stable x _ u.property⟩
    one_smul := fun u => Subtype.ext (unit u)
    mul_smul := fun x y u => Subtype.ext (prod x y u) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S hd (a := 0) (fun x => Subtype.ext (map_zero (T x)))
  exact hne (Subtype.ext (detect v v.property (fun x => congrArg Subtype.val (hv x))).symm)

lemma orbit_embedding (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Function.Injective E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => map_zero _
    add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [map_smul, hu x] }
  let r := Module.finrank (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := DFunLike.congr_fun hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := LinearMap.pi (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := congrArg π (prod t x u).symm
  refine ⟨r, E, LinearMap.ker_eq_bot.mp ?_, eq, ?_⟩
  · apply orbit_detection hW T unit prod
    · intro x u hu
      refine LinearMap.mem_ker.mpr (funext fun t => ?_)
      rw [eq, LinearMap.mem_ker.mp hu, Pi.zero_apply, Pi.zero_apply]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := congrFun (LinearMap.mem_ker.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact congrArg Subtype.val (b.injective (h'.trans (map_zero b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, funext fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]

noncomputable def translate (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma orbit_cokernel (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → translate p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (translate p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let T (x : W) := S.mapQ S (translate p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r 1 u = u from funext fun t => by
      change u (t * 1) = u t; rw [mul_one])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r (x * y) u =
      translate p r x (translate p r y u) from funext fun t => congrArg u (mul_assoc t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := orbit_embedding hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [LinearMap.comp_apply, ← map_zero E, hi.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩

lemma as_coeff (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (translate p r x u) t = E u (t * x)) :
    ∃ D : Coeff W p r h, ∀ u, conv D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (LinearMap.proj 1).comp E
  refine ⟨fun a => f.comp (LinearMap.single (ZMod p) (fun _ : W => Col p r) a),
    fun u => funext fun t => ?_⟩
  change (∑ a, f (Pi.single a ((translate p r t u) a))) = E u t
  rw [← map_sum, LinearMap.sum_single_apply]
  exact (he t u 1).trans (congrArg (E u) (one_mul _))

lemma additive_resolution (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, _⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl

end Orbit

/-- L2p4 §1: embed by the orbit of a retraction to fixed vectors and iterate twice
on the cokernels; every nonzero submodule of a finite `p`-group module has invariants. -/
lemma regular_resolution [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) (fun v => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, he]; rfl)
  let T (x : W) := MonoidHom.toAdditive (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change Additive.ofMul (ρ 1 u.toMul) = u
    rw [map_one]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change Additive.ofMul (ρ (x * y) u.toMul) = _
    rw [map_mul]; rfl
  obtain ⟨r, h, j, D, B, I, pair, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, eb, ?_,
    hi.comp Additive.ofMul.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => congrFun (map_add I (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x u t => heq x (Additive.ofMul u) t

variable {ι : V → W → Col p r}

lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t

lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]

noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s

lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]

noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) : Col p h := ∑ a, β a t • D a (u (a * t))

noncomputable def defect (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) (u : W → Col p r) (t : W) : Col p j :=
  ∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))

/-- Differentiate the twisted product in the ring of dual numbers.
The cocycle identity makes the difference from the translation-invariant
defect an ordinary `BD` product, hence zero. -/
lemma derivative (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    twist β B (conv D u) + conv B (twist β D u) = defect β D B u := by
  funext t
  have hz := congrFun (hc.zero (fun z => β (z * t⁻¹) t • u z)) t
  simp only [conv, map_sum, map_smul, ← mul_assoc, mul_inv_cancel_right, Pi.zero_apply] at hz
  change twist β B (conv D u) t + conv B (twist β D u) t = defect β D B u t
  unfold defect
  rw [← add_zero (∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))), ← hz]
  simp only [twist, conv, map_sum, map_smul, Finset.smul_sum, ← mul_assoc,
    ← Finset.sum_add_distrib, ← add_smul, hβ.2]

lemma defect_const (s : Col p r) :
    defect β D B (fun _ => s) = fun _ => obstruction β D B s := by
  ext t i
  simp only [defect, obstruction, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]

lemma potential_const (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) :
    conv B (potential β D s) = fun _ => obstruction β D B s := by
  have h := derivative hc hβ (fun _ => s)
  have hz : conv D (fun _ => s) = 0 := funext fun _ => hc.augD _
  have hz' : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, hz', zero_add, defect_const] at h
  exact h

noncomputable def clinear (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by funext t; simp only [conv, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext t
    simp only [conv, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

lemma defect_injective [Fact p.Prime] (hW : IsPGroup p W)
    (σ : LinearMap.range (obstruction β D B) →ₗ[ZMod p] Col p r)
    (hs : ∀ c, obstruction β D B (σ c) = c.val) :
    Function.Injective (fun u : W → LinearMap.range (obstruction β D B) =>
      defect β D B (fun x => σ (u x))) := by
  let U := LinearMap.range (obstruction β D B)
  let A : (W → U) →ₗ[ZMod p] (W → Col p j) := {
    toFun := fun u => defect β D B (fun x => σ (u x))
    map_add' := by
      intro u v
      funext t
      simp only [defect, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      funext t
      simp only [defect, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _ }
  let T (x : W) : (W → U) →ₗ[ZMod p] (W → U) := {
    toFun := fun u t => u (t * x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Function.Injective A
  apply LinearMap.ker_eq_bot.mp
  apply orbit_detection hW T (fun u => funext fun t => congrArg u (mul_one _))
    (fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm)
  · intro x u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have h := congrFun (LinearMap.mem_ker.mp hu) (t * x)
    change defect β D B (fun y => σ (u (y * x))) t = 0
    change defect β D B (fun y => σ (u y)) (t * x) = 0 at h
    simpa only [defect, mul_assoc] using h
  · intro u hu hfix
    have eq : u = fun _ => u 1 := by
      funext x
      have h : u (1 * x) = u 1 := congrFun (hfix x) 1
      rwa [one_mul] at h
    have ha := LinearMap.mem_ker.mp hu
    rw [eq] at ha ⊢
    change defect β D B (fun _ => σ (u 1)) = 0 at ha
    rw [defect_const, hs] at ha
    exact funext fun x => Subtype.ext (congrFun ha x)

/-- The differentiated map embeds a regular module on the obstruction
range into `ker B × range B`. At equality the embedding is onto, so every
constant in `range B` is the obstruction of a constant. -/
lemma derivative_bound (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ComplexPair D B) (hβ : ScalarClass β) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h →
      ∀ s, (fun _ : W => s) ∈ LinearMap.range (clinear B) →
        ∃ c, obstruction β D B c = s) := by
  have : Fact p.Prime := ⟨hp⟩
  let U := LinearMap.range (obstruction β D B)
  let F := clinear B
  let f := (obstruction β D B).rangeRestrict
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective
    (obstruction β D B).range_rangeRestrict
  have hs (c) : obstruction β D B (σ c) = c.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ c)
  let lift (u : W → U) := fun x => σ (u x)
  let pair (u : W → U) : LinearMap.ker F × LinearMap.range F :=
    (⟨conv D (lift u), hc.zero _⟩, ⟨conv B (twist β D (lift u)), _, rfl⟩)
  have de (u : W → U) :
      twist β B (pair u).1.val + (pair u).2.val = defect β D B (lift u) :=
    derivative hc hβ _
  have inj : Function.Injective pair := by
    intro u v e
    apply defect_injective hW σ hs
    change defect β D B (lift u) = defect β D B (lift v)
    rw [← de, ← de, e]
  have card1 : Nat.card (W → U) = (p ^ obsRank β D B) ^ Nat.card W := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rfl
  have card2 : Nat.card (LinearMap.ker F × LinearMap.range F) =
      (p ^ h) ^ Nat.card W := by
    rw [Nat.card_prod, mul_comm]
    conv_lhs => rhs; rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), ← pow_add, F.finrank_range_add_finrank_ker,
      ← Module.natCard_eq_pow_finrank (K := ZMod p)]
    simp only [Col, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  constructor
  · have bound := Nat.card_le_card_of_injective pair inj
    rw [card1, card2, Nat.pow_le_pow_iff_left Nat.card_pos.ne',
      Nat.pow_le_pow_iff_right hp.one_lt] at bound
    exact bound
  intro eq s hmem
  have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj, by rw [card1, card2, eq]⟩).2
  obtain ⟨u,hu⟩ := sur (0, ⟨_, hmem⟩)
  have h := de u
  rw [hu] at h
  change twist β B 0 + (fun _ => s) = defect β D B (lift u) at h
  have hz : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, zero_add] at h
  have eu : (fun _ : W => u 1) = u := by
    have fix (x : W) : (fun y => u (y * x)) = u := by
      apply defect_injective hW σ hs
      funext t
      change defect β D B (fun z => σ (u (z * x))) t = defect β D B (lift u) t
      rw [← h]
      simpa only [lift, defect, mul_assoc] using congrFun h.symm (t * x)
    funext x
    have e : u (1 * x) = u 1 := congrFun (fix x) 1
    simpa using e.symm
  rw [← eu] at h
  change (fun _ : W => s) = defect β D B (fun _ => σ (u 1)) at h
  rw [defect_const] at h
  exact ⟨_, congrFun h.symm 1⟩

variable {γ : W → W → ZMod p}

lemma affine_lift (R : Resolution ρ D B ι) (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (s d : Col p r) (hz : obstruction β D B s + obstruction γ D B d = 0)
    (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s t + potential γ D d t + b := by
  have he : conv B (fun t => potential β D s t + potential γ D d t + b) = 0 := by
    funext t
    have e1 := congrFun (potential_const R.toComplexPair hβ s) t
    have e2 := congrFun (potential_const R.toComplexPair hγ d) t
    simp only [conv] at e1 e2
    simp only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, e1, e2,
      hz, Pi.zero_apply]
  obtain ⟨u,hu⟩ := R.exactB _ he
  exact ⟨u, congrFun hu⟩

lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + potential γ D d t + b) :
    ∃ z : Fibre ρ β γ v, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s + γ t x • d - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s + γ t x • d - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t + conv D (fun z => γ z x • d) t -
          (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc]
      _ = 0 := by
        rw [potential_diff R.toComplexPair hβ, potential_diff R.toComplexPair hγ, hu, hu]
        abel
  choose g hg using fun x => (R.exactD _).mp (hker x)
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2, (hγ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.mul, R.equivariant, R.power, R.power, hl, hd, hg, hg, hg]
    have e1 : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    have e2 : γ t x • d + γ (t * x) y • d = γ x y • d + γ t (x * y) • d := by
      rw [← add_smul, ← add_smul, hγ.2]
    dsimp only [f]
    rw [mul_assoc, eq_sub_iff_add_eq.mpr e1, eq_sub_iff_add_eq.mpr e2]
    abel


lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Fibre ρ β γ v) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  have hzero (s : S) : obstruction β D B (a + s.val) + obstruction γ D B d = 0 := by
    rw [map_add, LinearMap.mem_ker.mp s.property, add_zero, ha]
  choose w hw using fun s : S => affine_lift R hβ hγ _ _ (hzero s)
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t =
      potential β D (a + x.1.val) t + potential γ D d t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X =>
    solution_of_lift R hβ hγ v d hd (a + x.1.val) x.2.1 (u x) (hu x)
  let F (x : X) : Fibre ρ β γ v × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact add_left_cancel hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard

lemma fibre_lower [Finite V] (hp : p.Prime) (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card V * p ^ h ≤ Nat.card (Fibre ρ β γ v) * p ^ obsRank β D B := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  let k := Module.finrank (ZMod p) (LinearMap.ker (obstruction β D B))
  have hle := lift_count R hβ hγ v d hd a ha
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    show p ^ r = p ^ obsRank β D B * p ^ k by rw [← pow_add, hn]] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos k)
  rw [mul_assoc (Nat.card (Fibre ρ β γ v)), mul_comm _ (p ^ k), mul_comm (Nat.card V)]
  exact hle

end Regular

/-- The homogeneous bound forces equality in the differentiated rank estimate.
The constant obstruction of each second character can then be cancelled. -/
lemma affine_count [Finite W] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1)
    (ρ : W →* MulAut V) {β γ : W → W → ZMod p} (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (h : Nat.card (Fibre ρ β γ 1) ≤ Nat.card V) (t : V) (ht : ∀ x, ρ x t = t) :
    Nat.card V ≤ Nat.card (Fibre ρ β γ t) := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, m, j, D, B, ι, R⟩ := regular_resolution hp hW hc he ρ
  obtain ⟨hupper,hlift⟩ := derivative_bound hp hW R.toComplexPair hβ
  have h1 (x) : ι 1 x = 0 := by
    have e := R.mul (1 : V) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := fibre_lower hp R hβ hγ 1 0 h1 0 (by simp)
  have eq : obsRank β D B = m := by
    apply le_antisymm hupper
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    exact Nat.le_of_mul_le_mul_left
      (hlow.trans (Nat.mul_le_mul_right _ h)) Nat.card_pos
  let d := ι t 1
  have hd (x) : ι t x = d := by
    have h := R.equivariant x t 1
    rw [ht, one_mul] at h
    exact h.symm
  obtain ⟨s,hs⟩ := hlift eq (obstruction γ D B d)
    ⟨potential γ D d, potential_const R.toComplexPair hγ d⟩
  have hh := fibre_lower hp R hβ hγ t d hd (-s) (by rw [map_neg, hs, neg_add_cancel])
  rw [eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hp.pos _)

lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs

structure Coordinates (J K : Subgroup P) (q : P →* W)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  zero : ∀ x ∈ J, coord x = 0
  unit : ∃ x ∈ K, coord x = 1
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)

/-- Coordinates for one character, normalized at a lift from the other line. -/
lemma coordinates [Finite P] [N.Normal] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hjk : J ⊔ K = N) (hi : J.relIndex N = p) :
    ∃ β coord, Coordinates J K (QuotientGroup.mk' N) β coord ∧ ScalarClass (p := p) β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := QuotientGroup.mk' J
  let A := N.map r
  have ha : Nat.card A = p := by
    have hr := relIndex_ker N r
    rw [show r.ker = J from QuotientGroup.ker_mk' _, hi] at hr
    exact hr.symm
  have an : A.Normal := Normal.map inferInstance r (QuotientGroup.mk'_surjective J)
  obtain ⟨z, hz, hzc, hzo⟩ := central_line hp (hP.to_quotient J) an
    (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ J) := by
    have hza : zpowers z = A := eq_of_le_of_card_ge (zpowers_le.mpr hz)
      (by rw [Nat.card_zpowers, hzo, ha])
    exact hza ▸ zpowers_le.mpr hzc
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (r.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  let u := E.toMonoidHom.comp f
  have hinv (g : P) (x : N) : u (MulAut.conjNormal g x) = u x := by
    apply congrArg E
    apply Subtype.ext
    change r (g * x.val * g⁻¹) = r x.val
    have hx : r x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]
  let q := QuotientGroup.mk' N
  have hmem (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose s hs using sur
  let t : P ⧸ N → P := fun x => if x = 1 then 1 else s x
  have ht (x) : q (t x) = x := by
    unfold t
    split
    · rename_i h; rw [map_one, h]
    · exact hs x
  have ht1 : t 1 = 1 := if_pos rfl
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (hmem _).mp (by rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x : P) := (u (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (u x).toAdd := by
    have h : n x = x := Subtype.ext (by
      change x.val * (t (q x.val))⁻¹ = x.val
      rw [(hmem _).mpr x.property, ht1, inv_one, mul_one])
    simp only [coord, h]
  have ht0 (x) : coord (t x) = 0 := by
    have h : n (t x) = 1 := Subtype.ext (by
      change t x * (t (q (t x)))⁻¹ = 1
      rw [ht, mul_inv_cancel])
    simp [coord, h]
  have fac (x y : P) : coord (x * y) = coord x + coord y + β (q x) (q y) := by
    have h : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, h, map_mul, hinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have zero (x) (hx : x ∈ J) : coord x = 0 := by
    have hxN := hjk.le (mem_sup_left hx)
    rw [hcoord ⟨x, hxN⟩, toAdd_eq_zero]
    change E _ = 1
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  refine ⟨β, coord, ⟨zero, ?_, fac⟩, sc⟩
  obtain ⟨⟨_,x,hx,rfl⟩, hx'⟩ := E.surjective (Multiplicative.ofAdd 1)
  have h1 : coord x = 1 := (hcoord ⟨x,hx⟩).trans (congrArg Multiplicative.toAdd hx')
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_sup_of_normal_left.mp (hjk.ge hx)
  rw [fac, zero _ hj, (hmem _).mpr (hjk.le (mem_sup_left hj)), (sc.1 _).1,
    zero_add, add_zero] at h1
  exact ⟨k,hk,h1⟩

/-- A crossed homomorphism into `L` fixing `H ≥ L` gives an automorphism. -/
lemma shift_of_cocycle [Finite P] [L.Normal] {H : Subgroup P} (lh : L ≤ H)
    (c : P → L) (hfix : ∀ x ∈ H, c x = 1)
    (hcent : ∀ x ∈ N, (c x).val ∈ center P)
    (hmul : ∀ x y, c (x * y) = c x * MulAut.conjNormal x (c y)) :
    ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c x).val * x := by
  let α : P →* P := {
    toFun := fun x => (c x).val * x
    map_one' := by simp [hfix _ H.one_mem]
    map_mul' := by
      intro x y
      rw [hmul, Subgroup.coe_mul, MulAut.conjNormal_apply]
      group }
  have fix (x) (hx : x ∈ H) : α x = x := by
    change (c x).val * x = x
    simp [hfix x hx]
  have inj : Function.Injective α := by
    intro x y e
    have he : x * y⁻¹ ∈ H := by
      change (c x).val * x = (c y).val * y at e
      exact lh (show x * y⁻¹ ∈ L from by
        have ht : x * y⁻¹ = (c x).val⁻¹ * (c y).val := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
          exact e
        rw [ht]
        exact L.mul_mem (L.inv_mem (c x).property) (c y).property)
    apply mul_inv_eq_one.mp
    rw [← fix _ he, map_mul, map_inv, e, mul_inv_cancel]
  let a : MulAut P := MulEquiv.ofBijective α
    ((Nat.bijective_iff_injective_and_card α).mpr ⟨inj, rfl⟩)
  have move (x) : a x * x⁻¹ = (c x).val := mul_inv_cancel_right _ _
  exact ⟨⟨a, fun x => (move x).symm ▸ (c x).property,
    fun x hx => (move x).symm ▸ hcent x hx, fix⟩, fun _ => rfl⟩

/-- Embed the family of affine fibres into the shifts by evaluating the
two characters on elements of `P`. The two unit lifts recover both scalars. -/
lemma fibre_bound [Finite P] [L.Normal] {H : Subgroup P} (hp : p.Prime)
    (he : IsElemAb p L) (lh : L ≤ H) (hj : H ≤ J) (hjk : J ⊔ K = N)
    (q : P →* W) (sur : Function.Surjective q) (hker : ∀ x ∈ N, q x = 1)
    (ρ : W →* MulAut L) (hρ : ∀ x, ρ (q x) = MulAut.conjNormal x)
    {β γ : W → W → ZMod p} {b g : P → ZMod p}
    (hb : Coordinates J K q β b) (hg : Coordinates K J q γ g)
    {T : Type} (t : T → L) (hi : Function.Injective t)
    (ht : ∀ u x, ρ x (t u) = t u) (hz : ∀ u x, x ∈ H → t u ^ (g x).val = 1) :
    Nat.card (Σ u, Fibre ρ β γ (t u)) ≤ Nat.card (shiftGroup N L H lh) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun a d => Subtype.ext (he.1 _ a.property _ d.property) }
  have exp (a : L) : a ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ a.property)
  have cent (a : L) (ha : ∀ x, ρ x a = a) : a.val ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have e := ha (q x)
    rw [hρ] at e
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)
  let D := Σ u, Fibre ρ β γ (t u)
  let c (w : D) (x : P) := w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val * w.2.val.2 (q x)
  have cn (w : D) (x) (hx : x ∈ N) :
      c w x = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val := by
    simp only [c, hker x hx, w.2.property.2.1, mul_one]
  have ex (w : D) : ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c w x).val * x := by
    apply shift_of_cocycle lh (c w)
    · intro x hx
      have h := hj hx
      rw [cn w x (hjk.le (mem_sup_left h)), hb.zero x h, ZMod.val_zero, pow_zero,
        one_mul, hz _ _ hx]
    · intro x hx
      rw [cn w x hx]
      apply cent
      intro y
      rw [map_mul, map_pow, map_pow, w.2.property.1, ht]
    · intro x y
      have hw := w.2.property.2.2 (q x) (q y)
      simp only [c, ← hρ, hb.factor, hg.factor, scalar_add (exp _), map_mul, map_pow,
        w.2.property.1, ht]
      calc
        _ = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val *
            (w.2.val.1 ^ (b y).val * t w.1 ^ (g y).val) *
            (w.2.val.1 ^ (β (q x) (q y)).val * t w.1 ^ (γ (q x) (q y)).val *
            w.2.val.2 (q x * q y)) := by ac_rfl
        _ = _ := by rw [← hw, mul_mul_mul_comm]
  choose a ha using ex
  apply Nat.card_le_card_of_injective a
  intro w v e
  have ec (x) : c w x = c v x := by
    apply Subtype.ext
    apply mul_right_cancel (b := x)
    rw [← ha, ← ha, e]
  obtain ⟨x,hx,ex⟩ := hg.unit
  obtain ⟨y,hy,ey⟩ := hb.unit
  have hxN := hjk.le (mem_sup_left hx)
  have hyN := hjk.le (mem_sup_right hy)
  have eu : w.1 = v.1 := by
    apply hi
    simpa only [cn w x hxN, cn v x hxN, hb.zero x hx, ex, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, one_mul] using ec x
  have es : w.2.val.1 = v.2.val.1 := by
    simpa only [cn w y hyN, cn v y hyN, hg.zero y hy, ey, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, mul_one] using ec y
  have ef : w.2.val.2 = v.2.val.2 := by
    funext z
    obtain ⟨r,rfl⟩ := sur z
    have h := ec r
    simp only [c, es, eu, mul_right_inj] at h
    exact h
  obtain ⟨u,w⟩ := w
  obtain ⟨u',v⟩ := v
  change u = u' at eu
  subst u'
  exact congrArg (Sigma.mk u) (Subtype.ext (Prod.ext es ef))

end Plane

/-- The two-character restriction space loses at most `h` dimensions:
`(ℓ - r + h) + 2r - h = ℓ + r`. -/
lemma plane_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hk : K.Normal) (hl : L.Normal)
    (he : IsElemAb p L) (hc : L ≤ centralizer (N : Set P))
    (hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hlj : L ≤ J) (hlk : L ≤ K)
    (h : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card L * sCard p P ≤ Nat.card (shiftGroup N L (J ⊓ K) (le_inf hlj hlk)) := by
  classical
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
  have hρ (x) : ρ (q x) = MulAut.conjNormal x := rfl
  obtain ⟨β,b,hb,hβ⟩ := coordinates hp hP hjk hij
  obtain ⟨γ,g,hg,hγ⟩ := coordinates hp hP ((sup_comm K J).trans hjk) hik
  have atOne : Nat.card (Fibre ρ β γ 1) ≤ Nat.card L := by
    have h1 := fibre_bound hp he hlj le_rfl hjk q sur hker ρ hρ hb hg
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1.trans h
  let T := {z : P // z ∈ center P ∧ z ^ p = 1}
  let : Fintype T := Fintype.ofFinite _
  let t : T → L := fun u => ⟨u.val, hs u.val u.property.1 u.property.2⟩
  have ht (u : T) (x) : ρ x (t u) = t u := by
    obtain ⟨x,rfl⟩ := sur x
    rw [hρ]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, mem_center_iff.mp (show (t u).val ∈ center P from u.property.1),
      mul_inv_cancel_right]
  have hlow (u : T) := affine_count hp (hP.to_quotient N)
    (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property))
    ρ hβ hγ atOne (t u) (ht u)
  refine le_trans ?_ (fibre_bound hp he (le_inf hlj hlk) inf_le_left hjk q sur hker ρ hρ hb hg
    t (fun _ _ e => Subtype.ext (congrArg (fun a : L => a.val) e)) ht
    (fun u x hx => by rw [hg.zero x hx.2, ZMod.val_zero, pow_zero]))
  rw [Nat.card_sigma]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hlow u))
  change Nat.card L * Nat.card T ≤ ∑ _u : T, Nat.card L
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := T),
    mul_comm]

/-- Extend any proper normal subgroup inside `N` to an invariant hyperplane. -/
lemma hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hlt : H < N) :
    ∃ J : Subgroup P, H ≤ J ∧ J.Normal ∧ J ≤ N ∧ J.relIndex N = p := by
  let s : Set (Subgroup P) := {J | H ≤ J ∧ J.Normal ∧ J < N}
  obtain ⟨J, ⟨hhj, hj, hjn⟩, hmax⟩ := s.toFinite.exists_maximal ⟨H, le_rfl, hh, hlt⟩
  obtain ⟨x, hjx, hxn, hx, hi, _, _⟩ := central_step hp hP hj hn hjn
  have heq : zpowers x ⊔ J = N := by
    by_contra hne
    exact hjx.not_ge (hmax ⟨hhj.trans hjx.le, hx, lt_of_le_of_ne hxn hne⟩ hjx.le)
  rw [heq] at hi
  exact ⟨J, hhj, hj, hjn.le, Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((card_index hjn.le).trans hi)⟩

/-- Realizers in `B` fixing `M ∩ K` can contribute at most `|M : M ∩ K|`
directions modulo `L = M ∩ B`, since adjoining them preserves elementary abelianness. -/
lemma realizer_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsMaximum p M) (hb : IsMaximum p B) (hr : R ≤ B)
    (hc : R ≤ centralizer (↑(M ⊓ K) : Set P)) :
    Nat.card R ≤ Nat.card ↥(M ⊓ B) * K.relIndex M := by
  have hea : IsElemAb p (R ⊔ (M ⊓ K)) := ea_join
    ⟨fun x hx y hy => hb.1.1 x (hr hx) y (hr hy), fun x hx => hb.1.2 x (hr hx)⟩
    ⟨fun x hx y hy => hm.1.1 x hx.1 y hy.1, fun x hx => hm.1.2 x hx.1⟩ hc
  have h := (size_le hp hP hea).trans hm.2.ge
  rw [card_join hc, ← card_inf_index M K] at h
  rw [← card_inf_index R (M ⊓ K)]
  exact Nat.mul_le_mul (card_le_of_le (show R ⊓ (M ⊓ K) ≤ M ⊓ B from
    fun _ hy => ⟨hy.2.1, hr hy.1⟩)) (Nat.le_of_mul_le_mul_left h Nat.card_pos)

lemma plane_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsNormalMax p M) (hb : IsNormalMax p B) (hn : N.Normal)
    (hj : J.Normal) (hk : K.Normal) (hmj : M ≤ J) (hbk : B ≤ K)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hc : M ⊓ B ≤ centralizer (N : Set P)) :
    sCard p P ≤ K.relIndex M := by
  have := hm.2
  have := hb.2
  let L := M ⊓ B
  have hbN : B ≤ N := hbk.trans (le_sup_right.trans hjk.le)
  have he : IsElemAb p L :=
    ⟨fun x hx y hy => hm.1.1.1 x hx.1 y hy.1, fun x hx => hm.1.1.2 x hx.1⟩
  have hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L := fun _ hz hz' =>
    ⟨max_contains hp hE.1 hm.1 hz' (center_le_centralizer _ hz),
      max_contains hp hE.1 hb.1 hz' (center_le_centralizer _ hz)⟩
  have hlj : L ≤ J := inf_le_left.trans hmj
  have hlk : L ≤ K := inf_le_right.trans hbk
  have hu : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L := by
    refine (shift_compare hp hE hb.1 hbN (shift_properties he hlj N)).trans
      (card_le_of_le ?_)
    intro x hx
    refine ⟨max_contains hp hE.1 hm.1 (hb.1.1.2 x hx.1) ?_, hx.1⟩
    intro m hmem
    exact (mul_inv_eq_iff_eq_mul.mp (show x * m * x⁻¹ = m from
      hx.2.2.2 _ (hmj hmem))).symm
  let D := shiftGroup N L (J ⊓ K) (le_inf hlj hlk)
  have hd : Shifts p N L (J ⊓ K) D := shift_properties he _ _
  have hlow := plane_obstruction hp hE.1 hn hj hk inferInstance he hc hs hjk hij hik hlj hlk hu
  have hfix : B ⊓ D.comap MulAut.conj ≤ centralizer (↑(M ⊓ K) : Set P) := by
    intro x hx m hmem
    exact (mul_inv_eq_iff_eq_mul.mp (show x * m * x⁻¹ = m from
      hd.fixK _ hx.2 m ⟨hmj hmem.1, hmem.2⟩)).symm
  exact Nat.le_of_mul_le_mul_left
    (hlow.trans ((shift_compare hp hE hb.1 hbN hd).trans
      (realizer_bound hp hE.1 hm.1 hb.1 inf_le_left hfix))) Nat.card_pos

end Unique30

open Unique30
variable {p : ℕ} {P : Type} [Group P]

theorem normal_max_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (h : p < sCard p P ∨ M < centralizer (M : Set P)) : B = M := by
  have := hM.2
  have := hB.2
  by_contra hne
  have hbm : ¬ B ≤ M := fun hle =>
    hne (eq_of_le_of_card_ge hle (hM.1.2.trans hB.1.2.symm).le)
  have hmb : ¬ M ≤ B := fun hle =>
    hne (eq_of_le_of_card_ge hle (hB.1.2.trans hM.1.2.symm).le).symm
  have hc : M ⊓ B ≤ centralizer (↑(M ⊔ B) : Set P) := by
    apply le_centralizer_iff.mpr
    exact sup_le (fun _ hx _ hy => hM.1.1.1 _ hy.1 _ hx)
      (fun _ hx _ hy => hB.1.1.1 _ hy.2 _ hx)
  rcases h with hr | hC
  · have hn : (M ⊔ B).Normal := inferInstance
    obtain ⟨J, hmj, hj, hjn, hij⟩ := hyperplane hp hE.1 hn hM.2
      ⟨le_sup_left, fun h => hbm (le_sup_right.trans h)⟩
    obtain ⟨K, hbk, hk, hkn, hik⟩ := hyperplane hp hE.1 hn hB.2
      ⟨le_sup_right, fun h => hmb (le_sup_left.trans h)⟩
    have heq := le_antisymm (sup_le hjn hkn) (sup_le_sup hmj hbk)
    have bound := plane_compare hp hE hM hB hn hj hk hmj hbk heq hij hik hc
    exact hr.not_ge (bound.trans ((relIndex_le_of_le_right le_sup_left
      (idx_pos K (M ⊔ B)).ne').trans hik.le))
  · -- Enlarge MB to C_P(M) B. Both independent characters now kill M.
    let C := centralizer (M : Set P)
    let N := C ⊔ B
    have hn : N.Normal := inferInstance
    have hbc : B ⊓ C ≤ M := fun x hx =>
      max_contains hp hE.1 hM.1 (hB.1.1.2 x hx.1) hx.2
    have hcN : C < N := ⟨le_sup_left, fun h => hbm
      (le_trans (le_inf le_rfl (le_sup_right.trans h)) hbc)⟩
    have hmbN : M ⊔ B < N := by
      refine ⟨sup_le_sup_right hC.le _, fun h => hC.not_ge ?_⟩
      intro x hx
      obtain ⟨m,hm,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (h (mem_sup_left hx))
      have hbC : b ∈ C := by simpa using C.mul_mem (C.inv_mem (hC.le hm)) hx
      exact M.mul_mem hm (hbc ⟨hb, hbC⟩)
    obtain ⟨J, hcj, hj, hjn, hij⟩ := hyperplane hp hE.1 hn inferInstance hcN
    obtain ⟨K, hmk, hk, hkn, hik⟩ := hyperplane hp hE.1 hn inferInstance hmbN
    have hbk : B ≤ K := le_sup_right.trans hmk
    have heq := le_antisymm (sup_le hjn hkn) (sup_le_sup hcj hbk)
    have hc' : M ⊓ B ≤ centralizer (N : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (centralizer_le inf_le_left) (le_sup_right.trans (le_centralizer_iff.mp hc))
    have bound := plane_compare hp hE hM hB hn hj hk (hC.le.trans hcj) hbk heq hij hik hc'
    rw [relIndex_eq_one.mpr (show M ≤ K from le_sup_left.trans hmk)] at bound
    exact (s_gt_one hp hE).not_ge bound

end PG
end MO27861Skel
