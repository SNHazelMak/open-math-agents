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

namespace BG

open scoped commutatorElement

variable {p : ℕ} {P : Type} [Group P]

private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)

private lemma qInv_attained [Finite P] (hp : p.Prime) :
    ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P := by
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨H, hH⟩ := Nat.sSup_mem hs (rankSet_bddAbove hp)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c})
    ⟨maxCost p H, H, hH, rfl⟩

variable {N L K M B R J : Subgroup P}

abbrev inn (H : Subgroup P) := H.map (MulAut.conj : P →* MulAut P)

/-- The subgroups `L = Z(N)[p]`, `K = L [P,N] N^p` from §2, with the
normal generation criterion for the quotient `N/K`. -/
structure Layers (p : ℕ) (N L K : Subgroup P) : Prop where
  soc : ∀ z, z ∈ L ↔ z ∈ N ∧ z ∈ centralizer (N : Set P) ∧ z ^ p = 1
  base : K = L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}
  ln : L.Normal
  kn : K.Normal
  lk : L ≤ K
  knle : K ≤ N
  generate : ∀ H : Subgroup P, H.Normal → L ≤ H → H ⊔ K = N → H = N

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

lemma shift_normal (hn : N.Characteristic) (hl : L.Characteristic) (hk : K.Characteristic)
    (lk : L ≤ K) : (shiftGroup N L K lk).Normal := by
  constructor
  intro a ha f
  have he (x : P) : (f * a * f⁻¹) x * x⁻¹ = f (a (f⁻¹ x) * (f⁻¹ x)⁻¹) := by
    rw [MulAut.mul_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]
  constructor
  · intro x
    rw [he]
    exact characteristic_iff_le_comap.mp hl f (ha.1 _)
  constructor
  · intro x hx
    rw [he]
    exact characteristic_iff_le_comap.mp (show (center P).Characteristic from inferInstance) f
      (ha.2.1 _ (characteristic_iff_le_comap.mp hn f⁻¹ hx))
  · intro x hx
    have hfx : f⁻¹ x ∈ K := characteristic_iff_le_comap.mp hk f⁻¹ hx
    rw [MulAut.mul_apply, MulAut.mul_apply, ha.2.2 _ hfx, MulAut.apply_inv_self]

lemma socle_elem (b : Layers p N L K) : IsElemAb p L :=
  ⟨fun _ hx _ hy => ((b.soc _).mp hy).2.1 _ ((b.soc _).mp hx).1,
    fun _ hx => ((b.soc _).mp hx).2.2⟩

lemma socle_char (b : Layers p N L K) (hn : N.Characteristic) : L.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx
  obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
  exact (b.soc _).mpr ⟨characteristic_iff_le_comap.mp hn a hxN,
    characteristic_iff_le_comap.mp (show (centralizer (N : Set P)).Characteristic from
      inferInstance) a hxC, by rw [← map_pow, hxp, map_one]⟩

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

-- The prime quotient argument used in NilReduction in Skeleton.lean.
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

/-- Fixed character on a normal section, for either the inner or the full action. -/
lemma invariant_section [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {G : Type} [Group G] [Finite G] (hg : IsPGroup p G) (ρ : G →* MulAut P)
    {H : Subgroup P} [H.Normal] (hlt : H < N)
    (hs : ∀ g : G, ∀ x ∈ H, ρ g x ∈ H) (hn : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) :
    ∃ J : Subgroup P, H ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧
      (∀ g : G, ∀ x ∈ N, ρ g x * x⁻¹ ∈ J) ∧ ∀ x ∈ N, x ^ p ∈ J := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  let T := H.subgroupOf N
  have ht : T ≠ ⊤ := fun h => hlt.not_ge fun x hx =>
    show (⟨x,hx⟩ : N) ∈ T from h.ge (mem_top _)
  have : Nontrivial (N ⧸ T) := not_subsingleton_iff_nontrivial.mp
    (fun e => ht (QuotientGroup.subgroup_eq_top_of_subsingleton T e))
  obtain ⟨u,hu⟩ := primeQuotient ((hP.to_subgroup N).to_quotient T) hc
  let D : Subgroup (N →* Cp p) :=
    { carrier := {f | T ≤ f.ker}
      one_mem' := fun _ _ => rfl
      mul_mem' := by
        intro f k hf hk x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.mul_apply,
          MonoidHom.mem_ker.mp (hf hx), MonoidHom.mem_ker.mp (hk hx), one_mul])
      inv_mem' := by
        intro f hf x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.inv_apply,
          MonoidHom.mem_ker.mp (hf hx), inv_one]) }
  let f := u.comp (QuotientGroup.mk' T)
  have hf : f ∈ D := by
    intro x hx
    change u (QuotientGroup.mk' T x) = 1
    rw [show QuotientGroup.mk' T x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  have : Nontrivial D := by
    obtain ⟨z,hz⟩ := exists_ne (1 : Cp p)
    obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective T)) z
    exact ⟨⟨f,hf⟩,1,fun h => hz (hx.symm.trans (DFunLike.congr_fun
      (show f = 1 from congrArg Subtype.val h) x))⟩
  have : Finite (N →* Cp p) := Finite.of_injective
    (fun k : N →* Cp p => (k : N → Cp p)) DFunLike.coe_injective
  have hd : IsPGroup p D := by
    intro k
    refine ⟨1, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change (k.val ^ p ^ 1) x = 1
    rw [pow_one, MonoidHom.pow_apply]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
  obtain ⟨i, hi, hd'⟩ := hd.nontrivial_iff_card.mp inferInstance
  let act (g : G) : N →* N :=
    { toFun x := ⟨ρ g x, hn g x x.property⟩
      map_one' := Subtype.ext (map_one (ρ g))
      map_mul' x y := Subtype.ext (map_mul (ρ g) (x : P) (y : P)) }
  let _ : MulAction G D :=
    { smul g k := ⟨k.val.comp (act g⁻¹), fun x hx => k.property (hs g⁻¹ x hx)⟩
      one_smul k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (1 : G)⁻¹ x) = k.val x
        apply congrArg k.val
        apply Subtype.ext
        change ρ (1 : G)⁻¹ x = x
        rw [inv_one, map_one, MulAut.one_apply]
      mul_smul g j k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (g*j)⁻¹ x) = k.val (act j⁻¹ (act g⁻¹ x))
        apply congrArg k.val
        apply Subtype.ext
        change ρ (g*j)⁻¹ x = ρ j⁻¹ (ρ g⁻¹ x)
        rw [mul_inv_rev, map_mul, MulAut.mul_apply] }
  obtain ⟨k,hk,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (hd'.symm ▸ dvd_pow_self _ hi.ne') (a := 1) (fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl))
  have htop : k.val.range = ⊤ := by
    obtain ⟨x,hx⟩ : ∃ x, k.val x ≠ 1 := by
      by_contra! h
      exact hne (Subtype.ext (MonoidHom.ext fun x => (h x).symm))
    exact eq_top_iff.mpr fun y _ => zpowers_le.mpr (show k.val x ∈ k.val.range from
      ⟨x,rfl⟩) (mem_zpowers_of_prime_card hc hx)
  let J := k.val.ker.map N.subtype
  refine ⟨J, fun x hx => ⟨⟨x,hlt.le hx⟩, k.property hx, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · change (J.comap N.subtype).index = p
    rw [show J.comap N.subtype = k.val.ker from
      comap_map_eq_self_of_injective N.subtype_injective _, index_ker, htop, card_top, hc]
  · intro g x hx
    let y : N := ⟨x,hx⟩
    have hy : k.val (act (g⁻¹)⁻¹ y) = k.val y :=
      DFunLike.congr_fun (congrArg Subtype.val (hk g⁻¹)) y
    rw [inv_inv] at hy
    refine ⟨act g y * y⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_mul, map_inv, hy, mul_inv_cancel]
  · intro x hx
    refine ⟨(⟨x,hx⟩ : N) ^ p, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)

/-- §2, a nontrivial `N/H` has a nonzero `P`-invariant character
to the group of order `p`, hence cannot be generated by commutators
with `P` and `p`th powers alone. -/
lemma normal_generation [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hle : H ≤ N)
    (h : N ≤ H ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}) : H = N := by
  by_contra he
  obtain ⟨J,hj,hjn,hi,hc,hpow⟩ := invariant_section hp hP hP MulAut.conj
    (lt_of_le_of_ne hle he) (fun g x hx => hh.conj_mem x hx g) (fun g x hx => hn.conj_mem x hx g)
  have hnj : N ≤ J := by
    refine h.trans (sup_le (sup_le hj (commutator_le.mpr ?_)) ((closure_le _).mpr ?_))
    · exact fun g _ x hx => hc g x hx
    · rintro _ ⟨x,hx,rfl⟩
      exact hpow x hx
  exact hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr hnj))

lemma layers_exist [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : N.Normal) :
    ∃ L K, Layers p N L K ∧ (N.Characteristic → K.Characteristic) := by
  let C := centralizer (N : Set P)
  let L : Subgroup P :=
    { carrier := {z | z ∈ N ∧ z ∈ C ∧ z ^ p = 1}
      one_mem' := by simp
      mul_mem' := by
        rintro x y ⟨hx, cx, px⟩ ⟨hy, cy, py⟩
        refine ⟨N.mul_mem hx hy, C.mul_mem cx cy, ?_⟩
        rw [(show Commute x y from cy x hx).mul_pow, px, py, one_mul]
      inv_mem' := by
        rintro x ⟨hx, cx, px⟩
        exact ⟨N.inv_mem hx, C.inv_mem cx, by rw [inv_pow, px, inv_one]⟩ }
  let W := closure {z | ∃ x ∈ N, x ^ p = z}
  let K := L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ W
  have hl : L.Normal := by
    constructor
    intro x hx g
    refine ⟨hn.conj_mem _ hx.1 g, (show C.Normal from inferInstance).conj_mem _ hx.2.1 g, ?_⟩
    change (MulAut.conj g x) ^ p = 1
    rw [← map_pow, hx.2.2, map_one]
  have hw (a : MulAut P) (ha : ∀ x ∈ N, a x ∈ N) : W ≤ W.comap a.toMonoidHom := by
    apply (closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨a x, ha x hx, (map_pow a x p).symm⟩
  have hW : W.Normal := by
    constructor
    exact fun _ hx g => hw (MulAut.conj g) (fun x h => hn.conj_mem x h g) hx
  have hkn : K ≤ N := by
    refine sup_le (sup_le (fun _ hx => hx.1) (commutator_le_right _ _)) ((closure_le _).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact N.pow_mem hx p
  have b : Layers p N L K := by
    refine ⟨fun _ => Iff.rfl, rfl, hl, inferInstance, le_sup_left.trans le_sup_left, hkn, ?_⟩
    intro H hh hlh he
    apply normal_generation hp hP hn hh (le_sup_left.trans he.le)
    exact he.ge.trans (sup_le (le_sup_left.trans le_sup_left)
      (sup_le_sup_right (sup_le_sup_right hlh _) _))
  refine ⟨L, K, b, ?_⟩
  intro hc
  have := socle_char b hc
  have : W.Characteristic := characteristic_iff_le_comap.mpr
    (fun a => hw a (fun _ hx => characteristic_iff_le_comap.mp hc a hx))
  exact inferInstance

lemma size_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (ha : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le (show k ≤ eaRank p P from
    le_csSup (rankSet_bddAbove hp) ⟨M, ha, hk⟩)

lemma auto_max [Finite P] (hp : p.Prime) (hE : Edge p P)
    {D : Subgroup (MulAut P)} (hd : IsElemAb p D) (hm : IsMaximum p M)
    (h : Nat.card M ≤ Nat.card D) : IsMaximum p D := by
  refine ⟨hd, le_antisymm (size_le hp hE.2.1 hd) ?_⟩
  rwa [hE.2.2.2, ← hm.2]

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

lemma layer_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (hm : IsMaximum p M) (hmn : M ≤ N) : L ≤ M := by
  intro z hz
  obtain ⟨_, hc, he⟩ := (b.soc z).mp hz
  exact max_contains hp hP hm he (centralizer_le hmn hc)

lemma pow_index [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (K M : Subgroup P) :
    p ^ Nat.log p (K.relIndex M) = K.relIndex M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ relIndex_dvd_card K M)
  rw [hi, Nat.log_pow hp.one_lt]

lemma prime_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (h : ¬ M ≤ K) :
    p ≤ K.relIndex M := by
  have he := pow_index hp hP K M
  have hi : 1 ≤ Nat.log p (K.relIndex M) := Nat.one_le_iff_ne_zero.mpr fun hz =>
    h (relIndex_eq_one.mp (by rw [hz, pow_zero] at he; exact he.symm))
  exact (show p = p ^ 1 from (pow_one _).symm).le.trans
    ((pow_le_pow_right₀ hp.one_lt.le hi).trans he.le)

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

/- The regular resolution, two-character count and first-order derivative
argument are adapted from Unique30 in normal_max_unique_a1. Here we also
retain the constants in the last image, and use the reverse implication
of bijectivity of the differentiated pair to handle a lifted factor set. -/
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
  constantsB : ∀ c, ∃ v, conv B v = fun _ => c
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

omit [Fintype W] in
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
      ComplexPair D B ∧ (∀ c, ∃ v, conv B v = fun _ => c) ∧ (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, hgc⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro c
    obtain ⟨v,hv⟩ := hgc c
    exact ⟨v,(hb v).trans hv⟩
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
  obtain ⟨r, h, j, D, B, I, pair, cb, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, cb, eb, ?_,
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
        ∃ c, obstruction β D B c = s) ∧
      (obsRank β D B = h → ∀ b, conv B b = 0 →
        twist β B b ∈ LinearMap.range (clinear B) → b = 0) := by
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
  constructor
  rotate_left
  · intro eq b hb hm
    have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
      ⟨inj, by rw [card1, card2, eq]⟩).2
    obtain ⟨u,hu⟩ := sur (⟨b,hb⟩,⟨_,(LinearMap.range F).neg_mem hm⟩)
    have h := de u
    rw [hu] at h
    change twist β B b + -twist β B b = defect β D B (lift u) at h
    rw [add_neg_cancel] at h
    have eu : u = 0 := by
      apply defect_injective hW σ hs
      change defect β D B (lift u) = _
      rw [← h]
      funext t
      simp [defect]
    have e := congrArg (fun z : LinearMap.ker F × LinearMap.range F => z.1.val) hu
    change conv D (lift u) = b at e
    rw [← e,eu]
    ext; simp [conv,lift]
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
  obtain ⟨hupper,hlift,_⟩ := derivative_bound hp hW R.toComplexPair hβ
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
    (hb : Coordinates J K q β b) (hg : ∀ x y, g (x*y) = g x + g y + γ (q x) (q y))
    {T : Type} (t : T → L) (hi : Function.Injective t)
    (sep : Coordinates K J q γ g ∨ ∀ u, t u = 1)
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
      simp only [c, ← hρ, hb.factor, hg, scalar_add (exp _), map_mul, map_pow,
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
  obtain ⟨y,hy,ey⟩ := hb.unit
  have hyN := hjk.le (mem_sup_right hy)
  have eu : w.1 = v.1 := by
    apply hi
    rcases sep with hs|hs
    · obtain ⟨x,hx,ex⟩ := hs.unit
      have hxN := hjk.le (mem_sup_left hx)
      simpa only [cn w x hxN, cn v x hxN, hb.zero x hx, ex, ZMod.val_zero, ZMod.val_one,
        pow_zero, pow_one, one_mul] using ec x
    · rw [hs,hs]
  have es : w.2.val.1 = v.2.val.1 := by
    simpa only [cn w y hyN, cn v y hyN, eu, ey, ZMod.val_one, pow_one, mul_left_inj]
      using ec y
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


section Modules
variable {F : Type} [CommGroup F]

lemma retractEA (hp : p.Prime) (he : ∀ x : F, x ^ p = 1) (A : Subgroup F) :
    ∃ f : F →* A, ∀ a : A, f a = a := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive F) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (he x.toMul))
  let _ : Module (ZMod p) (Additive A) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul
      (show x.toMul ^ p = 1 from Subtype.ext (he _)))
  let i : Additive A →ₗ[ZMod p] Additive F := A.subtype.toAdditive.toZModLinearMap p
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective i
    (LinearMap.ker_eq_bot.mpr (fun x y h =>
      congrArg Additive.ofMul (show x.toMul = y.toMul from Subtype.ext h)))
  exact ⟨MonoidHom.toAdditive.symm r.toAddMonoidHom, fun a =>
    LinearMap.congr_fun hr (Additive.ofMul a)⟩

end Modules
lemma shift_saturation [Finite P] [N.Normal] [L.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (he : IsElemAb p L) (hlj : L ≤ J) (hjn : J ≤ N)
    (ρ : (P ⧸ N) →* MulAut L) (hρ : ∀ x, ρ (QuotientGroup.mk' N x) = MulAut.conjNormal x)
    {β : (P ⧸ N) → (P ⧸ N) → ZMod p} {b : P → ZMod p}
    (hb : Coordinates J N (QuotientGroup.mk' N) β b) (hβ : ScalarClass β)
    [Fintype (P ⧸ N)] {r h j : ℕ} {D : Coeff (P ⧸ N) p r h} {B : Coeff (P ⧸ N) p h j}
    {ι : L → (P ⧸ N) → Col p r} (res : Resolution ρ D B ι)
    (hu : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card (shiftGroup N L J hlj) = Nat.card L ∧ obsRank β D B = h := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have hbnd : Nat.card (Fibre ρ β β 1) ≤ Nat.card (shiftGroup N L J hlj) := by
    have h1 := fibre_bound hp he hlj le_rfl (sup_eq_right.mpr hjn) q
      (QuotientGroup.mk'_surjective N) hker ρ hρ hb hb.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1
  have h1 (x) : ι 1 x = 0 := by
    have e := res.mul (1 : L) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := (fibre_lower hp res hβ hβ 1 0 h1 0 (by simp)).trans
    (Nat.mul_le_mul_right _ hbnd)
  have ub := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).1
  have eq : obsRank β D B = h := le_antisymm ub ((Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_mul_le_mul_left (hlow.trans (Nat.mul_le_mul_right _ hu)) Nat.card_pos))
  rw [eq] at hlow
  exact ⟨le_antisymm hu (Nat.le_of_mul_le_mul_right hlow (pow_pos hp.pos _)),eq⟩

/-- Contract the lifted factor set. Subtracting the scalar coordinate
allows the lift to descend, and evaluating at one gives its primitive. -/
lemma contracted [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
    {ρ : W →* MulAut V} {ι : V → W → Col p r} (res : Resolution ρ D B ι)
    (q : P →* W) (sur : Function.Surjective q)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hz : ∀ x, conv B (f x) = 0) (b : Col p h)
    (hk : ∀ x, q x = 1 → ∀ t, f x t = c x • b) :
    twist β B (fun _ => b) ∈ LinearMap.range (clinear B) := by
  have sur' := sur
  choose s hs using sur
  let v (t : W) := f (s t) 1 - c (s t) • b
  have hv (x : P) : v (q x) = f x 1 - c x • b := by
    let n := x * (s (q x))⁻¹
    have hn : q n = 1 := by simp [n,hs]
    have e : x = n * s (q x) := by simp [n]
    have e1 := hf n (s (q x)) 1
    have e2 := hc.factor n (s (q x))
    rw [← e,hk n hn,hn,mul_one] at e1
    rw [← e,hn,(hβ.1 _).1,add_zero] at e2
    unfold v
    rw [e1,e2,add_smul]
    abel
  have step (x : P) (a : W) :
      β a (q x) • b = f x a - c x • b - (v (a * q x) - v a) := by
    have e := hv (s a * x)
    rw [map_mul,hs,hf,hs,one_mul,hc.factor,hs,add_smul,add_smul] at e
    rw [e]
    unfold v
    abel
  obtain ⟨w,hw⟩ := res.constantsB (conv B v 1)
  refine ⟨w-v,?_⟩
  rw [map_sub]
  change conv B w - conv B v = _
  rw [hw]
  funext t
  obtain ⟨x,rfl⟩ := sur' t
  have e := congrFun (hz x) 1
  simp only [conv,mul_one,Pi.zero_apply] at e
  simp only [twist, ← map_smul,step,map_sub,Finset.sum_sub_distrib,e,res.augB,
    conv,mul_one,Pi.sub_apply]
  abel

/-- An elementary overgroup lets the inclusion of `J` in a regular module
extend to a crossed map on `P` by evaluating along a transversal. -/
lemma induced_cocycle [N.Normal] [J.Normal] (hp : p.Prime) (hn : IsElemAb p N)
    (hjn : J ≤ N) {r : ℕ} (q : P →* W) (sur : Function.Surjective q)
    (hk : ∀ x, q x = 1 ↔ x ∈ N) (ι : J → W → Col p r)
    (hm : ∀ x y t, ι (x*y) t = ι x t + ι y t)
    (he : ∀ x (a : J) t, ι (MulAut.conjNormal x a) t = ι a (t * q x)) :
    ∃ F : P → W → Col p r, (∀ x y t, F (x*y) t = F x t + F y (t*q x)) ∧
      ∀ a : J, F a = ι a := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hn.1 _ a.property _ b.property) }
  obtain ⟨π,hπ⟩ := retractEA hp (fun x : N => Subtype.ext
    (show (x : P) ^ p = 1 from hn.2 x x.property)) (J.subgroupOf N)
  let proj (a : N) : J := ⟨(π a).val.val,(π a).property⟩
  have hproj (a b : N) : proj (a*b) = proj a * proj b := by
    apply Subtype.ext
    change (π (a*b)).val.val = _
    rw [map_mul]; rfl
  choose s hs using sur
  let n (x : P) (t : W) : N := ⟨s t * x * (s (t*q x))⁻¹,
    (hk _).mp (by simp only [map_mul,map_inv,hs,mul_inv_cancel])⟩
  refine ⟨fun x t => ι (proj (n x t)) 1,?_,?_⟩
  · intro x y t
    have h : n (x*y) t = n x t * n y (t*q x) := by
      apply Subtype.ext
      simp only [n,map_mul,Subgroup.coe_mul,mul_assoc]
      group
    dsimp only
    rw [h,hproj,hm]
  intro a
  funext t
  have eq : proj (n a t) = MulAut.conjNormal (s t) a := by
    let j := MulAut.conjNormal (s t) a
    let u : J.subgroupOf N := ⟨⟨j.val,hjn j.property⟩,j.property⟩
    have hn : n a t = u.val := Subtype.ext (by
      change s t * a.val * (s (t*q a))⁻¹ = s t * a.val * (s t)⁻¹
      rw [(hk _).mpr (hjn a.property),mul_one])
    apply Subtype.ext
    change (π (n a t)).val.val = _
    rw [hn,hπ]
  dsimp only
  rw [eq,he,hs,one_mul]

lemma restricted_scalar [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [J.Normal] (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (q : P →* W) (sur : Function.Surjective q) (hk : ∀ x, q x = 1 ↔ x ∈ N)
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    {h : ℕ} (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hj : ∀ x ∈ J, ∀ t, f x t = 0) (e : P) (hen : e ∈ N) (heu : c e = 1) :
    ∀ x, q x = 1 → ∀ t, f x t = c x • f e 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have qe := (hk e).mpr hen
  have con (t : W) : f e t = f e 1 := by
    obtain ⟨g,rfl⟩ := sur t
    have h := commutator_le.mp hz g (mem_top _) e hen
    have eq := hf ⁅g,e⁆ (e*g) 1
    rw [show ⁅g,e⁆ * (e*g) = g*e by rw [commutatorElement_def]; group,
      hj _ h, (hk _).mpr (hjn h), mul_one, zero_add, hf, hf, qe, one_mul, one_mul,
      add_comm (f e 1)] at eq
    exact add_left_cancel eq
  have hej : e ∉ J := fun h => one_ne_zero (heu.symm.trans (hc.zero e h))
  have join : zpowers e ⊔ J = N := by
    apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hen) hjn)
    rw [← card_index hjn,hi,← card_index (show J ≤ zpowers e ⊔ J from le_sup_right)]
    exact Nat.mul_le_mul_left _ (prime_step hp hP
      (fun h => hej (h (mem_sup_left (mem_zpowers e)))))
  intro x hx t
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (join.ge ((hk x).mp hx))
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hw
  have en (n : ℕ) : f (e^n) t = c (e^n) • f e 1 := by
    induction n with
    | zero => rw [pow_zero,hj _ J.one_mem,hc.zero _ J.one_mem,zero_smul]
    | succ n ih =>
      rw [pow_succ,hf,ih,con (t*q (e^n)),hc.factor,qe,(hβ.1 _).2,add_zero,heu,
        add_smul,one_smul]
  rw [hf,hj _ hy,add_zero,hc.factor,hc.zero _ hy,(hk _).mpr (hjn hy),
    (hβ.1 _).2,add_zero,add_zero,en]

set_option maxHeartbeats 1000000 in
lemma strict_shift [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hn' : IsElemAb p N) (he : IsElemAb p J)
    (hc : J ≤ centralizer (N : Set P)) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J) :
    Nat.card J < Nat.card (shiftGroup N J J le_rfl) := by
  classical
  by_contra! hu
  let : Fintype (P ⧸ N) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hk (x) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := J)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := J)) le
  obtain ⟨β,c,hc',hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
  obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
    (fun x y : J => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : J => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
  have eq := (shift_saturation hp hP he le_rfl hjn ρ (fun _ => rfl) hc' hβ res hu).2
  obtain ⟨F,hF,hJ⟩ := induced_cocycle hp hn' hjn q sur hk ι res.mul
    (fun x => res.equivariant (q x))
  let f (x : P) := conv D (F x)
  have hf (x y : P) (t) : f (x*y) t = f x t + f y (t*q x) := by
    simp only [f,conv,hF,map_add,Finset.sum_add_distrib,mul_assoc]
  have hzero (x : P) (hx : x ∈ J) (t) : f x t = 0 := by
    unfold f
    rw [hJ ⟨x,hx⟩]
    exact res.vanish _ _
  obtain ⟨e,hen,heu⟩ := hc'.unit
  have heq := restricted_scalar hp hP hjn hi hz q sur hk hc' hβ f hf hzero e hen heu
  have he1 : f e = fun _ => f e 1 := funext fun t => by
    simpa only [heu,one_smul] using heq e ((hk _).mpr hen) t
  have hmem := contracted res q sur hc' hβ f hf (fun x => res.zero (F x)) (f e 1) heq
  rw [← he1] at hmem
  have he0 := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).2.2
    eq (f e) (res.zero _) hmem
  obtain ⟨a,ha⟩ := (res.exactD (F e)).mp he0
  have ea : F a = F e := (hJ a).trans ha
  let z := e * (a : P)⁻¹
  have zn : z ∈ N := N.mul_mem hen (N.inv_mem (hjn a.property))
  have f1 (t) : F 1 t = 0 := by
    have h := hF 1 1 t
    rw [one_mul,map_one,mul_one] at h
    exact add_eq_left.mp h.symm
  have zf (t) : F z t = 0 := by
    have h := hF (a : P) (a : P)⁻¹ t
    rw [mul_inv_cancel,f1,(hk _).mpr (hjn a.property),mul_one,ea] at h
    unfold z
    rw [hF,(hk _).mpr hen,mul_one]
    exact h.symm
  have zc : z ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    have mem := commutator_le.mp hz g (mem_top _) z zn
    have zero : F ⁅g,z⁆ = F 1 := by
      funext t
      have h := hF ⁅g,z⁆ (z*g) t
      rw [show ⁅g,z⁆ * (z*g) = g*z by rw [commutatorElement_def]; group,
        (hk _).mpr (hjn mem),mul_one,hF g z,hF z g,(hk _).mpr zn,mul_one,zf,zf,
        add_zero,zero_add] at h
      rw [f1]
      exact add_eq_right.mp h.symm
    have hz' : (⟨⁅g,z⁆,mem⟩ : J) = 1 := res.inj
      ((hJ _).symm.trans (zero.trans (hJ 1)))
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hz')
  have ez := J.mul_mem (hs z zc (hn'.2 z zn)) a.property
  rw [show z * (a : P) = e by simp [z]] at ez
  exact one_ne_zero (heu.symm.trans (hc'.zero _ ez))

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
    have h1 := fibre_bound hp he hlj le_rfl hjk q sur hker ρ hρ hb hg.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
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
  refine le_trans ?_ (fibre_bound hp he (le_inf hlj hlk) inf_le_left hjk q sur hker ρ hρ hb hg.factor
    t (fun _ _ e => Subtype.ext (congrArg (fun a : L => a.val) e)) (Or.inl hg) ht
    (fun u x hx => by rw [hg.zero x hx.2, ZMod.val_zero, pow_zero]))
  rw [Nat.card_sigma]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hlow u))
  change Nat.card L * Nat.card T ≤ ∑ _u : T, Nat.card L
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := T),
    mul_comm]

/-- Maximize a subgroup avoiding `x`; the elementary central section
forces it to have index `p`. -/
lemma separating_plane [Finite P] (hp : p.Prime)
    (hkn : K ≤ N) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ K) (hpw : ∀ n ∈ N, n ^ p ∈ K)
    {x : P} (hxn : x ∈ N) (hxk : x ∉ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ x ∉ J ∧ zpowers x ⊔ J = N := by
  let s : Set ℕ := {i | ∃ J : Subgroup P, Nat.card J = i ∧ K ≤ J ∧ J ≤ N ∧ x ∉ J}
  have hs : s.Nonempty := ⟨_, K, rfl, le_rfl, hkn, hxk⟩
  have hb : BddAbove s := by
    refine ⟨Nat.card N, ?_⟩
    rintro _ ⟨J, rfl, _, hj, _⟩
    exact card_le_of_le hj
  obtain ⟨J, he, hkj, hjn, hxj⟩ := Nat.sSup_mem hs hb
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
  have idx (y : P) (hy : y ∈ N) (hyj : y ∉ J) : J.relIndex (zpowers y ⊔ J) = p := by
    rw [relIndex_sup_right]
    have hpow : (QuotientGroup.mk' J y) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hkj (hpw y hy))
    have hne' : QuotientGroup.mk' J y ≠ 1 := fun h => hyj ((QuotientGroup.eq_one_iff _).mp h)
    have hi := relIndex_ker (zpowers y) (QuotientGroup.mk' J)
    rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at hi
    have : Fact p.Prime := ⟨hp⟩
    exact hi.trans (orderOf_eq_prime hpow hne')
  have hall : zpowers x ⊔ J = N := by
    refine le_antisymm (sup_le (zpowers_le.mpr hxn) hjn) ?_
    intro y hy
    by_cases hyj : y ∈ J
    · exact mem_sup_right hyj
    have hx' : x ∈ zpowers y ⊔ J := by
      by_contra hn
      have hm := le_csSup hb (show Nat.card ↥(zpowers y ⊔ J) ∈ s from
        ⟨_, rfl, hkj.trans le_sup_right, sup_le (zpowers_le.mpr hy) hjn, hn⟩)
      exact hyj ((eq_of_le_of_card_ge le_sup_right (hm.trans he.ge)).ge
        (mem_sup_left (mem_zpowers y)))
    have hxy : zpowers x ⊔ J = zpowers y ⊔ J := by
      apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hx') le_sup_right)
      rw [← card_index (show J ≤ zpowers y ⊔ J from le_sup_right), idx y hy hyj,
        ← card_index (show J ≤ zpowers x ⊔ J from le_sup_right), idx x hxn hxj]
    exact hxy.ge (mem_sup_left (mem_zpowers y))
  exact ⟨J, hkj, hjn, by rw [← hall]; exact idx x hxn hxj, hxj, hall⟩

lemma layer_comm (b : Layers p N L K) : ⁅(⊤ : Subgroup P),N⁆ ≤ K := by
  rw [b.base]
  exact le_sup_right.trans le_sup_left

lemma layer_cent (b : Layers p N L K) : L ≤ centralizer (N : Set P) :=
  fun _ h => ((b.soc _).mp h).2.1

lemma single_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p) :
    Nat.card L ≤ Nat.card (shiftGroup N L J (b.lk.trans hkj)) := by
  classical
  have hl := b.ln
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans ((layer_comm b).trans hkj))
  by_cases hu : Nat.card (shiftGroup N L J (b.lk.trans hkj)) ≤ Nat.card L
  · have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, layer_cent b a.property x hx, mul_inv_cancel_right]
      rfl
    let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
    let : Fintype (P ⧸ N) := Fintype.ofFinite _
    have he := socle_elem b
    obtain ⟨β,c,hc,hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
    obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
      (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
      (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
    exact (shift_saturation hp hP he (b.lk.trans hkj) hjn ρ (fun _ => rfl) hc hβ res hu).1.ge
  exact le_of_not_ge hu

lemma saturated_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (he : Nat.card (shiftGroup N L J (b.lk.trans hkj)) = Nat.card L) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  have hz := layer_comm b
  suffices ∀ R : Subgroup P, ∀ hkr : K ≤ R, R ≤ J →
      Nat.card L * sCard p P ^ (Nat.log p (R.relIndex N) - 1) ≤
        Nat.card (shiftGroup N L R (b.lk.trans hkr)) from this K le_rfl hkj
  intro R
  induction R using WellFoundedGT.induction with
  | ind R ih =>
    intro hkr hrj
    by_cases hjr : J ≤ R
    · have er := le_antisymm hrj hjr
      subst R
      have elog : Nat.log p p = 1 := by simpa using Nat.log_pow hp.one_lt 1
      rw [hi, elog, Nat.sub_self, pow_zero, mul_one]
      exact he.ge
    obtain ⟨x,hx,hxr⟩ := Set.not_subset.mp (show ¬ (J : Set P) ⊆ R from hjr)
    have hr : R.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl (hrj.trans hjn)).trans (hz.trans hkr))
    have pw (n : P) (hn : n ∈ N) : n ^ p ∈ R := by
      apply hkr
      rw [b.base]
      exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
    let T := zpowers x ⊔ R
    have hrt : R < T := lt_of_le_not_ge le_sup_right
      (fun h => hxr (h (mem_sup_left (mem_zpowers x))))
    have htj : T ≤ J := sup_le (zpowers_le.mpr hx) hrj
    have hti : R.relIndex T = p := by
      have hpow : (QuotientGroup.mk' R x) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (pw x (hjn hx))
      have hne : QuotientGroup.mk' R x ≠ 1 :=
        fun h => hxr ((QuotientGroup.eq_one_iff _).mp h)
      have h := relIndex_ker (zpowers x) (QuotientGroup.mk' R)
      rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at h
      have : Fact p.Prime := ⟨hp⟩
      unfold T
      rw [relIndex_sup_right]
      exact h.trans (orderOf_eq_prime hpow hne)
    have e := relIndex_mul_relIndex R T N hrt.le (htj.trans hjn)
    have e' := relIndex_mul_relIndex T J N htj hjn
    rw [hti] at e
    rw [hi] at e'
    have epos : 0 < T.relIndex J := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← pow_index hp hP]
      exact pow_pos hp.pos _
    have lt : 1 ≤ Nat.log p (T.relIndex N) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one,← e']; exact Nat.le_mul_of_pos_left _ epos)
    have el : Nat.log p (R.relIndex N) = 1 + Nat.log p (T.relIndex N) := by
      apply Nat.pow_right_injective hp.one_lt
      dsimp only
      rw [pow_index hp hP, pow_add, pow_one, pow_index hp hP,e]
    have rem := ih T hrt (hkr.trans hrt.le) htj
    rw [show Nat.log p (R.relIndex N) - 1 = Nat.log p (T.relIndex N) - 1 + 1 by omega,
      pow_succ, ← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ rem).trans ?_
    obtain ⟨B,hrb,hbn,hbi,hxb,hjoin⟩ := separating_plane hp (hrj.trans hjn)
      (hz.trans hkr) pw (hjn hx) hxr
    have hb : B.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hbn).trans ((hz.trans hkr).trans hrb))
    have hj : J.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
    have hjb : J ⊔ B = N := le_antisymm (sup_le hjn hbn)
      (hjoin.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))
    have hs (s : P) (hs : s ∈ center P) (hs' : s ^ p = 1) : s ∈ L :=
      (b.soc _).mpr ⟨hmn (max_contains hp hP hm hs'
        (fun y _ => mem_center_iff.mp hs y)), fun y _ => mem_center_iff.mp hs y, hs'⟩
    have hplane := plane_obstruction hp hP hn hj hb b.ln (socle_elem b) (layer_cent b)
      hs hjb hi hbi (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)) he.le
    let E := shiftGroup N L (J ⊓ B) (le_inf (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)))
    let F := shiftGroup N L T (b.lk.trans (hkr.trans hrt.le))
    let A := shiftGroup N L R (b.lk.trans hkr)
    have subE : E ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y ⟨hrj hy,hrb hy⟩⟩
    have subF : F ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y (hrt.le hy)⟩
    have hinter : E ⊓ F ≤ shiftGroup N L J (b.lk.trans hkj) := by
      intro a ha
      refine ⟨ha.1.1, ha.1.2.1, fun y hy => ?_⟩
      obtain ⟨l,hl,k,hk,rfl⟩ := mem_sup_of_normal_right.mp (hjoin.ge (hjn hy))
      have hk' : k ∈ J := (J.mul_mem_cancel_left (zpowers_le.mpr hx hl)).mp hy
      rw [map_mul, ha.2.2.2 l (mem_sup_left hl), ha.1.2.2 k ⟨hk',hk⟩]
    have hind : sCard p P ≤ F.relIndex E := by
      have hbound := (card_le_of_le hinter).trans he.le
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := L))
      exact hplane.trans ((card_inf_index E F).ge.trans (Nat.mul_le_mul_right _ hbound))
    have commute : E ≤ centralizer (F : Set (MulAut P)) := fun _ he _ hf =>
      (shift_properties (socle_elem b) (b.lk.trans hkr) N).elem.1 _ (subF hf) _ (subE he)
    exact (Nat.mul_le_mul_left (Nat.card F) hind).trans
      ((card_join commute).ge.trans (card_le_of_le (sup_le subE subF)))

lemma lifted_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hj : J.Normal) (hjm : J ≤ M) (hi : J.relIndex M = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) :
    Nat.card M ≤ Nat.card (shiftGroup M J J le_rfl) := by
  have hlt : J < M := ⟨hjm, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩
  obtain ⟨T,hjt,htm,hti,ht,_⟩ := invariant_section hp hP hP MulAut.conj hlt
    (fun g x hx => hj.conj_mem x hx g) (fun g x hx => hm.2.conj_mem x hx g)
  have et : J = T := eq_of_le_of_card_ge hjt (Nat.le_of_mul_le_mul_right
    (show Nat.card T * p ≤ Nat.card J * p by
      rw [← hti,card_index htm,hti,← hi,card_index hjm]) hp.pos)
  subst T
  have hz : ⁅(⊤ : Subgroup P),M⁆ ≤ J :=
    commutator_le.mpr fun g _ x hx => ht g x hx
  have ha : IsElemAb p J := ⟨fun x hx y hy => hm.1.1.1 x (hjm hx) y (hjm hy),
    fun x hx => hm.1.1.2 x (hjm hx)⟩
  have hc : J ≤ centralizer (M : Set P) :=
    fun x hx y hy => hm.1.1.1 y hy x (hjm hx)
  have lb := strict_shift hp hP hm.2 hj hm.1.1 ha hc hjm hi hs hz
  let D := shiftGroup M J J le_rfl
  have hd : IsPGroup p D := fun x => ⟨1,by
    rw [pow_one]; exact Subtype.ext ((shift_properties ha le_rfl M).elem.2 _ x.property)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,ed⟩ := hd.exists_card_eq
  obtain ⟨j,ej⟩ := (hP.to_subgroup J).exists_card_eq
  change Nat.card J < Nat.card D at lb
  rw [ej,ed] at lb
  change Nat.card M ≤ Nat.card D
  rw [← card_index hjm, hi, ej, ed, ← pow_succ]
  exact pow_le_pow_right₀ hp.one_lt.le (Nat.succ_le_iff.mpr ((pow_lt_pow_iff_right₀ hp.one_lt).mp lb))

/-- Choose a hyperplane in `N/K` missing a point of the projected maximum. -/
lemma choose_character [Finite P] (hp : p.Prime)
    (b : Layers p N L K) (hmn : M ≤ N) (hne : ¬ M ≤ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ M ⊔ J = N := by
  obtain ⟨x, hx, hxk⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ K from hne)
  have pw (n : P) (hn : n ∈ N) : n ^ p ∈ K := by
    rw [b.base]
    exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
  obtain ⟨J,hkj,hjn,hi,_,hall⟩ :=
    separating_plane hp b.knle (layer_comm b) pw (hmn hx) hxk
  refine ⟨J, hkj, hjn, hi, ?_⟩
  exact le_antisymm (sup_le hmn hjn) (hall.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))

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

/-- Two independent characters, by taking a coatom over a lift of
a generator of the first quotient (cf. `NdA.twoChars` in Skeleton). -/
lemma twoChars [Finite P] [hp : Fact p.Prime] (hg : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ χ : P →* Cp p × Cp p, Function.Surjective χ ∧ frattini P ≤ χ.ker := by
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hn ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  have : Fact (Nat.card (Cp p)).Prime := ⟨hc.symm ▸ hp.out⟩
  have coatom : IsCoatom (⊥ : Subgroup (Cp p)) :=
    ⟨bot_ne_top, fun K h => K.eq_bot_or_eq_top_of_prime_card.resolve_left h.ne'⟩
  obtain ⟨f,hf⟩ := primeQuotient hg hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨U,hu,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩).isMulCommutative).elim
  have := hg.isNilpotent
  have : U.Normal := NormalizerCondition.normal_of_coatom U
    Group.normalizerCondition_of_isNilpotent hu
  have : Nontrivial (P ⧸ U) := not_subsingleton_iff_nontrivial.mp
    (fun h => hu.1 (QuotientGroup.subgroup_eq_top_of_subsingleton U h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient U) hc
  let b := g.comp (QuotientGroup.mk' U)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective U)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  refine ⟨f.prod b,?_,fun y hy => MonoidHom.mem_ker.mpr (Prod.ext
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hf coatom) hy))
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hb coatom) hy)))⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]

/-- For a central maximum the two independent characters alone already give
`|M|²` shifts, contradicting rank equality. -/
lemma not_central [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) : ¬ M ≤ center P := by
  intro hmc
  have : Fact p.Prime := ⟨hp⟩
  have hbig : 1 < Nat.card M := by
    let f (z : {z : P // z ∈ center P ∧ z ^ p = 1}) : M :=
      ⟨z, max_contains hp hE.1 hm z.property.2 (fun y _ => mem_center_iff.mp z.property.1 y)⟩
    exact (s_gt_one hp hE).trans_le (Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (congrArg (fun m : M => m.val) h)))
  obtain ⟨χ,hχ,hφ⟩ := twoChars hE.1 hE.2.2.1
  have tr (x : P) (hx : x ∈ M) : χ x = 1 :=
    MonoidHom.mem_ker.mp (hφ (hS x (hmc hx) (hm.1.2 x hx)))
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  have gen : ∀ x, x ∈ zpowers g := fun _ =>
    mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp hg).2
  have d (v : M) : orderOf v ∣ orderOf g := by
    rw [hg, orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (hm.1.2 _ v.property)
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun v w => Subtype.ext (hm.1.1 _ v.property _ w.property) }
  let u (v : M) := monoidHomOfForallMemZpowers gen (d v)
  let b (v : M × M) : P →* M :=
    (u v.1).comp ((MonoidHom.fst _ _).comp χ) * (u v.2).comp ((MonoidHom.snd _ _).comp χ)
  have fix (v : M × M) (x : P) (hx : x ∈ M) : b v x = 1 := by simp [b,tr x hx]
  let D := shiftGroup M M M le_rfl
  have shifts (v : M × M) : ∃ a : D, ∀ x : P, a.val x = (b v x : P) * x := by
    let a : MulAut P :=
      { toFun x := (b v x : P) * x
        invFun x := (b v x : P)⁻¹ * x
        left_inv x := by simp [fix v _ (b v x).property]
        right_inv x := by simp [fix v _ (b v x).property]
        map_mul' x y := by
          rw [map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (b v y : P),
            ← mem_center_iff.mp (hmc (b v y).property) x, mul_assoc] }
    have diff (x : P) : a x * x⁻¹ = b v x := mul_inv_cancel_right _ _
    refine ⟨⟨a,fun x => (diff x).symm ▸ (b v x).property, fun x _ =>
      (diff x).symm ▸ hmc (b v x).property, fun x hx => ?_⟩,fun x => rfl⟩
    exact mul_inv_eq_one.mp ((diff x).trans (congrArg Subtype.val (fix v x hx)))
  choose a ha using shifts
  have hi : Function.Injective a := by
    intro v w h
    have he (x : P) : b v x = b w x := Subtype.ext (mul_right_cancel
      ((ha v x).symm.trans (by rw [h,ha])))
    obtain ⟨x,hx⟩ := hχ (g,1)
    obtain ⟨y,hy⟩ := hχ (1,g)
    exact Prod.ext (by simpa [b,hx,u] using he x) (by simpa [b,hy,u] using he y)
  have hbd : Nat.card (M × M) ≤ Nat.card M := (Nat.card_le_card_of_injective a hi).trans
    ((size_le hp hE.2.1 (shift_properties hm.1 le_rfl M).elem).trans_eq
      (by rw [hE.2.2.2,hm.2]))
  rw [Nat.card_prod] at hbd
  exact (lt_mul_of_one_lt_right Nat.card_pos hbig).not_ge hbd

/-- §§1–2, `a > r` and the `p`-group action on `(M/S)*` give an invariant
hyperplane in the characteristic maximum `M`, containing `S`. -/
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) (hc : M.Characteristic) :
    ∃ J : Subgroup P, J.Characteristic ∧ J ≤ M ∧ J.relIndex M = p ∧
      ∀ x ∈ center P, x ^ p = 1 → x ∈ J := by
  have ht : M ⊓ center P < M := lt_of_le_of_ne inf_le_left
    (fun h => not_central hp hE hS hm (h.ge.trans inf_le_right))
  obtain ⟨J,hj,hjm,hi,hfix,_⟩ := invariant_section hp hE.1 hE.2.1 (MonoidHom.id _) ht
    (fun g _ hx => characteristic_iff_le_comap.mp (by infer_instance) g hx)
    (fun g _ hx => characteristic_iff_le_comap.mp hc g hx)
  refine ⟨J, characteristic_iff_le_comap.mpr ?_, hjm, hi, fun x hx he =>
    hj ⟨max_contains hp hE.1 hm he (fun y _ => mem_center_iff.mp hx y), hx⟩⟩
  intro g x hx
  have h : g x * x⁻¹ * x ∈ J := J.mul_mem (hfix g x (hjm hx)) hx
  rw [inv_mul_cancel_right] at h
  exact h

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

lemma log_index_add [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hkj : K ≤ J) (hjn : J ≤ N) :
    Nat.log p (K.relIndex J) + Nat.log p (J.relIndex N) = Nat.log p (K.relIndex N) := by
  rw [← Nat.log_pow hp.one_lt (Nat.log p (K.relIndex J) + _), pow_add,
    pow_index hp hP, pow_index hp hP, relIndex_mul_relIndex _ _ _ hkj hjn]

/-- Evaluating central displacements at one more element costs at most
one factor `|S|`, by the kernel/range formula. -/
lemma evaluation_bound [Finite P] (hr : ∀ y ∈ R, y ^ p = 1) (x : P)
    (hc : ∀ y ∈ R, ⁅y,x⁆ ∈ center P) :
    Nat.card R ≤ Nat.card ↥(R ⊓ centralizer ({x} : Set P)) * sCard p P := by
  let f : R →* P :=
    { toFun := fun y => ⁅(y : P), x⁆
      map_one' := commutatorElement_one_left _
      map_mul' := by
        intro y z
        change ⁅(y : P) * z,x⁆ = ⁅(y : P),x⁆ * ⁅(z : P),x⁆
        rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc z z.property) y,
          mul_inv_cancel_right, mem_center_iff.mp (hc y y.property)] }
  have hk : f.ker.map R.subtype = R ⊓ centralizer ({x} : Set P) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, mem_centralizer_singleton_iff.mpr
        (commutatorElement_eq_one_iff_mul_comm.mp (MonoidHom.mem_ker.mp hz))⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, MonoidHom.mem_ker.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_singleton_iff.mp hy')), rfl⟩
  have hs (z : f.range) : (z : P) ∈ center P ∧ (z : P) ^ p = 1 := by
    obtain ⟨z, y, rfl⟩ := z
    refine ⟨hc y y.property, ?_⟩
    change f y ^ p = 1
    rw [← map_pow, show y ^ p = 1 from Subtype.ext (hr y y.property), map_one]
  have hcard : Nat.card f.range ≤ sCard p P :=
    Nat.card_le_card_of_injective (fun z : f.range =>
      (⟨z, hs z⟩ : {z : P // z ∈ center P ∧ z ^ p = 1}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun z : {z : P // z ∈ center P ∧ z ^ p = 1} => z.val) h))
  rw [← hk, card_map_of_injective R.subtype_injective, ← f.ker.card_mul_index, index_ker]
  exact Nat.mul_le_mul_left _ hcard

lemma restrictions [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (i : ℕ) {T : Subgroup P} (ht : T ≤ N) (hi : Nat.log p (T.relIndex N) ≤ i)
    (hr : R ≤ N) (hpw : ∀ y ∈ R, y ^ p = 1) (hc : ∀ y ∈ R, ∀ x ∈ N, ⁅y,x⁆ ∈ center P)
    (hf : R ≤ centralizer (T : Set P)) :
    Nat.card R ≤ Nat.card L * sCard p P ^ i := by
  have hs : 1 ≤ sCard p P := Nat.card_pos_iff.mpr
    ⟨⟨⟨1, one_mem _, one_pow _⟩⟩, inferInstance⟩
  induction i generalizing R T with
  | zero =>
    have he : T = N := by
      apply le_antisymm ht
      apply relIndex_eq_one.mp
      rw [← pow_index hp hP, Nat.eq_zero_of_le_zero hi, pow_zero]
    subst T
    rw [pow_zero, mul_one]
    exact card_le_of_le (fun _ hy => (b.soc _).mpr ⟨hr hy, hf hy, hpw _ hy⟩)
  | succ i ih =>
    by_cases hnt : N ≤ T
    · have hrl : R ≤ L := fun _ hy => (b.soc _).mpr
        ⟨hr hy, centralizer_le hnt (hf hy), hpw _ hy⟩
      exact (card_le_of_le hrl).trans (Nat.le_mul_of_pos_right _ (pow_pos hs _))
    obtain ⟨x, hx, hxT⟩ := Set.not_subset.mp (show ¬ (N : Set P) ⊆ T from hnt)
    let U := T ⊔ zpowers x
    have htu : T ≤ U := le_sup_left
    have hun : U ≤ N := sup_le ht (zpowers_le.mpr hx)
    have hu : 1 ≤ Nat.log p (T.relIndex U) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one]
      exact prime_step hp hP (fun h => hxT (h (mem_sup_right (mem_zpowers x)))))
    have hu' := log_index_add hp hP htu hun
    let R' := R ⊓ centralizer ({x} : Set P)
    have hfix : R' ≤ centralizer (U : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (le_centralizer_iff.mp (inf_le_left.trans hf))
        (zpowers_le.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.2)
    have hrec := ih hun (by omega) (show R' ≤ N from inf_le_left.trans hr)
      (fun _ hy => hpw _ hy.1) (fun _ hy => hc _ hy.1) hfix
    rw [pow_succ, ← Nat.mul_assoc]
    exact (evaluation_bound hpw x (fun _ hy => hc _ hy _ hx)).trans (Nat.mul_le_mul_right _ hrec)

/-- §2, restrictions of inner shifts from `M` vanish on its image in `U`;
the kernel in `M` is contained in `L`. -/
lemma restriction_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card ↥(M ⊓ D.comap MulAut.conj) ≤
      Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - Nat.log p (K.relIndex M)) := by
  have := b.kn
  have ht := sup_le hmn b.knle
  have hi := log_index_add hp hP (show K ≤ M ⊔ K from le_sup_right) ht
  rw [relIndex_sup_right] at hi
  refine restrictions hp hP b _ ht (by omega) (inf_le_left.trans hmn)
    (fun y hy => hm.1.2 y hy.1) (fun y hy n hn => d.central (MulAut.conj y) hy.2 n hn) ?_
  apply le_centralizer_iff.mpr
  apply sup_le
  · exact fun x hx y hy => hm.1.1 y hy.1 x hx
  · intro k hk y hy
    exact mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from d.fixK _ hy.2 k hk)

/-- Choose a character nonzero on `M`; an inner shift with that
restriction fixes `M` and the hyperplane, hence all of `N`. -/
lemma shift_count [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  obtain ⟨J, hkj, hjn, hi, hMJ⟩ := choose_character hp b hmn hne
  let D := shiftGroup N L J (b.lk.trans hkj)
  have d : Shifts p N L J D := shift_properties (socle_elem b) _ _
  have hr : M ⊓ D.comap MulAut.conj ≤ L := by
    intro x hx
    refine (b.soc x).mpr ⟨hmn hx.1, ?_, hm.1.2 x hx.1⟩
    have hc : N ≤ centralizer ({x} : Set P) := by
      rw [← hMJ]
      refine sup_le (fun _ hy => mem_centralizer_singleton_iff.mpr (hm.1.1 _ hy _ hx.1)) ?_
      intro z hz
      exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
        (show x * z * x⁻¹ = z from d.fixK _ hx.2 z hz)).symm
    exact fun _ hz => mem_centralizer_singleton_iff.mp (hc hz)
  exact saturated_obstruction hp hE.1 hn b hm hmn hkj hjn hi
    (le_antisymm ((shift_compare hp hE hm hmn d).trans (card_le_of_le hr))
      (single_obstruction hp hE.1 hn b hkj hjn hi))

/-- Realizers of the restrictions killing the chosen maximum. -/
structure Realizes (p : ℕ) (N L K M R : Subgroup P) : Prop where
  le : R ≤ M
  fix : R ≤ centralizer (K : Set P)
  move : ∀ y ∈ R, ∀ g : P, ⁅y,g⁆ ∈ L
  cent : ∀ y ∈ R, ∀ n ∈ N, ⁅y,n⁆ ∈ center P
  large : M ⊔ K ≠ N → Nat.card L * sCard p P ≤ Nat.card R

/-- §2 counting in `I_M D`. The index in `M` of the realizers is exactly
the index of `D` in the product, so the kernel size of `conj` cancels. -/
lemma realize [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    K.relIndex M = p ∧ ∃ R, Realizes p N L K M R ∧
      IsMaximum p (inn M ⊔ shiftGroup N L K b.lk) := by
  have := b.kn
  let D := shiftGroup N L K b.lk
  have d : Shifts p N L K D := shift_properties (socle_elem b) _ _
  have hd := shift_count hp hE hn b hm hmn hne
  let R := M ⊓ D.comap MulAut.conj
  let i := (D.comap MulAut.conj).relIndex M
  let m := Nat.log p (K.relIndex N)
  let t := Nat.log p (K.relIndex M)
  have hs := s_gt_one hp hE
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  have hr : Nat.card R * i = Nat.card M := card_inf_index _ _
  have hrD : Nat.card D ≤ Nat.card R := shift_compare hp hE hm hmn d
  have hupper : Nat.card R ≤ Nat.card L * sCard p P ^ (m - t) :=
    restriction_bound hp hE.1 b hm hmn d
  have hlow : Nat.card L * sCard p P ^ (m - 1) ≤ Nat.card R := hd.trans hrD
  have he : m - 1 ≤ m - t := by
    exact (pow_le_pow_iff_right₀ hs).mp
      (Nat.le_of_mul_le_mul_left (hlow.trans hupper) Nat.card_pos)
  have ht : 1 ≤ t := Nat.le_log_of_pow_le hp.one_lt (by
    rw [pow_one]; exact prime_step hp hE.1 hne)
  have htm : t ≤ m := Nat.log_mono_right (relIndex_le_of_le_right hmn (idx_pos K N).ne')
  have ht1 : t = 1 := by omega
  have ht' : K.relIndex M = p := by
    have h : p ^ t = K.relIndex M := pow_index hp hE.1 K M
    rwa [ht1, pow_one, eq_comm] at h
  have hrmax : Nat.card R ≤ Nat.card D := by
    rw [ht1] at hupper
    exact hupper.trans hd
  refine ⟨ht', R, ⟨inf_le_left, ?_, ?_, ?_, ?_⟩, auto_max hp hE hea hm ?_⟩
  · intro y hy k hk'
    exact (mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from
      d.fixK (MulAut.conj y) hy.2 k hk')).symm
  · exact fun y hy g => d.move (MulAut.conj y) hy.2 g
  · exact fun y hy n hn' => d.central (MulAut.conj y) hy.2 n hn'
  · intro hne'
    have h2 : 2 ≤ m := by
      by_contra! h
      have he' : m = t := by omega
      apply hne'
      apply eq_of_le_of_card_ge (sup_le hmn b.knle)
      rw [← card_index b.knle, ← card_index (show K ≤ M ⊔ K from le_sup_right),
        relIndex_sup_right]
      exact Nat.mul_le_mul_left _ (show K.relIndex N = K.relIndex M from
        (pow_index hp hE.1 K N).symm.trans ((congrArg (p ^ ·) he').trans
          (pow_index hp hE.1 K M))).le
    exact (Nat.mul_le_mul_left _ (show sCard p P ≤ sCard p P ^ (m - 1) from
      (pow_one _).ge.trans (pow_le_pow_right₀ hs.le (by omega)))).trans hlow
  · rw [hcard, ← hr]
    exact Nat.mul_le_mul_right _ hrmax

/-- Once `R` meets `M ∩ K` only in `L`, counting the commuting product
`R (M ∩ K)` bounds the size of `R/L` by the size of a line. -/
lemma line_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsMaximum p M) (hb : IsMaximum p B) (hi : K.relIndex M = p)
    (r : Realizes p N L K B R) (hint : R ⊓ (M ⊓ K) ≤ L) : Nat.card R ≤ Nat.card L * p := by
  have hc : R ≤ centralizer (↑(M ⊓ K) : Set P) := r.fix.trans (centralizer_le inf_le_right)
  have hea : IsElemAb p (R ⊔ (M ⊓ K)) := ea_join
    ⟨fun x hx y hy => hb.1.1 x (r.le hx) y (r.le hy), fun x hx => hb.1.2 x (r.le hx)⟩
    ⟨fun x hx y hy => hm.1.1 x hx.1 y hy.1, fun x hx => hm.1.2 x hx.1⟩ hc
  have h := (size_le hp hP hea).trans hm.2.ge
  rw [card_join hc, ← card_inf_index M K, hi] at h
  rw [← card_inf_index R (M ⊓ K)]
  exact Nat.mul_le_mul (card_le_of_le hint) (Nat.le_of_mul_le_mul_left h Nat.card_pos)

lemma derived_join (h : M ≤ centralizer (B : Set P)) (ha : B ≤ centralizer (B : Set P)) :
    ⁅M ⊔ B, M ⊔ B⁆ ≤ ⁅M,M⁆ := by
  have hc : M ⊔ B ≤ centralizer (B : Set P) := sup_le h ha
  have fac : ∀ x ∈ M ⊔ B, ∃ m ∈ M, ∃ b ∈ B, m * b = x := by
    intro x hx
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M B
      (h.trans (centralizer_le_normalizer _))] at hx
    exact hx
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨m, hm, z, hz, rfl⟩ := fac x hx
  obtain ⟨n, hn, w, hw, rfl⟩ := fac y hy
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.mpr (hc hy _ hz),
    mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr (h hm _ hw).symm, mul_one, mul_inv_cancel_right]
  exact commutator_mem_commutator hm hn

lemma q_le_derived [Finite P] (hm : IsMaximum p M) (hn : N.Normal) (hle : M ≤ N) :
    qInv p P ≤ Nat.log p (Nat.card ↥⁅N,N⁆) := by
  have h : normalClosure (M : Set P) ≤ N := normalClosure_le_normal hle
  have hq : qInv p P ≤ maxCost p M := Nat.sInf_le
    (s := {c | ∃ H : Subgroup P, IsMaximum p H ∧ maxCost p H = c}) ⟨M, hm, rfl⟩
  exact hq.trans (Nat.log_mono_right (card_le_of_le (commutator_mono h h)))

lemma q_zero [Finite P] (hm : IsMaximum p M) (hn : M.Normal) : qInv p P = 0 := by
  have h : ⁅M,M⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
    (fun _ hx _ hy => hm.1.1 _ hy _ hx)
  have hq := q_le_derived hm hn le_rfl
  simpa [h] using hq

lemma inn_normal (hn : N.Characteristic) : (inn N).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ a
  refine ⟨a x, characteristic_iff_le_comap.mp hn a hx, ?_⟩
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

/-- A nontrivial normal subgroup loses at least one logarithmic unit in
the inner image, by the fixed point count for conjugation. -/
lemma inner_loss [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    Nat.log p (Nat.card (inn N)) ≤ Nat.log p (Nat.card N) - 1 := by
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
  have hbig : 1 < Nat.card ↥(N ⊓ center P) := by
    apply (N ⊓ center P).one_lt_card_iff_ne_bot.mpr
    intro he
    have hz' : (z : P) ∈ N ⊓ center P := ⟨z.property, hc⟩
    exact hz1 (Subtype.ext (mem_bot.mp (he ▸ hz')).symm)
  have hi : p ≤ Nat.card ↥(N ⊓ center P) := by
    obtain ⟨j, hj⟩ := (hP.to_subgroup (N ⊓ center P)).exists_card_eq
    rw [hj] at hbig ⊢
    have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hbig
    exact (pow_one p).ge.trans (pow_le_pow_right₀ hp.one_lt.le hpos)
  have hbound : p * Nat.card (inn N) ≤ Nat.card N := by
    have hcidx := card_inf_index N (MulAut.conj : P →* MulAut P).ker
    rw [relIndex_ker, conj_kernel] at hcidx
    exact (Nat.mul_le_mul_right _ hi).trans hcidx.le
  rw [hcard, Nat.log_pow hp.one_lt]
  refine (Nat.log_mono_right (b := p) (m := p ^ (k - 1)) ?_).trans
    (Nat.log_pow hp.one_lt _).le
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [← pow_succ', Nat.sub_add_cancel hk, ← hcard]
  exact hbound

lemma one_line [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Characteristic) (b : Layers p N L K)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (he : M ⊔ K = N) (hk : K < N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) (hd : D.Normal)
    (hmax : IsMaximum p (inn M ⊔ D)) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  have hcl : normalClosure (M : Set P) = N := by
    have hle : normalClosure (M : Set P) ≤ N := normalClosure_le_normal hmn
    apply b.generate _ inferInstance ((layer_le hp hE.1 b hm hmn).trans le_normalClosure)
    exact le_antisymm (sup_le hle b.knle) (he.ge.trans (sup_le_sup_right le_normalClosure _))
  have hne : ⁅N,N⁆ ≠ ⊥ := by
    intro hc
    have ha := commutator_eq_bot_iff_le_centralizer.mp hc
    apply hk.not_ge
    rw [← he]
    exact sup_le (fun x hx => b.lk ((b.soc x).mpr ⟨hmn hx, ha (hmn hx), hm.1.2 x hx⟩)) le_rfl
  have := inn_normal hn
  have hqA := q_le_derived hmax (show (inn N ⊔ D).Normal from inferInstance)
    (sup_le_sup_right (map_mono hmn) _)
  have hder : ⁅inn N ⊔ D, inn N ⊔ D⁆ ≤ inn ⁅N,N⁆ := by
    unfold inn
    rw [map_commutator]
    exact derived_join (shifts_comm d) (fun _ hx _ hy => d.elem.1 _ hy _ hx)
  rw [← hq, maxCost, hcl]
  exact hqA.trans ((Nat.log_mono_right (card_le_of_le hder)).trans
    (inner_loss hp hE.1 inferInstance hne))

/-- A minimal characteristic cover of a cost-minimizing maximum. -/
structure MinCover (p : ℕ) (N : Subgroup P) : Prop where
  char : N.Characteristic
  min : ∀ T : Subgroup P, T.Characteristic → T ≤ N →
    ∀ B : Subgroup P, IsMaximum p B → B ≤ T → maxCost p B ≤ qInv p P → N ≤ T

lemma min_cover [Finite P] (hp : p.Prime) :
    ∃ N M : Subgroup P, MinCover p N ∧ IsMaximum p M ∧ M ≤ N ∧ maxCost p M = qInv p P := by
  let s : Set ℕ := {k | ∃ H B : Subgroup P, Nat.card H = k ∧ H.Characteristic ∧
    IsMaximum p B ∧ B ≤ H ∧ maxCost p B = qInv p P}
  obtain ⟨B, hb, hq⟩ := qInv_attained (P := P) hp
  have hs : s.Nonempty := ⟨_, ⊤, B, rfl, inferInstance, hb, le_top, hq⟩
  obtain ⟨N, M, hn, hc, hm, hmn, hmq⟩ := Nat.sInf_mem hs
  refine ⟨N, M, ⟨hc, ?_⟩, hm, hmn, hmq⟩
  intro T ht htn X hx hxt hxq
  have hqX : qInv p P ≤ maxCost p X := Nat.sInf_le
    (s := {c | ∃ H : Subgroup P, IsMaximum p H ∧ maxCost p H = c}) ⟨X, hx, rfl⟩
  exact (eq_of_le_of_card_ge htn (hn.le.trans (Nat.sInf_le
    (s := s) ⟨T, X, rfl, ht, hx, hxt, le_antisymm hxq hqX⟩))).ge

lemma invariant_closure {s : Set P} (h : ∀ a : MulAut P, ∀ x ∈ s, a x ∈ s) :
    (closure s).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a
  exact (closure_le _).mpr (fun x hx => subset_closure (h a x hx))

/-- Under minimality every automorphic copy of `M` in `N` together
generates `N`. We use the dual formulation by testing containment. -/
lemma min_span (c : MinCover p N) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hq : maxCost p M = qInv p P) {H : Subgroup P}
    (h : ∀ B : Subgroup P, IsMaximum p B → B ≤ N → maxCost p B = qInv p P → B ≤ H) :
    N ≤ H := by
  let s : Set P := {x | ∃ (a : MulAut P) (m : P), m ∈ M ∧ a m = x}
  have hc : (closure s).Characteristic := by
    apply invariant_closure
    rintro a _ ⟨f, m, hm', rfl⟩
    exact ⟨a * f, m, hm', rfl⟩
  have hs : closure s ≤ N := by
    apply (closure_le _).mpr
    rintro _ ⟨a, m, hm', rfl⟩
    exact characteristic_iff_le_comap.mp c.char a (hmn hm')
  have hms : M ≤ closure s := fun x hx => subset_closure
    (show x ∈ s from ⟨1, x, hx, rfl⟩)
  refine (c.min _ hc hs M hm hms hq.le).trans ((closure_le _).mpr ?_)
  rintro _ ⟨a, m, hm', rfl⟩
  apply h (M.map a.toMonoidHom) _ _ _ (show a m ∈ M.map a.toMonoidHom from ⟨m, hm', rfl⟩)
  · refine ⟨⟨?_, ?_⟩, by rw [card_map_of_injective a.injective, hm.2]⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, hm.1.1 x hx y hy]
    · rintro _ ⟨x, hx, rfl⟩
      rw [← map_pow, hm.1.2 x hx, map_one]
  · exact (map_mono hmn).trans (characteristic_iff_map_le.mp c.char a)
  · unfold maxCost at *
    rw [Subgroup.coe_map, ← map_normalClosure _ _ a.surjective, ← map_commutator,
      card_map_of_injective a.injective, hq]

lemma replace_cost [Finite P] (b : Layers p N L K) (r : Realizes p N L K M R)
    {y : P} (hy : y ∈ R) (hyp : y ^ p = 1) (B : Subgroup P) :
    maxCost p (zpowers y ⊔ (B ⊓ K)) ≤ maxCost p B := by
  have := b.kn
  have := b.ln
  let A := normalClosure (↑(B ⊓ K) : Set P)
  let E := zpowers y ⊔ L
  have he : E.Normal := by
    constructor
    intro z hz g
    have hc : E ≤ E.comap (MulAut.conj g).toMonoidHom := by
      apply sup_le
      · apply zpowers_le.mpr
        change MulAut.conj g y ∈ E
        rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv y g]
        exact E.mul_mem (mem_sup_right (L.inv_mem (r.move y hy g))) (mem_sup_left (mem_zpowers y))
      · exact fun x hx => mem_sup_right (b.ln.conj_mem x hx g)
    exact hc hz
  have hAk : A ≤ K := normalClosure_le_normal (show B ⊓ K ≤ K from inf_le_right)
  have hEc : E ≤ centralizer (K : Set P) := sup_le (zpowers_le.mpr (r.fix hy))
    (fun z hz => centralizer_le b.knle ((b.soc z).mp hz).2.1)
  have helem : IsElemAb p E := adjoin_elem
    ⟨fun _ hx _ hz => ((b.soc _).mp hz).2.1 _ (b.knle (b.lk hx)),
      fun _ hx => ((b.soc _).mp hx).2.2⟩ hyp (centralizer_le b.lk (r.fix hy))
  have hcl : normalClosure (↑(zpowers y ⊔ (B ⊓ K)) : Set P) ≤ A ⊔ E :=
    normalClosure_le_normal (show zpowers y ⊔ (B ⊓ K) ≤ A ⊔ E from
      sup_le (le_sup_left.trans le_sup_right) (le_normalClosure.trans le_sup_left))
  have hder := derived_join (le_centralizer_iff.mp (hEc.trans (centralizer_le hAk)))
    (fun _ hx _ hz => helem.1 _ hz _ hx)
  have hAB : A ≤ normalClosure (B : Set P) :=
    normalClosure_mono (show B ⊓ K ≤ B from inf_le_left)
  exact Nat.log_mono_right (card_le_of_le ((commutator_mono hcl hcl).trans
    (hder.trans (commutator_mono hAB hAB))))

/-- §3 replacement inside the forbidden characteristic layer `K`: a
realizer there has to commute with every minimizing maximum in `N`. -/
lemma injective_realizers [Finite P] (hp : p.Prime) (hE : Edge p P)
    (c : MinCover p N) (b : Layers p N L K) (hk : K < N) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (r : Realizes p N L K M R) : R ⊓ K ≤ L := by
  have := c.char
  intro y hy
  have hyp := hm.1.2 y (r.le hy.1)
  refine (b.soc y).mpr ⟨hmn (r.le hy.1), ?_, hyp⟩
  suffices h : N ≤ centralizer ({y} : Set P) from
    fun x hx => mem_centralizer_singleton_iff.mp (h hx)
  apply min_span c hm hmn hq
  intro B hb hbn hbq
  have hbk : ¬ B ≤ K := fun h => hk.not_ge (c.min _ hkc hk.le B hb h hbq.le)
  have hi := (realize hp hE inferInstance b hb hbn hbk).1
  by_cases hyb : y ∈ B
  · exact fun x hx => mem_centralizer_singleton_iff.mpr (hb.1.1 x hx y hyb)
  have hc : y ∈ centralizer (↑(B ⊓ K) : Set P) := centralizer_le inf_le_right (r.fix hy.1)
  have ha := adjoin_elem (M := B ⊓ K)
    (p := p) ⟨fun _ hx _ hz => hb.1.1 _ hx.1 _ hz.1, fun _ hx => hb.1.2 _ hx.1⟩ hyp hc
  have hmax : IsMaximum p (zpowers y ⊔ (B ⊓ K)) := by
    refine ⟨ha, le_antisymm (size_le hp hE.1 ha) ?_⟩
    rw [card_join (zpowers_le.mpr hc), ← hb.2, ← card_inf_index B K, hi]
    exact Nat.mul_le_mul_left _ (prime_step hp hE.1 (fun h => hyb (h (mem_zpowers y)).1))
  exact (hk.not_ge (c.min _ hkc hk.le _ hmax (sup_le (zpowers_le.mpr hy.2) inf_le_right)
    ((replace_cost b r hy.1 hyp B).trans hbq.le))).elim

/-- Instead of choosing two basis lines in §3, generate with *all*
elements of order dividing `p` whose commutators with `N` are central.
Their characteristic join covers one minimizing line and hence all of `U`. -/
lemma inner_elem [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (c : MinCover p N) (b : Layers p N L K) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (hi : K.relIndex M = p) (r : Realizes p N L K M R) (hr : ¬ R ≤ K) :
    IsElemAb p (inn N) := by
  have := c.char
  let s : Set P := {x | x ∈ N ∧ x ^ p = 1 ∧ ∀ z ∈ N, ⁅x,z⁆ ∈ center P}
  have hc : (closure s).Characteristic := by
    apply invariant_closure
    rintro a x ⟨hx, hx', hxc⟩
    refine ⟨characteristic_iff_le_comap.mp c.char a hx, by rw [← map_pow, hx', map_one], ?_⟩
    intro z hz
    have hz' : a.symm z ∈ N := characteristic_iff_le_comap.mp c.char a.symm hz
    have he : a ⁅x,a.symm z⁆ ∈ center P :=
      characteristic_iff_le_comap.mp (show (center P).Characteristic from inferInstance) a
        (hxc _ hz')
    rwa [map_commutatorElement, MulEquiv.apply_symm_apply] at he
  have hL : L ≤ closure s := by
    intro x hx
    obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
    refine subset_closure (show x ∈ s from ⟨hxN, hxp, ?_⟩)
    intro z hz
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (hxC z hz).symm]
    exact one_mem _
  have hR : R ≤ closure s := fun x hx => subset_closure (show x ∈ s from
    ⟨hmn (r.le hx), hm.1.2 x (r.le hx), r.cent x hx⟩)
  have hjoin : R ⊔ K = M ⊔ K := by
    apply eq_of_le_of_card_ge (sup_le_sup_right r.le _)
    rw [← card_index (show K ≤ M ⊔ K from le_sup_right),
      ← card_index (show K ≤ R ⊔ K from le_sup_right), relIndex_sup_right, relIndex_sup_right, hi]
    exact Nat.mul_le_mul_left _ (prime_step hp hP hr)
  have hcl : closure s = N := by
    apply b.generate _ inferInstance hL
    have hle : closure s ⊔ K ≤ N := sup_le ((closure_le _).mpr fun _ hx => hx.1) b.knle
    apply le_antisymm hle
    apply c.min _ inferInstance hle M hm _ hq.le
    exact (show M ≤ M ⊔ K from le_sup_left).trans
      (hjoin.ge.trans (sup_le_sup_right hR _))
  have hcent : inn (closure s) ≤ centralizer (inn N : Set (MulAut P)) := by
    rw [inn, MonoidHom.map_closure]
    apply (closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact MonoidHom.mem_ker.mp (conj_kernel.ge (hx.2.2 z hz))
  rw [hcl] at hcent
  have hcomm : ∀ a ∈ inn N, ∀ f ∈ inn N, a * f = f * a :=
    fun _ ha _ hf => hcent hf _ ha
  refine ⟨hcomm, ?_⟩
  have hmap : inn N = closure ((MulAut.conj : P →* MulAut P) '' s) := by
    rw [← MonoidHom.map_closure, hcl]
  intro a ha
  rw [hmap] at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    rw [← map_pow, hx.2.1, map_one]
  | one => exact one_pow _
  | mul x y hx hy ix iy =>
    rw [(show Commute x y from hcomm _ (hmap.ge hx) _ (hmap.ge hy)).mul_pow, ix, iy, one_mul]
  | inv x _ ix => rw [inv_pow, ix, inv_one]

/-- `I_N` properly contains `I_M` (else `M` centralizes `N`), so the
gain of at least a factor `p` covers the loss of at most `|S| ≤ p`. -/
lemma inner_size [Finite P] (hp : p.Prime) (hE : Edge p P)
    (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) (hs : sCard p P ≤ p) : Nat.card M ≤ Nat.card (inn N) := by
  have hstrict : ¬ inn N ≤ inn M := by
    intro h
    apply hne
    intro x hx
    refine b.lk ((b.soc x).mpr ⟨hmn hx, ?_, hm.1.2 x hx⟩)
    intro n hn
    obtain ⟨m, hm', he⟩ := h (show MulAut.conj n ∈ inn N from ⟨n, hn, rfl⟩)
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj n x = x
    rw [← he, MulAut.conj_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (hm.1.1 m hm' x hx)
  have hsize : Nat.card ↥(M ⊓ center P) ≤ sCard p P := by
    let f : ↥(M ⊓ center P) → {z : P // z ∈ center P ∧ z ^ p = 1} :=
      fun z => ⟨z, z.property.2, hm.1.2 z z.property.1⟩
    exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext
      (congrArg (fun z : {z : P // z ∈ center P ∧ z ^ p = 1} => z.val) h))
  have he := card_inf_index M (MulAut.conj : P →* MulAut P).ker
  rw [relIndex_ker, conj_kernel] at he
  rw [← he, ← card_index (show inn M ≤ inn N from map_mono hmn), Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (hsize.trans (hs.trans (prime_step hp hE.2.1 hstrict)))

lemma many_lines [Finite P] (hp : p.Prime) (hE : Edge p P)
    (c : MinCover p N) (b : Layers p N L K) (hk : K < N) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (hne : ¬ M ≤ K) (hi : K.relIndex M = p) (r : Realizes p N L K M R)
    (hmk : M ⊔ K ≠ N) : qInv p (MulAut P) = 0 := by
  have hint := injective_realizers hp hE c b hk hkc hm hmn hq r
  have hupper := line_bound hp hE.1 hm hm hi r
    (fun _ hx => hint ⟨hx.1, hx.2.2⟩)
  have hs := Nat.le_of_mul_le_mul_left ((r.large hmk).trans hupper) Nat.card_pos
  have hr : ¬ R ≤ K := by
    intro h
    have hrl : R ≤ L := fun _ hx => hint ⟨hx, h hx⟩
    exact (s_gt_one hp hE).not_ge (Nat.le_of_mul_le_mul_left
      ((r.large hmk).trans ((card_le_of_le hrl).trans (Nat.mul_one _).ge)) Nat.card_pos)
  exact q_zero (auto_max hp hE (inner_elem hp hE.1 c b hkc hm hmn hq hi r hr)
    hm (inner_size hp hE b hm hmn hne hs)) (inn_normal c.char)

end BG

open BG
variable {p : ℕ} {P : Type} [Group P]

theorem q_mono [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  obtain ⟨N, M, c, hm, hmn, hq⟩ := min_cover (P := P) hp
  have := c.char
  obtain ⟨L, K, b, hc⟩ := layers_exist hp hE.1 (show N.Normal from inferInstance)
  have hk := hc c.char
  by_cases he : L = N
  · have hmN := le_antisymm hmn (he.ge.trans (layer_le hp hE.1 b hm hmn))
    have hmc : M.Characteristic := hmN.symm ▸ c.char
    obtain ⟨J, hj, hjm, hi, hs⟩ := invariant_hyperplane hp hE hS hm hmc
    have ha : IsElemAb p J := ⟨fun x hx y hy => hm.1.1 x (hjm hx) y (hjm hy),
      fun x hx => hm.1.2 x (hjm hx)⟩
    have hsize := lifted_obstruction hp hE.1 ⟨hm, inferInstance⟩ inferInstance hjm hi hs
    have hd := shift_normal hmc hj hj le_rfl
    rw [q_zero (auto_max hp hE (shift_properties ha le_rfl M).elem hm hsize) hd]
    exact Nat.zero_le _
  have hlt : K < N := ⟨b.knle, fun h => he (b.generate L b.ln le_rfl
    (le_antisymm (sup_le (b.lk.trans b.knle) b.knle) (h.trans le_sup_right)))⟩
  have hne : ¬ M ≤ K := fun h => hlt.not_ge (c.min _ hk hlt.le M hm h hq.le)
  obtain ⟨hi, R, r, hmax⟩ := realize hp hE inferInstance b hm hmn hne
  by_cases hmk : M ⊔ K = N
  · exact one_line hp hE c.char b hm hmn hq hmk hlt
      (shift_properties (socle_elem b) b.lk N)
      (shift_normal c.char (socle_char b c.char) hk b.lk) hmax
  · rw [many_lines hp hE c b hlt hk hm hmn hq hne hi r hmk]
    exact Nat.zero_le _

end PG
end MO27861Skel
