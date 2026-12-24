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

namespace StrictLift

variable {p : ℕ} {P Q : Type} [Group P] [Group Q]

lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)

lemma maximum_exists [Finite P] (hp : p.Prime) : ∃ M : Subgroup P, IsMaximum p M := by
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, by simp [IsElemAb], by simp⟩
  exact Nat.sSup_mem hs (rankSet_bddAbove hp)

lemma card_bound [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : IsPGroup p M := fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by simpa using hM.2 x x.property)⟩
  obtain ⟨k, hk⟩ := hm.exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le
    (le_csSup (rankSet_bddAbove (P := P) hp) ⟨M, hM, hk⟩)

lemma elem_map (f : P →* Q) {M : Subgroup P} (h : IsElemAb p M) :
    IsElemAb p (M.map f) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]

lemma rank_sub (e : P ≃* Q) :
    {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} ⊆
      {k : ℕ | ∃ H : Subgroup Q, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  rintro k ⟨H, hH, hc⟩
  exact ⟨H.map e.toMonoidHom, elem_map _ hH, by
    rw [Subgroup.card_map_of_injective e.injective]; exact hc⟩

lemma rank_congr (e : P ≃* Q) : eaRank p P = eaRank p Q := by
  unfold eaRank
  rw [Set.Subset.antisymm (rank_sub e) (rank_sub e.symm)]

lemma elem_prod {M : Subgroup P} {N : Subgroup Q} (hM : IsElemAb p M) (hN : IsElemAb p N) :
    IsElemAb p (M.prod N) := by
  exact ⟨fun x hx y hy => Prod.ext (hM.1 _ hx.1 _ hy.1) (hN.1 _ hx.2 _ hy.2),
    fun x hx => Prod.ext (by simpa using hM.2 _ hx.1) (by simpa using hN.2 _ hx.2)⟩

lemma rank_prod [Finite P] [Finite Q] (hp : p.Prime) :
    eaRank p (P × Q) = eaRank p P + eaRank p Q := by
  obtain ⟨M, hM⟩ := maximum_exists (P := P) hp
  obtain ⟨N, hN⟩ := maximum_exists (P := Q) hp
  obtain ⟨T, hT⟩ := maximum_exists (P := P × Q) hp
  have size : Nat.card (M.prod N) = p ^ (eaRank p P + eaRank p Q) := by
    rw [Nat.card_congr (M.prodEquiv N).toEquiv, Nat.card_prod, hM.2, hN.2, pow_add]
  refine le_antisymm ?_ (le_csSup (rankSet_bddAbove (P := P × Q) hp)
    ⟨M.prod N, elem_prod hM.1 hN.1, size⟩)
  apply (pow_le_pow_iff_right₀ hp.one_lt).mp
  rw [← hT.2, pow_add]
  have hle : T ≤ (T.map (MonoidHom.fst P Q)).prod (T.map (MonoidHom.snd P Q)) :=
    fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  refine (Subgroup.card_le_of_le hle).trans ?_
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  exact Nat.mul_le_mul (card_bound hp (elem_map _ hT.1)) (card_bound hp (elem_map _ hT.1))

/-! ## The inner subgroup times the displacement group (L2p4 §3, equation (6)) -/

variable {M N K L : Subgroup P}

def shifts (M K L : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ (∀ x, a x * x⁻¹ ∈ L) ∧
    ∀ m ∈ M, Commute (MulAut.conj m) a}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], fun x => ?_,
      fun m hm => (ha.2.2 m hm).mul_right (hb.2.2 m hm)⟩
    simpa [mul_assoc] using L.mul_mem (ha.2.1 (b x)) (hb.2.1 x)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => ?_, fun x => ?_, fun m hm => (ha.2.2 m hm).inv_right⟩
    · rw [← ha.1 x hx, MulAut.inv_apply_self, ha.1 x hx]
    · simpa using L.inv_mem (ha.2.1 (a⁻¹ x))

lemma shifts_elem (hM : IsElemAb p M) (hlm : L ≤ M) (hlk : L ≤ K) :
    IsElemAb p (shifts M K L) := by
  have act (a : MulAut P) (ha : a ∈ shifts M K L) (x y : P) (hy : y * x⁻¹ ∈ L) :
      a y = (y * x⁻¹) * a x := by
    rw [← ha.1 _ (hlk hy), map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, act a ha x (b x) (hb.2.1 x),
      act b hb x (a x) (ha.2.1 x)]
    have h := hM.1 _ (hlm (hb.2.1 x)) _ (hlm (ha.2.1 x))
    simpa [mul_assoc] using congrArg (fun z => z * x) h
  · intro a ha
    apply MulEquiv.ext
    intro x
    have iter (n : ℕ) : (a ^ n) x = (a x * x⁻¹) ^ n * x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, ha.1 _ (hlk (ha.2.1 x)),
          pow_succ, mul_assoc, inv_mul_cancel_right]
    rw [iter, hM.2 _ (hlm (ha.2.1 x)), one_mul, MulAut.one_apply]

def FixesCharacters (A : Subgroup (MulAut P)) : Prop :=
  ∀ (B : Type) [CommGroup B] (f : P →* B), frattini P ≤ f.ker →
    ∀ a ∈ A, ∀ x, f (a x) = f x

lemma elem_range {G : Type} [Group G] {N : Subgroup Q} (f : M × N →* G) (hM : IsElemAb p M)
    (hN : IsElemAb p N) : IsElemAb p f.range := by
  constructor
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (Subtype.ext (hM.1 _ x.1.property _ y.1.property))
      (Subtype.ext (hN.1 _ x.2.property _ y.2.property)))
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, show x ^ p = 1 from Prod.ext
      (Subtype.ext (by simpa using hM.2 _ x.1.property))
      (Subtype.ext (by simpa using hN.2 _ x.2.property)), map_one]

lemma inner_product [Finite P] (hM : IsMaximum p M) (hlm : L ≤ M) (hlk : L ≤ K)
    (hφ : SLeFrat p P → L ≤ frattini P)
    (count : Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card (shifts M K L)) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  let D := shifts M K L
  let f := MulAut.conj.comp M.subtype
  let F : M × D →* MulAut P :=
    f.noncommCoprod D.subtype (fun m a => a.property.2.2 m m.property)
  have eq (u : F.ker) : MulAut.conj (u.val.1 : P) * u.val.2.val = 1 :=
    MonoidHom.mem_ker.mp u.property
  have mem (u : F.ker) : (u.val.1 : P) ∈ M ⊓ centralizer (K : Set P) := by
    refine ⟨u.val.1.property, mem_centralizer_iff.mpr fun x hx => ?_⟩
    have h := DFunLike.congr_fun (eq u) x
    rw [MulAut.mul_apply, u.val.2.property.1 x hx, MulAut.conj_apply, MulAut.one_apply] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hk : Nat.card F.ker ≤ Nat.card ↥(M ⊓ centralizer (K : Set P)) := by
    apply Nat.card_le_card_of_injective (fun u : F.ker =>
      (⟨u.val.1, mem u⟩ : ↥(M ⊓ centralizer (K : Set P))))
    intro u v huv
    have h : (u.val.1 : P) = (v.val.1 : P) :=
      congrArg (fun z : ↥(M ⊓ centralizer (K : Set P)) => z.val) huv
    refine Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext ?_))
    exact mul_left_cancel (show MulAut.conj (v.val.1 : P) * u.val.2.val =
      MulAut.conj (v.val.1 : P) * v.val.2.val by rw [eq v, ← h, eq u])
  refine ⟨F.range, elem_range F hM.1 (shifts_elem hM.1 hlm hlk), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := D))
    rw [← hM.2, ← Nat.card_prod, ← F.ker.index_mul_card, Subgroup.index_ker]
    exact Nat.mul_le_mul_left _ (hk.trans count)
  · intro hs B _ χ hχ a ha x
    obtain ⟨⟨m, b⟩, rfl⟩ := ha
    have hb := MonoidHom.mem_ker.mp (hχ (hφ hs (b.property.2.1 x)))
    rw [map_mul, map_inv, mul_inv_eq_one] at hb
    change χ ((m : P) * b.val x * (m : P)⁻¹) = χ x
    rw [map_mul, map_mul, map_inv, hb, mul_comm (χ m.val), mul_assoc, mul_inv_cancel, mul_one]

/-! ## Choosing the extension and the displacement subgroup -/

abbrev Line (p : ℕ) := Multiplicative (ZMod p)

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

lemma character_onto [Fact p.Prime] {G : Type} [Group G] {f : G →* Line p}
    (h : f ≠ 1) : Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 1 := by
    by_contra! hh
    exact h (MonoidHom.ext hh)
  intro y
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (show Nat.card (Line p) = p from Nat.card_zmod _) hx (g' := y))
  exact ⟨x ^ m, by rw [map_zpow, hm]⟩

/-- The kernel of an invariant nonzero character of `N/L` can be taken normal in `P`.
L2p4 §3: fixed point on the nonzero dual of the Frattini quotient. -/
lemma invariant_character [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ f : N →* Line p, Function.Surjective f ∧ (∀ x : N, x.val ∈ L → f x = 1) ∧
      (∀ g : P, ∀ x : N, f (MulAut.conjNormal g x) = f x) := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Subgroup (N →* Line p) :=
    { carrier := {f | ∀ x : N, x.val ∈ L → f x = 1}
      one_mem' := fun _ _ => rfl
      mul_mem' := by intro f g hf hg x hx; rw [MonoidHom.mul_apply, hf x hx, hg x hx, one_mul]
      inv_mem' := by intro f hf x hx; rw [MonoidHom.inv_apply, hf x hx, inv_one] }
  have : Finite (N →* Line p) :=
    Finite.of_injective (fun f : N →* Line p => (f : N → Line p)) DFunLike.coe_injective
  have : Nontrivial (N ⧸ L.subgroupOf N) := not_subsingleton_iff_nontrivial.mp fun h =>
    hlt.not_ge (subgroupOf_eq_top.mp (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  obtain ⟨v, hv⟩ := primeQuotient ((hP.to_subgroup N).to_quotient (L.subgroupOf N)) hc
  let u := v.comp (QuotientGroup.mk' (L.subgroupOf N))
  have hu : u ∈ A := by
    intro x hx
    change v (QuotientGroup.mk x) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr (show x ∈ L.subgroupOf N from hx), map_one]
  have : Nontrivial A := by
    obtain ⟨y, hy⟩ := exists_ne (1 : Line p)
    obtain ⟨x, rfl⟩ := (hv.comp (QuotientGroup.mk'_surjective (L.subgroupOf N))) y
    exact ⟨⟨u, hu⟩, 1, fun h => hy (congrArg (fun f : A => f.val x) h)⟩
  have ha : IsPGroup p A := by
    intro f
    refine ⟨1, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change (f.val ^ p ^ 1) x = 1
    rw [pow_one, MonoidHom.pow_apply]
    simpa only [hc] using (show f.val x ^ Nat.card (Line p) = 1 from pow_card_eq_one')
  obtain ⟨n, hn, hcard⟩ := ha.nontrivial_iff_card.mp inferInstance
  let : MulAction P A :=
    { smul := fun g f => ⟨f.val.comp (MulAut.conjNormal (H := N) g⁻¹).toMonoidHom,
        fun x hx => f.property (MulAut.conjNormal g⁻¹ x)
          (Subgroup.Normal.conj_mem inferInstance _ hx g⁻¹)⟩
      one_smul := by
        intro f
        exact Subtype.ext (MonoidHom.ext fun x => congrArg f.val
          (show MulAut.conjNormal (1 : P)⁻¹ x = x by simp))
      mul_smul := by
        intro g h f
        exact Subtype.ext (MonoidHom.ext fun x => congrArg f.val
          (show MulAut.conjNormal (g*h)⁻¹ x = MulAut.conjNormal h⁻¹ (MulAut.conjNormal g⁻¹ x)
            by rw [mul_inv_rev, map_mul, MulAut.mul_apply])) }
  obtain ⟨f, hf, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (hcard.symm ▸ dvd_pow_self p hn.ne') (a := 1) (fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl))
  refine ⟨f.val, character_onto (fun h => hne (Subtype.ext h.symm)), f.property, ?_⟩
  intro g x
  have eq : f.val (MulAut.conjNormal (g⁻¹)⁻¹ x) = f.val x :=
    congrArg (fun u : A => u.val x) (hf g⁻¹)
  rwa [inv_inv] at eq

lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ K : Subgroup P, L ≤ K ∧ K < N ∧ K.Normal ∧ Nat.card N = p * Nat.card K := by
  obtain ⟨f, honto, hL, hf⟩ := invariant_character hp hP hlt
  let K := f.ker.map N.subtype
  have hk : K ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  have he : Nat.card N = p * Nat.card K := by
    rw [← f.ker.index_mul_card, index_ker, MonoidHom.range_eq_top.mpr honto,
      card_top, hc, show Nat.card K = Nat.card f.ker from card_map_of_injective N.subtype_injective]
  refine ⟨K, fun x hx => ⟨⟨x, hlt.le hx⟩, hL _ hx, rfl⟩, lt_of_le_of_ne hk ?_, ?_, he⟩
  · intro h
    rw [h] at he
    exact (lt_mul_of_one_lt_left Nat.card_pos hp.one_lt).ne he
  · constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, MonoidHom.mem_ker.mpr ?_, rfl⟩
    exact (hf g x).trans (MonoidHom.mem_ker.mp hx)

lemma span_of_prime_index [Finite P] (hp : p.Prime) (hmn : M ≤ N) (hkn : K ≤ N)
    (hc : Nat.card N = p * Nat.card K) (hne : ¬ M ≤ K) : M ⊔ K = N := by
  have hle := sup_le hmn hkn
  obtain ⟨b, hb⟩ := card_dvd_of_le (show K ≤ M ⊔ K from le_sup_right)
  obtain ⟨d, hd⟩ := card_dvd_of_le hle
  have hbd : p = b * d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [← mul_assoc, ← hb, ← hd, hc, Nat.mul_comm]
  rcases (Nat.dvd_prime hp).mp (show b ∣ p from ⟨d, hbd⟩) with h | h
  · have heq : K = M ⊔ K := eq_of_le_of_card_ge le_sup_right (by rw [hb, h, mul_one])
    exact (hne (heq.symm ▸ le_sup_left)).elim
  · exact eq_of_le_of_card_ge hle (by rw [hb, h, hc, Nat.mul_comm])

lemma centralizer_bound (hM : IsElemAb p M) (h : M ⊔ K = N) :
    M ⊓ centralizer (K : Set P) ≤ M ⊓ centralizer (N : Set P) := by
  refine le_inf inf_le_left (le_centralizer_iff.mpr ?_)
  rw [← h, sup_le_iff]
  refine ⟨le_centralizer_iff.mpr ?_, le_centralizer_iff.mpr inf_le_right⟩
  exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1 y hy x hx.1

lemma central_part_normal [Finite P] (hp : p.Prime) (hM : IsMaximum p M) [N.Normal]
    (hmn : M ≤ N) : (M ⊓ centralizer (N : Set P)).Normal := by
  let T := M ⊓ centralizer (N : Set P)
  let Z := normalClosure (T : Set P)
  have hzn : Z ≤ N := normalClosure_le_normal (show T ≤ N from inf_le_left.trans hmn)
  have hzc : Z ≤ centralizer (N : Set P) :=
    normalClosure_le_normal (show T ≤ centralizer (N : Set P) from inf_le_right)
  have he : IsElemAb p Z := by
    have comm (x : P) (hx : x ∈ Z) (y : P) (hy : y ∈ Z) : Commute x y :=
      mem_centralizer_iff.mp (hzc hy) x (hzn hx)
    refine ⟨comm, ?_⟩
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      exact isConj_one_right.mp (hM.1.2 a ha.1 ▸ hax.pow p)
    | one => exact one_pow _
    | mul x y hx hy ix iy => rw [(comm x hx y hy).mul_pow, ix, iy, one_mul]
    | inv x _ ix => rw [inv_pow, ix, inv_one]
  have comm : ∀ m z, Commute (M.subtype m) (Z.subtype z) :=
    fun m z => mem_centralizer_iff.mp (hzc z.property) m (hmn m.property)
  have hsup := elem_range (M.subtype.noncommCoprod Z.subtype comm) hM.1 he
  rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype] at hsup
  have hem : M = M ⊔ Z := eq_of_le_of_card_ge le_sup_left
    (hM.2.symm ▸ card_bound hp hsup)
  have hz : T = Z := le_antisymm le_normalClosure
    (le_inf (show Z ≤ M by exact hem.symm ▸ le_sup_right) hzc)
  change T.Normal
  rw [hz]
  infer_instance

structure Layer (p e : ℕ) (M N K L : Subgroup P) : Prop where
  mN : M ≤ N
  kN : K ≤ N
  lK : L ≤ K
  lM : L ≤ M
  nNorm : N.Normal
  kNorm : K.Normal
  lNorm : L.Normal
  central : L ≤ centralizer (N : Set P)
  index : Nat.card N = p * Nat.card K
  extra : e = 0 ∨ (e = 1 ∧ N = M ∧ K = L ∧ M ⊓ center P ≤ L)

def Useful (p e : ℕ) (M N K L : Subgroup P) : Prop :=
  Layer p e M N K L ∧ (SLeFrat p P → L ≤ frattini P) ∧
    Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card L * p ^ e

lemma layer_exists [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hM : IsMaximum p M) :
    ∃ (N K L : Subgroup P) (e : ℕ), Useful p e M N K L := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : M < ⊤ := lt_top_iff_ne_top.mpr fun h => hn
    ⟨⟨fun x y => hM.1.1 x (h.symm ▸ mem_top _) y (h.symm ▸ mem_top _)⟩⟩
  have hz : (M ⊓ center P).Normal := by
    simpa only [coe_top, centralizer_univ] using
      central_part_normal hp hM (N := ⊤) le_top
  have hs : SLeFrat p P → M ⊓ center P ≤ frattini P :=
    fun h x hx => h x hx.2 (hM.1.2 x hx.1)
  by_cases hc : M ≤ center P
  · have : M.Normal := inf_eq_left.mpr hc ▸ hz
    obtain ⟨K, hmk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP ht
    refine ⟨⊤, K, M, 0, ⟨le_top, hk.le, hmk, le_rfl, inferInstance, hkN, inferInstance,
      hc.trans (center_le_centralizer _), hindex, Or.inl rfl⟩, ?_, ?_⟩
    · exact fun h x hx => hs h ⟨hx, hc hx⟩
    · rw [pow_zero, mul_one]
      exact card_le_of_le inf_le_left
  by_cases hφ : SLeFrat p P → M ≤ frattini P
  · let N := normalClosure (M : Set P)
    have hmn : M ≤ N := le_normalClosure
    by_cases he : M = N
    · have : M.Normal := he.symm ▸ (inferInstance : N.Normal)
      have hlt : M ⊓ center P < M :=
        lt_of_le_of_ne inf_le_left (fun h => hc (inf_eq_left.mp h))
      obtain ⟨K, hsk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP hlt
      refine ⟨M, K, K, 1, ⟨le_rfl, hk.le, le_rfl, hk.le, inferInstance, hkN, hkN,
        ?_, hindex, Or.inr ⟨rfl, rfl, rfl, hsk⟩⟩, fun h => hk.le.trans (hφ h), ?_⟩
      · exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1.1 y hy x (hk.le hx)
      · rw [pow_one, Nat.mul_comm, ← hindex]
        exact card_le_of_le inf_le_left
    · let T := M ⊓ centralizer (N : Set P)
      have : T.Normal := central_part_normal hp hM hmn
      obtain ⟨K, htk, hk, hkN, hindex⟩ :=
        invariant_hyperplane hp hP (show T < N from lt_of_le_of_lt inf_le_left (lt_of_le_of_ne hmn he))
      have hmk : ¬ M ≤ K := fun h => hk.not_ge (normalClosure_le_normal h)
      refine ⟨N, K, T, 0, ⟨hmn, hk.le, htk, inf_le_left, inferInstance, hkN,
        inferInstance, inf_le_right, hindex, Or.inl rfl⟩, fun h => inf_le_left.trans (hφ h), ?_⟩
      rw [pow_zero, mul_one]
      exact card_le_of_le (centralizer_bound hM.1 (span_of_prime_index hp hmn hk.le hindex hmk))
  · obtain ⟨hS, hm⟩ := Classical.not_imp.mp hφ
    obtain ⟨x, hx, hxφ⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ frattini P from hm)
    have hex : ∃ K : Subgroup P, IsCoatom K ∧ x ∉ K := by
      by_contra h
      apply hxφ
      refine mem_iInf.mpr fun K => mem_iInf.mpr fun hK => ?_
      by_contra hxK
      exact h ⟨K, hK, hxK⟩
    obtain ⟨K, hk, hxk⟩ := hex
    have : K.Normal := ((Group.isNilpotent_of_finite_tfae (G := P)).out 0 2 rfl rfl).mp
      hP.isNilpotent K hk
    obtain ⟨J, hkj, hj, _, hindex⟩ := invariant_hyperplane hp hP (lt_top_iff_ne_top.mpr hk.1)
    have h : K = J := hkj.eq_or_lt.resolve_right fun h => hj.ne (hk.2 J h)
    subst J
    have hgen : M ⊔ K = ⊤ := hk.2 _ ⟨le_sup_right, fun h => hxk (h (mem_sup_left hx))⟩
    refine ⟨⊤, K, M ⊓ center P, 0, ⟨le_top, le_top, (hs hS).trans (frattini_le_coatom hk),
      inf_le_left, inferInstance, inferInstance, hz, inf_le_right.trans (center_le_centralizer _),
      hindex, Or.inl rfl⟩, hs, ?_⟩
    rw [pow_zero, mul_one]
    apply card_le_of_le
    simpa only [coe_top, centralizer_univ] using centralizer_bound hM.1 hgen

/-! ## Extension coordinates (all modules written multiplicatively until the resolution) -/

variable {W V : Type} [Group W] [Group V] {e : ℕ}

def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)

/-- Write `α = a + β v₀` and `c(x) = x v₀ - v₀` in the extra codimension-one case.
The last identity is the `L`-component of the cocycle equation for `α`. -/
def Enhanced (ρ : W →* MulAut V) (β : W → W → ZMod p) : Prop :=
  ∃ (c : W → V) (a : W → W → V),
    (∀ x y, c (x * y) = c x * ρ x (c y)) ∧
    (¬ ∃ u : V, ∀ x, c x * u = ρ x u) ∧
    ∀ x y z, a (x * y) z * a x y = ρ x (a y z) * a x (y * z) * c x ^ (β y z).val

def Solutions (ρ : W →* MulAut V) (β : W → W → ZMod p) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) = z.1 ^ (β x y).val * z.2 (x * y)}

structure Coordinates (M K : Subgroup P) (q : P →* W) (ρ : W →* MulAut L)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  onto : Function.Surjective q
  trivial : M ≤ q.ker
  zero : ∀ x ∈ K, q x = 1 ∧ coord x = 0
  unit : ∃ x, q x = 1 ∧ coord x = 1
  action : ∀ x (l : L), (ρ (q x) l : P) = x * l * x⁻¹
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)

lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs

lemma enhanced_of_module [Fact p.Prime] {A : Type} [CommGroup A]
    (i : V →* A) (hi : Function.Injective i) (f : A →* Line p)
    (hk : ∀ a, f a = 1 ↔ ∃ u, i u = a) (v : A) (hv : (f v).toAdd = 1) (hpv : v^p = 1)
    (ρ : W →* MulAut V) (π : W →* MulAut A)
    (he : ∀ x u, i (ρ x u) = π x (i u)) (hf : ∀ x a, f (π x a) = f a)
    (hfix : ∀ a, (∀ x, π x a = a) → f a = 1)
    (α : W → W → A) (β : W → W → ZMod p)
    (hα : ∀ x y z, α x y * α (x*y) z = π x (α y z) * α x (y*z))
    (hβ : ScalarClass β) (hfβ : ∀ x y, (f (α x y)).toAdd = β x y) :
    Enhanced ρ β := by
  have hexc (x : W) : ∃ c, i c * v = π x v := by
    obtain ⟨c, hc⟩ := (hk (π x v / v)).mp (by rw [map_div, hf, div_self'])
    exact ⟨c, by rw [hc, div_mul_cancel]⟩
  choose c hc using hexc
  have hexa (x y : W) : ∃ a, i a * v ^ (β x y).val = α x y := by
    have hz : f (α x y / v ^ (β x y).val) = 1 := by
      rw [map_div, map_pow, div_eq_one]
      apply Multiplicative.ext
      rw [hfβ, toAdd_pow, hv, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := (hk _).mp hz
    exact ⟨a, by rw [ha, div_mul_cancel]⟩
  choose a ha using hexa
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro x y
    apply hi
    apply mul_right_cancel (b := v)
    rw [hc, map_mul π, MulAut.mul_apply, ← hc y, map_mul, ← hc x, map_mul i, he]
    ac_rfl
  · rintro ⟨u,hu⟩
    have hz : f (v / i u) = 1 := hfix _ (fun x => by
      rw [map_div, ← hc, ← he, ← hu, map_mul, mul_div_mul_left_eq_div])
    rw [map_div, (hk _).mpr ⟨u, rfl⟩, div_one] at hz
    rw [hz, toAdd_one] at hv
    exact zero_ne_one hv
  · intro x y z
    apply hi
    have hsc := congrArg (fun t : ZMod p => v ^ t.val) (hβ.2 x y z)
    rw [scalar_add hpv, scalar_add hpv] at hsc
    have h := hα x y z
    rw [← ha, ← ha, ← ha, ← ha, map_mul, map_pow, ← hc, mul_pow] at h
    rw [map_mul, map_mul, map_mul, he, map_pow]
    apply mul_right_cancel (b := v ^ (β x y).val * v ^ (β (x*y) z).val)
    have shuffle (a b c d e : A) : a * (b * c) * (d * e) = a * d * b * (c * e) := by ac_rfl
    exact (show _ = i (a x y) * v ^ (β x y).val *
      (i (a (x*y) z) * v ^ (β (x*y) z).val) by ac_rfl).trans
      (h.trans (by rw [hsc]; exact shuffle _ _ _ _ _))

set_option maxHeartbeats 600000 in
/-- L2p4 §3: take a normalized transversal of `P/N` and the coordinate on the central
line `N/K`. When `K=L` and `N=M` as in the extra case, split off a vector over `1`;
no lift is fixed because `M ∩ Z(P) ≤ L`. -/
lemma extension_coordinates [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsElemAb p M) (d : Layer p e M N K L) :
    letI := d.nNorm
    ∃ (ρ : (P ⧸ N) →* MulAut L) (β : (P ⧸ N) → (P ⧸ N) → ZMod p) (coord : P → ZMod p),
      Coordinates M K (QuotientGroup.mk' N) ρ β coord ∧ ScalarClass β ∧
        (e = 1 → Enhanced ρ β) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn := d.nNorm
  have hk := d.kNorm
  have hl := d.lNorm
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have qone (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have hlt : K < N := lt_of_le_of_ne d.kN fun h =>
    (lt_mul_of_one_lt_left (Nat.card_pos (α := K)) hp.one_lt).ne
      ((congrArg (fun T : Subgroup P => Nat.card T) h).trans d.index)
  obtain ⟨f,honto,hf,hconj⟩ := invariant_character hp hP hlt
  have hker : K.subgroupOf N = f.ker := by
    apply eq_of_le_of_card_ge (fun x hx => hf x hx)
    rw [Nat.card_congr (subgroupOfEquivOfLe d.kN).toEquiv]
    have h := f.ker.index_mul_card
    rw [index_ker, MonoidHom.range_eq_top.mpr honto, card_top,
      show Nat.card (Line p) = p from Nat.card_zmod _, d.index] at h
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h).le
  obtain ⟨v,hv⟩ := honto (Multiplicative.ofAdd 1)
  have hex (w : P ⧸ N) : ∃ g, q g = w ∧ (w = 1 → g = 1) := by
    by_cases hw : w = 1
    · exact ⟨1,(map_one q).trans hw.symm, fun _ => rfl⟩
    obtain ⟨g,hg⟩ := hq w
    exact ⟨g,hg,fun h => (hw h).elim⟩
  choose t ht h1 using hex
  have ht1 := h1 1 rfl
  let α (x y : P ⧸ N) : N := ⟨t x * t y * (t (x*y))⁻¹, (qone _).mp (by
    rw [map_mul, map_mul, map_inv, ht, ht, ht, mul_inv_cancel])⟩
  have hα (x y z) : α x y * α (x*y) z =
      MulAut.conjNormal (t x) (α y z) * α x (y*z) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, α, MulAut.conjNormal_apply, mul_assoc]
    group
  let β (x y) := (f (α x y)).toAdd
  have hb : ScalarClass β := by
    constructor
    · intro x
      have hleft : α 1 x = 1 := Subtype.ext (by simp [α,ht1])
      have hright : α x 1 = 1 := Subtype.ext (by simp [α,ht1])
      simp [β, hleft, hright]
    · intro x y z
      have h := congrArg f (hα x y z)
      rw [map_mul, map_mul, hconj] at h
      exact congrArg Multiplicative.toAdd h
  have hact : N ≤ (MulAut.conjNormal (H := L) : P →* MulAut L).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro u
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
      (mem_centralizer_iff.mp (d.central u.property) x hx))
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) hact
  have hr (x) : ρ x = MulAut.conjNormal (H := L) (t x) :=
    congrArg ρ (ht x).symm
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (qone _).mp (by
    rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x) := (f (n x)).toAdd
  have nc (x : N) : n x = x := Subtype.ext (by simp [n,(qone _).mpr x.property,ht1])
  refine ⟨ρ, β, coord, ⟨hq, fun x hx => (qone _).mpr (d.mN hx), ?_,
    ⟨v, (qone _).mpr v.property, by simp [coord, nc, hv]⟩, fun _ _ => rfl, ?_⟩, hb, ?_⟩
  · intro x hx
    have hx' := (qone _).mpr (d.kN hx)
    refine ⟨hx', toAdd_eq_zero.mpr (hf _ ?_)⟩
    simpa [n,hx',ht1] using hx
  · intro x y
    have he : n (x*y) = n x * MulAut.conjNormal (t (q x)) (n y) * α (q x) (q y) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, n, MulAut.conjNormal_apply, α, map_mul]
      group
    simp only [coord, β, he, map_mul, hconj, toAdd_mul]
    rfl
  · intro h
    obtain ⟨_,hne,hke,hs⟩ := d.extra.resolve_left (by omega)
    have hcomm (x y : N) : x*y = y*x := Subtype.ext (hM.1 _ (hne ▸ x.property) _ (hne ▸ y.property))
    let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
    let i := inclusion (d.lK.trans d.kN)
    have hker' (a : N) : f a = 1 ↔ ∃ u, i u = a := by
      rw [← MonoidHom.mem_ker, ← hker]
      constructor
      · intro ha
        exact ⟨⟨a,hke ▸ (show a.val ∈ K from ha)⟩,rfl⟩
      · rintro ⟨u,rfl⟩
        exact d.lK u.property
    have ha : N ≤ (MulAut.conjNormal (H := N) : P →* MulAut N).ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
        (congrArg Subtype.val (hcomm ⟨x,hx⟩ a)))
    let π := QuotientGroup.lift N (MulAut.conjNormal (H := N)) ha
    have hπ (x) : π x = MulAut.conjNormal (H := N) (t x) :=
      congrArg π (ht x).symm
    have hfix (a : N) (hfa : ∀ x, π x a = a) : f a = 1 := by
      apply hf
      apply (hs.trans d.lK)
      refine ⟨hne ▸ a.property, mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp ?_⟩
      exact congrArg Subtype.val (hfa (q g))
    refine enhanced_of_module i (inclusion_injective _) f hker' v
      (congrArg Multiplicative.toAdd hv) (Subtype.ext (by simpa using hM.2 _ (hne ▸ v.property)))
      ρ π ?_ ?_ hfix α β ?_ hb (fun _ _ => rfl)
    · intro x u
      rw [hr, hπ]
      rfl
    · intro x a
      rw [hπ, hconj]
    · intro x y z
      rw [hπ, hα]

lemma cocycle_shift (hlk : L ≤ K) (c : P → L) (hK : ∀ x ∈ K, c x = 1)
    (hM : ∀ m ∈ M, (c m : P) ∈ center P)
    (h : ∀ x y, (c (x * y) : P) = (c x : P) * (x * (c y : P) * x⁻¹)) :
    ∃ a : shifts M K L, ∀ x, a.val x = (c x : P) * x := by
  have fix (l : L) (x : P) : (c ((l : P) * x) : P) * ((l : P) * x) = l * ((c x : P) * x) := by
    rw [h, hK _ (hlk l.property), Subgroup.coe_one, one_mul]
    group
  let a : MulAut P :=
    { toFun := fun x => (c x : P) * x
      invFun := fun x => (c x : P)⁻¹ * x
      left_inv := by
        intro x
        have hc : (c ((c x : P) * x) : P) = (c x : P) * c x * (c x : P)⁻¹ := by
          rw [h, hK _ (hlk (c x).property), Subgroup.coe_one, one_mul]
        dsimp only
        rw [hc]
        group
      right_inv := by
        intro x
        simpa using fix (c x)⁻¹ x
      map_mul' := by
        intro x y
        rw [h]
        group }
  refine ⟨⟨a, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    change (c x : P) * x = x
    rw [hK x hx, Subgroup.coe_one, one_mul]
  · intro x
    change (c x : P) * x * x⁻¹ ∈ L
    rw [mul_inv_cancel_right]
    exact (c x).property
  · intro m hm
    change MulAut.conj m * a = a * MulAut.conj m
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, show a m = (c m : P) * m from rfl, mul_inv_rev, ← mul_assoc _ m⁻¹,
      mul_assoc (c m : P) m, mul_assoc (c m : P) (m * a x),
      ← mem_center_iff.mp (hM m hm) _, mul_inv_cancel_right]

lemma solutions_bound [Finite P] [Finite W] (hp : p.Prime) (hM : IsElemAb p M)
    (hlm : L ≤ M) (hlk : L ≤ K) {q : P →* W} {ρ : W →* MulAut L}
    {β : W → W → ZMod p} {coord : P → ZMod p} (hc : Coordinates M K q ρ β coord) :
    Nat.card (Solutions ρ β) ≤ Nat.card (shifts M K L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let c (z : Solutions ρ β) (x : P) := z.val.1 ^ (coord x).val * z.val.2 (q x)
  have build (z : Solutions ρ β) : ∃ a : shifts M K L, ∀ x, a.val x = (c z x : P) * x := by
    apply cocycle_shift hlk
    · intro x hx
      obtain ⟨hq, hcoord⟩ := hc.zero x hx
      simp [c, hq, hcoord, z.property.2.1]
    · intro m hm
      have hs : (z.val.1 : P) ∈ center P := by
        refine mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp ?_
        rw [← hc.action, z.property.1]
      simp only [c, MonoidHom.mem_ker.mp (hc.trivial hm), z.property.2.1, mul_one,
        Subgroup.coe_pow]
      exact (center P).pow_mem hs _
    · intro x y
      rw [← hc.action, ← Subgroup.coe_mul]
      apply congrArg Subtype.val
      have hs : z.val.1 ^ p = 1 := Subtype.ext (by simpa using hM.2 _ (hlm z.val.1.property))
      have comm (u v : L) : u * v = v * u :=
        Subtype.ext (hM.1 _ (hlm u.property) _ (hlm v.property))
      dsimp only [c]
      rw [hc.factor, scalar_add hs, scalar_add hs, map_mul q, map_mul (ρ (q x)),
        map_pow, z.property.1, mul_assoc, ← z.property.2.2]
      exact (show Commute (z.val.1 ^ (coord y).val) (z.val.2 (q x)) from
        comm _ _).mul_mul_mul_comm _ _
  choose a ha using build
  apply Nat.card_le_card_of_injective a
  intro z z' he
  have heq (x : P) : c z x = c z' x := by
    exact Subtype.ext (mul_right_cancel ((ha z x).symm.trans (by rw [he, ha])))
  obtain ⟨x, hx, hcoord⟩ := hc.unit
  have hs : z.val.1 = z'.val.1 := by
    simpa [c, hcoord, hx, z.property.2.1, z'.property.2.1, ZMod.val_one'' hp.ne_one] using heq x
  refine Subtype.ext (Prod.ext hs (funext fun w => ?_))
  obtain ⟨y, rfl⟩ := hc.onto w
  simpa [c, hs] using heq y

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
  constants : ∀ z, ∃ v, conv B v = fun _ => z
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)

section Linear
variable {k X Y Z : Type} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [Finite X] [Finite Y]

/-- A first-order deformation suffices: `C = B T + V D` maps `ker D` injectively
into `range B`. At equal dimensions both inclusions in the count are equalities. -/
lemma rank_test (D : X →ₗ[k] Y) (B : Y →ₗ[k] Z) (C : X →ₗ[k] Z)
    (hi : Function.Injective C) (hzero : ∀ x, B (D x) = 0)
    (hl : ∀ x, D x = 0 → C x ∈ LinearMap.range B) :
    Module.finrank k X ≤ Module.finrank k Y ∧
      (Module.finrank k X = Module.finrank k Y →
        (∀ y, B y = 0 → ∃ x, D x = y) ∧ (∀ x, C x ∈ LinearMap.range B → D x = 0)) := by
  let T := C.comp (LinearMap.ker D).subtype
  have ht : LinearMap.range T ≤ LinearMap.range B := by
    rintro _ ⟨x,rfl⟩
    exact hl _ x.property
  have hd : LinearMap.range D ≤ LinearMap.ker B := by
    rintro _ ⟨x,rfl⟩
    exact hzero x
  have eq := LinearMap.finrank_range_of_inj (f := T) (hi.comp Subtype.val_injective)
  have h₁ := Submodule.finrank_mono ht
  have h₂ := Submodule.finrank_mono hd
  have h₃ := D.finrank_range_add_finrank_ker
  have h₄ := B.finrank_range_add_finrank_ker
  refine ⟨by omega, fun he => ?_⟩
  have et := Submodule.eq_of_le_of_finrank_eq ht (by omega)
  have ed := Submodule.eq_of_le_of_finrank_eq hd (by omega)
  constructor
  · intro y hy
    change y ∈ LinearMap.range D
    rw [ed]
    exact hy
  · intro x hx
    rw [← et] at hx
    obtain ⟨u,hu⟩ := hx
    rw [← show u.val = x from hi hu]
    exact u.property
end Linear

noncomputable def con (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' := by intro x y; funext t; simp [conv, Finset.sum_add_distrib]
  map_smul' := by intro a x; funext t; simp [conv, Finset.smul_sum]

noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) := ∑ a, β a t • D a (u (a*t))

noncomputable def firstOrder (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : (W → Col p r) →ₗ[ZMod p] (W → Col p j) where
  toFun u t := ∑ b, ∑ a, β a b • B b (D a (u (a*(b*t))))
  map_add' := by intro x y; funext t; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _

lemma firstOrder_eq (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    firstOrder β D B u = twist β B (conv D u) + conv B (twist β D u) := by
  funext t
  have hz := congrFun (hc.zero (fun a => β a t • u (a * t))) 1
  simp only [conv, mul_one, map_sum, map_smul, Pi.zero_apply, mul_assoc] at hz
  rw [Pi.add_apply, ← sub_zero (_ + _), ← hz]
  simp only [firstOrder, LinearMap.coe_mk, AddHom.coe_mk, twist, conv,
    map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← add_smul, ← sub_smul, ← hβ.2, add_sub_cancel_right]

omit [Fintype W] in
lemma fixed_kernel [Fact p.Prime] (hW : IsPGroup p W) {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] (π : W → X →ₗ[ZMod p] X)
    (h1 : ∀ x, π 1 x = x) (hm : ∀ g h x, π (g*h) x = π g (π h x))
    (S : Submodule (ZMod p) X) (hs : ∀ g, ∀ x ∈ S, π g x ∈ S)
    (h : ∀ x ∈ S, (∀ g, π g x = x) → x = 0) : ∀ x ∈ S, x = 0 := by
  intro x hx
  by_contra hne
  have : Nontrivial S := ⟨⟨x, hx⟩, 0, fun e => hne (congrArg Subtype.val e)⟩
  let : MulAction W S :=
    { smul g x := ⟨π g x, hs g _ x.property⟩
      one_smul x := Subtype.ext (h1 _)
      mul_smul g h x := Subtype.ext (hm _ _ _) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hv0⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hd
    (a := 0) (fun g => Subtype.ext (map_zero (π g)))
  exact hv0 (Subtype.ext (h v v.property (fun g => congrArg Subtype.val (hv g))).symm)

omit [Fintype W] in
lemma embed_regular [Fact p.Prime] (hW : IsPGroup p W) {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] (π : W → X →ₗ[ZMod p] X)
    (h1 : ∀ x, π 1 x = x) (hm : ∀ g h x, π (g*h) x = π g (π h x)) :
    ∃ (r : ℕ) (i : X →ₗ[ZMod p] (W → Col p r)), Function.Injective i ∧
      (∀ z, ∃ x, i x = fun _ => z) ∧ (∀ g x t, i (π g x) t = i x (t*g)) := by
  let S : Submodule (ZMod p) X :=
    { carrier := {x | ∀ g, π g x = x}
      zero_mem' := fun g => map_zero _
      add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
      smul_mem' := fun a x hx g => by rw [map_smul, hx g] }
  let r := Module.finrank (ZMod p) S
  let e : S ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) S).equivFun
  obtain ⟨b, hb⟩ := e.toLinearMap.exists_extend
  have bs (x : S) : b x = e x := DFunLike.congr_fun hb x
  let i : X →ₗ[ZMod p] (W → Col p r) := LinearMap.pi fun t => b.comp (π t)
  have eq (g : W) (x : X) (t : W) : i (π g x) t = i x (t*g) :=
    congrArg b (hm t g x).symm
  refine ⟨r, i, (injective_iff_map_eq_zero i).mpr ?_, ?_, eq⟩
  · refine fixed_kernel hW π h1 hm (LinearMap.ker i) ?_ ?_
    · intro g x hx
      exact LinearMap.mem_ker.mpr (funext fun t =>
        (eq g x t).trans (congrFun (LinearMap.mem_ker.mp hx) (t*g)))
    · intro x hx hf
      have hz : b (π 1 x) = 0 := congrFun (LinearMap.mem_ker.mp hx) 1
      rw [h1] at hz
      exact congrArg Subtype.val (e.injective (show e ⟨x,hf⟩ = e 0 by
        rw [← bs, map_zero]; exact hz))
  · intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    exact ⟨x, funext fun t => (congrArg b (x.property t)).trans (bs x)⟩

lemma next_regular [Fact p.Prime] (hW : IsPGroup p W)
    (S : Submodule (ZMod p) (W → Col p r))
    (hs : ∀ x, ∀ u ∈ S, (fun t => u (t*x)) ∈ S) (hc : ∀ z, (fun _ => z) ∈ S) :
    ∃ (h : ℕ) (D : Coeff W p r h), (∀ z, ∑ a, D a z = 0) ∧
      (∀ u, conv D u = 0 ↔ u ∈ S) ∧ (∀ z, ∃ u, conv D u = fun _ => z) := by
  classical
  let π (x : W) : (W → Col p r) →ₗ[ZMod p] (W → Col p r) :=
    { toFun := fun u t => u (t*x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let σ (x : W) := S.mapQ S (π x) (fun u hu => hs x u hu)
  have h1 (u) : σ 1 u = u := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show π 1 v = v from funext fun t => congrArg v (mul_one t))
  have hm (g h u) : σ (g*h) u = σ g (σ h u) := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show π (g*h) v = π g (π h v) from
      funext fun t => congrArg v (mul_assoc t g h).symm)
  obtain ⟨h,i,hi,hconst,he⟩ := embed_regular hW σ h1 hm
  let b : (W → Col p r) →ₗ[ZMod p] Col p h :=
    (LinearMap.proj 1).comp (i.comp S.mkQ)
  let D : Coeff W p r h := fun a => b.comp (LinearMap.single _ (fun _ : W => Col p r) a)
  have hD (u) : conv D u = i (S.mkQ u) := by
    funext t
    change (∑ a, b (Pi.single a ((π t u) a))) = _
    rw [← map_sum, Finset.univ_sum_single]
    change i (σ t (S.mkQ u)) 1 = _
    rw [he, one_mul]
  have hk (u) : conv D u = 0 ↔ u ∈ S := by
    rw [hD, ← map_zero i, hi.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨h, D, fun z => ?_, hk, fun z => ?_⟩
  · exact congrFun ((hk _).mpr (hc z)) 1
  · obtain ⟨v,hv⟩ := hconst z
    obtain ⟨u,rfl⟩ := S.mkQ_surjective v
    exact ⟨u,(hD u).trans hv⟩

/-- L2p4 §1: embed by the orbit of a retraction to fixed vectors and iterate twice
on the cokernels; every nonzero submodule of a finite `p`-group module has invariants. -/
lemma regular_resolution_linear {V : Type} [CommGroup V] [Finite V]
    [Fact p.Prime] [Module (ZMod p) (Additive V)] (hW : IsPGroup p W) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  let π (x : W) : Additive V →ₗ[ZMod p] Additive V :=
    ((ρ x).toMonoidHom.toAdditive).toZModLinearMap p
  have h1 (u : Additive V) : π 1 u = u := congrArg Additive.ofMul
    (show ρ 1 u.toMul = u.toMul by rw [map_one, MulAut.one_apply])
  have hm (x y : W) (u : Additive V) : π (x*y) u = π x (π y u) :=
    congrArg Additive.ofMul (DFunLike.congr_fun (map_mul ρ x y) u.toMul)
  obtain ⟨r,i,hi,hconst,heq⟩ := embed_regular hW π h1 hm
  obtain ⟨h,D,hD,hd,hcD⟩ := next_regular hW (LinearMap.range i) (by
    rintro x _ ⟨u,rfl⟩
    exact ⟨π x u, funext (heq x u)⟩) hconst
  obtain ⟨j,B,hB,hb,hcB⟩ := next_regular hW (LinearMap.range (con D)) (by
    rintro x _ ⟨u,rfl⟩
    refine ⟨fun t => u (t*x), funext fun t => ?_⟩
    simp [con, conv, mul_assoc]) hcD
  refine ⟨r,h,j,D,B,fun v => i (Additive.ofMul v),
    ⟨⟨hD,hB,fun u => (hb _).mpr ⟨u,rfl⟩⟩,hcB,fun v hv => (hb v).mp hv,?_,?_,?_,?_⟩⟩
  · intro u
    rw [hd]
    exact ⟨fun ⟨v,hv⟩ => ⟨v.toMul,hv⟩, fun ⟨v,hv⟩ => ⟨Additive.ofMul v,hv⟩⟩
  · exact fun x y h => congrArg Additive.toMul (hi h)
  · exact fun u v t => congrFun (map_add i (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x v t => heq x (Additive.ofMul v) t

lemma regular_resolution {V : Type} [CommGroup V] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive V) :=
    AddCommGroup.zmodModule (fun v => congrArg Additive.ofMul (he v.toMul))
  exact regular_resolution_linear hW ρ

lemma firstOrder_inj [Fact p.Prime] (hW : IsPGroup p W)
    {X : Type} [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (s : X →ₗ[ZMod p] Col p r) (hi : Function.Injective ((obstruction β D B).comp s))
    (C : (W → X) →ₗ[ZMod p] (W → Col p j))
    (he : ∀ u, C u = firstOrder β D B (fun t => s (u t))) : Function.Injective C := by
  let π (x : W) : (W → X) →ₗ[ZMod p] (W → X) :=
    { toFun := fun u t => u (t*x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply (injective_iff_map_eq_zero C).mpr
  refine fixed_kernel hW π (fun u => funext fun t => congrArg u (mul_one t))
    (fun g h u => funext fun t => congrArg u (mul_assoc t g h).symm)
    (LinearMap.ker C) ?_ ?_
  · intro g u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have hz := congrFun (LinearMap.mem_ker.mp hu) (t*g)
    simpa [he, firstOrder, π, mul_assoc] using hz
  · intro u hu hfix
    have hv (t : W) : u t = u 1 := by simpa [π] using congrFun (hfix t) 1
    have hz := congrFun (LinearMap.mem_ker.mp hu) 1
    have h0 : ((obstruction β D B).comp s) (u 1) = 0 := by
      simpa only [he, firstOrder, LinearMap.coe_mk, AddHom.coe_mk, hv, Pi.zero_apply,
        obstruction, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using hz
    exact funext fun t => (hv t).trans (hi (h0.trans (map_zero _).symm))

def Boundary (β : W → W → ZMod p) (s : Col p r) (f : W → W → Col p r) : Prop :=
  ∀ x y t, f x t + f y (t * x) - f (x * y) t = β x y • s

lemma boundary_twist (hs : ∀ z, ∃ v, conv D v = fun _ => z) {s : Col p r} {f : W → W → Col p r}
    (hf : Boundary β s f) (hD : ∀ x, conv D (f x) = 0) :
    twist β D (fun _ => s) ∈ LinearMap.range (con D) := by
  let u (x : W) := f x 1
  have step (b : W) : (∑ a, β a b • D a s) = conv D u 1 - conv D u b := by
    have eq (a : W) : β a b • D a s = D a (u a) + D a (f b a) - D a (u (a * b)) := by
      have hh := hf a b 1
      rw [one_mul] at hh
      simp only [← map_smul, ← hh, map_sub, map_add, u]
    have hz := congrFun (hD b) 1
    simp only [conv, mul_one, Pi.zero_apply] at hz
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, add_zero, conv, mul_one]
  obtain ⟨v, hv⟩ := hs (conv D u 1)
  refine ⟨v-u, ?_⟩
  rw [map_sub]
  exact funext fun t => (congrArg (· - conv D u t) (congrFun hv t)).trans (step t).symm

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

lemma conv_equation (D : Coeff W p r h) (f g l v : W → Col p r) (x t : W)
    (he : ∀ a, f a + g (a * x) - l a = v a) :
    conv D f t + conv D g (t * x) - conv D l t = conv D v t := by
  simp only [conv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← map_add,
    ← map_sub, ← mul_assoc, he]

lemma enhanced_witness [NeZero p] (R : Resolution ρ D B ι) (he : Enhanced ρ β) :
    ∃ (b : Col p h) (f : W → W → Col p r), b ≠ 0 ∧ Boundary β b (fun x => conv D (f x)) := by
  obtain ⟨c, a, hc, hnon, ha⟩ := he
  let u (x : W) := ι (c x) 1
  have hu (t x : W) : u (t * x) = u t + ι (c x) t := by
    dsimp only [u]
    rw [hc, R.mul, R.equivariant, one_mul]
  have hconst (t : W) : conv D u t = conv D u 1 := by
    have hzero := R.vanish (c t) 1
    simp only [conv, mul_one] at hzero
    simp only [conv, mul_one, hu, map_add, Finset.sum_add_distrib, hzero, add_zero]
  let f (x t : W) := ι (a t x) 1
  refine ⟨conv D u 1, f, ?_, ?_⟩
  · intro hb
    obtain ⟨l, hl⟩ := (R.exactD u).mp (funext fun t => (hconst t).trans hb)
    refine hnon ⟨l, fun x => R.inj (funext fun t => ?_)⟩
    rw [R.mul, R.equivariant, hl, hu, add_comm]
  · intro x y t
    let v (z : W) := ι (a x y) z + β x y • u z
    have eq (z : W) : f x z + f y (z * x) - f (x * y) z = v z := by
      have hh := congrArg (fun l => ι l 1) (ha z x y)
      rw [R.mul, R.mul, R.mul, R.equivariant, one_mul, R.power] at hh
      dsimp only [f, v, u]
      rw [add_comm, hh]
      abel
    rw [conv_equation D _ _ _ v x t eq, ← hconst t]
    have hz := R.vanish (a x y) t
    simp only [conv] at hz
    simp only [conv, v, map_add, map_smul, Finset.sum_add_distrib, hz, zero_add,
      Finset.smul_sum]

lemma obstruction_bound (hp : p.Prime) (hW : IsPGroup p W)
    (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    obsRank β D B + e ≤ h := by
  have : Fact p.Prime := ⟨hp⟩
  let U := obstruction β D B
  let X := LinearMap.range U
  obtain ⟨s, hs⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hs' (x : X) : U (s x) = x := congrArg Subtype.val (DFunLike.congr_fun hs x)
  have hi : Function.Injective (U.comp s) := fun x y h => Subtype.ext
    ((hs' x).symm.trans (h.trans (hs' y)))
  let S : (W → X) →ₗ[ZMod p] (W → Col p r) :=
    { toFun u t := s (u t)
      map_add' := fun u v => funext fun t => map_add s (u t) (v t)
      map_smul' := fun a u => funext fun t => map_smul s a (u t) }
  let C := (firstOrder β D B).comp S
  let D' := (con D).comp S
  have hC : Function.Injective C := firstOrder_inj hW s hi C (fun _ => rfl)
  have hc (u : W → X) : C u = twist β B (D' u) + con B (twist β D (S u)) :=
    firstOrder_eq R.toComplexPair hβ _
  have test := rank_test D' (con B) C hC (fun u => R.zero (S u)) (by
    intro u hu
    rw [hc, hu, show twist β B 0 = 0 by funext t; simp [twist], zero_add]
    exact LinearMap.mem_range_self _ _)
  have hdim : Module.finrank (ZMod p) (W → X) = Fintype.card W * obsRank β D B := by
    rw [Module.finrank_pi_fintype]
    simp [X, U, obsRank]
  have hdim' : Module.finrank (ZMod p) (W → Col p h) = Fintype.card W * h := by
    rw [Module.finrank_pi_fintype]
    simp [Col]
  rw [hdim, hdim'] at test
  have hle := Nat.le_of_mul_le_mul_left test.1 Fintype.card_pos
  rcases he with rfl | rfl
  · exact hle
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨sur, ker⟩ := test.2 (by rw [heq])
    obtain ⟨b, f, hb, hf⟩ := enhanced_witness R (hplus rfl)
    obtain ⟨u, hu⟩ := sur (fun _ => b) (funext fun _ => R.augB b)
    have hz : D' u = 0 := ker u (by
      rw [hc, hu]
      exact (LinearMap.range (con B)).add_mem (boundary_twist R.constants hf (fun x => R.zero _))
        (LinearMap.mem_range_self _ _))
    exact hb (congrFun (hu.symm.trans hz) 1)

/-! ## Solving the obstruction and counting lifts

`potential` is `v` in L2p4 §1. For each obstruction-kernel vector we can
choose the constant offset of `v` freely, then vary a lift through `D` by
an arbitrary element of `V`. Remembering the value of that lift at `1`
removes the ambiguity of a constant function. -/

noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s

lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]

lemma lift_potential (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : LinearMap.ker (obstruction β D B)) (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s.val t + b := by
  let v := potential β D s.val
  have h1 : conv B v 1 = 0 := by
    have hz := LinearMap.mem_ker.mp s.property
    simpa only [conv, v, potential, mul_one, map_sum, map_smul, obstruction,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply] using hz
  have hv (x : W) : conv B v x = 0 := by
    have hz := congrFun (R.zero (fun z => β z x • s.val)) 1
    change (∑ a, B a (conv D (fun z => β z x • s.val) (a * 1))) = 0 at hz
    simp only [mul_one, potential_diff R.toComplexPair hβ, map_sub, Finset.sum_sub_distrib] at hz
    simp only [conv, mul_one] at h1
    exact (sub_eq_zero.mp hz).trans h1
  have h : conv B (fun t => v t + b) = 0 := by
    funext t
    simpa only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, Pi.zero_apply] using hv t
  obtain ⟨u, hu⟩ := R.exactB _ h
  exact ⟨u, congrFun hu⟩

lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + b) :
    ∃ z : Solutions ρ β, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t - (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_sub, Finset.sum_sub_distrib, mul_assoc]
      _ = 0 := by rw [potential_diff R.toComplexPair hβ, hu, hu, add_sub_add_right_eq_sub,
        sub_self]
  choose g hg using fun x => (R.exactD _).mp (hker x)
  have hsol : Boundary β s f := by
    intro x y t
    have h : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    calc
      _ = β t x • s + β (t * x) y • s - β t (x * y) • s := by
        dsimp only [f]
        rw [mul_assoc]
        abel
      _ = _ := by rw [h, add_sub_cancel_right]
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.equivariant, R.power, hl, hg, hg, hg]
    exact sub_eq_iff_eq_add.mp (hsol x y t)

lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Solutions ρ β) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  choose w hw using lift_potential R hβ
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t = potential β D x.1.val t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X => solution_of_lift R hβ x.1.val x.2.1 (u x) (hu x)
  let F (x : X) : Solutions ρ β × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact hh.symm)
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
  have : Finite (Solutions ρ β) := by unfold Solutions; infer_instance
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard

lemma solutions_lower [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (hexp : ∀ u : V, u ^ p = 1)
    (hβ : ScalarClass β) (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    Nat.card V * p ^ e ≤ Nat.card (Solutions ρ β) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { ‹Group V› with mul_comm := hc }
  obtain ⟨r, h, j, D, B, ι, R⟩ := regular_resolution hp hW hexp ρ
  have hr := obstruction_bound hp hW R hβ he hplus
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  have hle := lift_count R hβ
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos r)
  refine le_trans ?_ hle
  rw [mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.mul_comm _ (Nat.card V)]
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hp.one_lt.le (by omega))

end Regular

lemma rank_mono_strong [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  obtain ⟨M, hM⟩ := maximum_exists (P := P) hp
  obtain ⟨N, K, L, e, d, hφ, hc⟩ := layer_exists hp hP hn hM
  have := d.nNorm
  let _ := Fintype.ofFinite (P ⧸ N)
  obtain ⟨ρ, β, coord, hm, hβ, hplus⟩ := extension_coordinates hp hP hM.1 d
  have he : e = 0 ∨ e = 1 := d.extra.imp_right And.left
  have comm (x y : L) : x * y = y * x :=
    Subtype.ext (hM.1.1 _ (d.lM x.property) _ (d.lM y.property))
  have exp (x : L) : x ^ p = 1 := Subtype.ext (by simpa using hM.1.2 _ (d.lM x.property))
  exact inner_product hM d.lM d.lK hφ (hc.trans
    ((solutions_lower hp (hP.to_quotient N) comm exp hβ he hplus).trans
      (solutions_bound hp hM.1 d.lM d.lK hm)))

/-! ## The extra direct factor (L2p4 §5) -/

/-- Burnside basis theorem, two-dimensional consequence (L2p4 §5).
A nonabelian finite `p`-group has two independent characters trivial on `Φ(P)`. -/
lemma two_characters [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ q : P →* Line p × Line p, Function.Surjective q ∧ frattini P ≤ q.ker := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (IsMulCommutative.of_comm fun _ _ => h.elim _ _)
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  obtain ⟨f,hf⟩ := primeQuotient hP hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨M,hm,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩).isMulCommutative).elim
  have := hP.isNilpotent
  have : M.Normal := NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have : Nontrivial (P ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  obtain ⟨g,hg'⟩ := primeQuotient (hP.to_quotient M) hc
  let b := g.comp (QuotientGroup.mk' M)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective M)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  have hbot : IsCoatom (⊥ : Subgroup (Line p)) := by
    refine ⟨bot_ne_top, fun K hK => ?_⟩
    apply eq_top_iff.mpr
    obtain ⟨z,hz,hne⟩ := Set.not_subset.mp
      (show ¬ (K : Set (Line p)) ⊆ (⊥ : Subgroup (Line p)) from hK.not_ge)
    intro y _
    exact zpowers_le.mpr hz (mem_zpowers_of_prime_card hc (fun h => hne (mem_bot.mpr h)))
  refine ⟨f.prod b, ?_, fun z hz => Prod.ext (mem_bot.mp
    (frattini_le_coatom (isCoatom_comap_of_surjective hf hbot) hz : f z ∈ (⊥ : Subgroup _)))
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hb hbot) hz :
      b z ∈ (⊥ : Subgroup _)))⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]

section Shears
variable {H B : Type} [Group H] [CommGroup B]

def shearSpace (p : ℕ) (H B : Type) [Group H] [CommGroup B] : Subgroup (H →* B) where
  carrier := {f | frattini H ≤ f.ker ∧ ∀ x, f x ^ p = 1}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · rw [MonoidHom.mul_apply, MonoidHom.mem_ker.mp (hf.1 hx),
        MonoidHom.mem_ker.mp (hg.1 hx), one_mul]
    · rw [MonoidHom.mul_apply, mul_pow, hf.2 x, hg.2 x, one_mul]
  inv_mem' := by
    intro f hf
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · rw [MonoidHom.inv_apply, MonoidHom.mem_ker.mp (hf.1 hx), inv_one]
    · rw [MonoidHom.inv_apply, inv_pow, hf.2 x, inv_one]

lemma shear_elem : IsElemAb p (shearSpace p H B) := by
  refine ⟨fun x _ y _ => mul_comm x y, fun f hf => MonoidHom.ext fun x => ?_⟩
  rw [MonoidHom.pow_apply, hf.2, MonoidHom.one_apply]

lemma shear_count [Finite H] [Finite B] [Nontrivial B] (hp : p.Prime)
    (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hB : IsPGroup p B) :
    p ^ eaRank p B < Nat.card (shearSpace p H B) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq, hk⟩ := two_characters hp hH hn
  obtain ⟨T, ht⟩ := maximum_exists (P := B) hp
  have hpos : 1 < Nat.card T := by
    obtain ⟨k, hk, he⟩ := hB.nontrivial_iff_card.mp (inferInstance : Nontrivial B)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := B) p
      (he.symm ▸ dvd_pow_self p hk.ne')
    have h : IsElemAb p (zpowers x) := by
      refine ⟨fun a _ b _ => mul_comm a b, fun y hy => ?_⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (hx ▸ orderOf_dvd_of_mem_zpowers hy)
    have hle := card_bound hp h
    rw [Nat.card_zpowers, hx, ← ht.2] at hle
    exact hp.one_lt.trans_le hle
  let f (z : T × T) : H →* B :=
    { toFun := fun x => z.1.val ^ (q x).1.toAdd.val * z.2.val ^ (q x).2.toAdd.val
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul,
          scalar_add (ht.1.2 _ z.1.property), scalar_add (ht.1.2 _ z.2.property)]
        ac_rfl }
  have mem (z : T × T) : f z ∈ shearSpace p H B := by
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · simp [f, MonoidHom.mem_ker.mp (hk hx)]
    · exact ht.1.2 _ (T.mul_mem (T.pow_mem z.1.property _) (T.pow_mem z.2.property _))
  have hinj : Function.Injective (fun z : T × T => (⟨f z, mem z⟩ : shearSpace p H B)) := by
    intro z z' he
    obtain ⟨x, hx⟩ := hq (Multiplicative.ofAdd 1, 1)
    obtain ⟨y, hy⟩ := hq (1, Multiplicative.ofAdd 1)
    have h : f z = f z' := congrArg (fun g : shearSpace p H B => g.val) he
    apply Prod.ext <;> apply Subtype.ext
    · simpa [f, hx, ZMod.val_one'' hp.ne_one] using DFunLike.congr_fun h x
    · simpa [f, hy, ZMod.val_one'' hp.ne_one] using DFunLike.congr_fun h y
  have : Finite (H →* B) :=
    Finite.of_injective (fun f : H →* B => (f : H → B)) DFunLike.coe_injective
  refine lt_of_lt_of_le ?_ (Nat.card_le_card_of_injective _ hinj)
  rw [← ht.2, Nat.card_prod]
  simpa using Nat.mul_lt_mul_of_pos_left hpos (Nat.card_pos (α := T))

def combine {A : Subgroup (MulAut H)} (hf : FixesCharacters A) :
    A × shearSpace p H B →* MulAut (H × B) where
  toFun z :=
    { toFun := fun x => (z.1.val x.1, z.2.val x.1 * x.2)
      invFun := fun x => (z.1.val⁻¹ x.1, (z.2.val (z.1.val⁻¹ x.1))⁻¹ * x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Prod.mk_mul_mk]
        congr 1
        ac_rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change ((1 : MulAut H) x.1, (1 : H →* B) x.1 * x.2) = x
    simp
  map_mul' := by
    intro z w
    apply MulEquiv.ext
    intro x
    change (z.1.val (w.1.val x.1), (z.2.val x.1 * w.2.val x.1) * x.2) =
      (z.1.val (w.1.val x.1), z.2.val (w.1.val x.1) * (w.2.val x.1 * x.2))
    rw [hf B z.2.val z.2.property.1 _ w.1.property, mul_assoc]

lemma combine_injective {A : Subgroup (MulAut H)} (hf : FixesCharacters A) :
    Function.Injective (combine (p := p) (B := B) hf) := by
  intro z w h
  have hh (x : H) : (z.1.val x, z.2.val x * (1 : B)) = (w.1.val x, w.2.val x * 1) :=
    DFunLike.congr_fun h (x, 1)
  refine Prod.ext (Subtype.ext (MulEquiv.ext fun x => (Prod.mk.inj (hh x)).1))
    (Subtype.ext (MonoidHom.ext fun x => ?_))
  exact mul_right_cancel (Prod.mk.inj (hh x)).2

lemma strict_reduced [Finite H] [Finite B] [Nontrivial B] (hp : p.Prime)
    (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hs : SLeFrat p H) (hB : IsPGroup p B) :
    eaRank p (H × B) < eaRank p (MulAut (H × B)) := by
  obtain ⟨A, ha, hc, hf⟩ := rank_mono_strong hp hH hn
  let f := combine (p := p) (B := B) (hf hs)
  have hi : Function.Injective f := combine_injective (hf hs)
  have hle := card_bound hp (elem_range f ha shear_elem)
  rw [Nat.card_congr (MonoidHom.ofInjective hi).toEquiv.symm, Nat.card_prod] at hle
  rw [rank_prod hp]
  apply (pow_lt_pow_iff_right₀ hp.one_lt).mp
  rw [pow_add]
  refine lt_of_lt_of_le ?_ hle
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (shear_count hp hH hn hB) (pow_pos hp.pos _))
    (Nat.mul_le_mul_right _ hc)

end Shears

/-! A central order-`p` element outside `Φ` splits off. This is the proved
`split_central` argument of PGroupSketch, retaining the strict size decrease. -/

lemma split_disjoint [Finite P] (hp : p.Prime) {z : P} (hzp : z ^ p = 1)
    {H : Subgroup P} (hzH : z ∉ H) : Disjoint H (zpowers z) := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : z ≠ 1 := fun h => hzH (h ▸ one_mem _)
  have hcard := (Nat.card_zpowers z).trans (orderOf_eq_prime hzp hz1)
  have hle : H ⊓ zpowers z ≤ zpowers z := inf_le_right
  have hdvd := card_dvd_of_le hle
  rw [hcard, Nat.dvd_prime hp] at hdvd
  rcases hdvd with h | h
  · exact disjoint_iff.mpr (eq_bot_of_card_eq _ h)
  · have heq := eq_of_le_of_card_ge hle (hcard.trans h.symm).le
    have hz : z ∈ H ⊓ zpowers z := heq.symm ▸ mem_zpowers z
    exact (hzH hz.1).elim

lemma split_smaller [Finite P] (hp : p.Prime) {z : P} (hz : z ∈ center P)
    (hzp : z ^ p = 1) (hzf : z ∉ frattini P) :
    ∃ H : Subgroup P, Nat.card H < Nat.card P ∧ Nonempty (P ≃* H × zpowers z) := by
  have hex : ∃ H : Subgroup P, IsCoatom H ∧ z ∉ H := by
    by_contra h
    apply hzf
    refine mem_iInf.mpr fun H => mem_iInf.mpr fun hH => ?_
    by_contra hzH
    exact h ⟨H, hH, hzH⟩
  obtain ⟨H, hH, hzH⟩ := hex
  have hcomm : ∀ x y, Commute (H.subtype x) ((zpowers z).subtype y) :=
    fun x y => mem_center_iff.mp (zpowers_le.mpr hz y.property) x
  let f := H.subtype.noncommCoprod (zpowers z).subtype hcomm
  refine ⟨H, ?_, ⟨(MulEquiv.ofBijective f ⟨mul_injective_of_disjoint
    (split_disjoint hp hzp hzH), ?_⟩).symm⟩⟩
  · exact lt_of_not_ge (fun h => hH.1 (eq_of_le_of_card_ge le_top (by simpa using h)))
  · apply MonoidHom.range_eq_top.mp
    refine (MonoidHom.noncommCoprod_range _ _ hcomm).trans ?_
    rw [range_subtype, range_subtype]
    exact hH.2 _ ⟨le_sup_left, fun h => hzH (h (mem_sup_right (mem_zpowers z)))⟩

lemma strict_transport [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  by_cases hs : SLeFrat p H
  · have hh := (hP.of_equiv e).of_injective (MonoidHom.inl H B) (fun _ _ h => congrArg Prod.fst h)
    have hb := (hP.of_equiv e).of_injective (MonoidHom.inr H B) (fun _ _ h => congrArg Prod.snd h)
    have hnc : ¬ IsMulCommutative H := by
      intro h
      refine hn (IsMulCommutative.of_comm fun x y => e.injective ?_)
      rw [map_mul, map_mul]
      exact Prod.ext (mul_comm' _ _) (hB _ _)
    let _ : CommGroup B := { ‹Group B› with mul_comm := hB }
    rw [rank_congr e, rank_congr (MulAut.congr e)]
    exact strict_reduced hp hh hnc hs hb
  · unfold SLeFrat at hs
    push Not at hs
    obtain ⟨z, hz, hpz, hφ⟩ := hs
    obtain ⟨T, ht, ⟨u⟩⟩ := split_smaller hp hz hpz hφ
    let v : P ≃* T × (zpowers z × B) :=
      e.trans ((u.prodCongr (MulEquiv.refl B)).trans MulEquiv.prodAssoc)
    have hcomm : ∀ x y : zpowers z × B, x * y = y * x := by
      intro x y
      exact Prod.ext (Subtype.ext (mem_center_iff.mp (zpowers_le.mpr hz y.1.property) x.1))
        (hB _ _)
    exact strict_transport hp hP hn v hcomm
termination_by Nat.card H
decreasing_by exact ht

end StrictLift

variable {p : ℕ} {P : Type} [Group P]

/-- L2p4 §5: absorb split central lines until the remaining nonabelian factor
has all its central elements of order `p` in the Frattini subgroup. -/
theorem rank_strict_of_abelian_factor [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  exact StrictLift.strict_transport hp hP hn e hB

end PG
end MO27861Skel
