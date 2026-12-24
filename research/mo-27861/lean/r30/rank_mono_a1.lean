import Mathlib

/-! Elementary rank monotonicity, following L2p4 §§1–4.
The first-order argument below works directly over the prime field and replaces
both the cyclotomic lift and the reversed minor.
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

namespace RankLift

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

lemma central_hit [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] (hn : A ≠ ⊥) : A ⊓ center P ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  obtain ⟨k, hk, e⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp ha
  obtain ⟨x,hx,hnx⟩ := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    A (by rw [e]; exact dvd_pow_self p hk.ne') (a := 1) (fun _ => smul_one _)
  have hxc : (x : P) ∈ center P := by
    refine mem_center_iff.mpr fun g => ?_
    have e' : g * (x : P) * g⁻¹ = (x : P) := congrArg Subtype.val (hx (ConjAct.toConjAct g))
    exact mul_inv_eq_iff_eq_mul.mp e'
  intro h
  have hx' : (x : P) ∈ A ⊓ center P := ⟨x.property, hxc⟩
  rw [h, mem_bot] at hx'
  exact hnx (Subtype.ext hx'.symm)

lemma quotient_layer_size [Finite P] [K.Normal] (hkn : K ≤ N) :
    Nat.card N = Nat.card (N.map (QuotientGroup.mk' K)) * Nat.card K := by
  let q := QuotientGroup.mk' K
  have hi : (N.map q).index = N.index :=
    N.index_map_eq (QuotientGroup.mk'_surjective K) (by rwa [QuotientGroup.ker_mk'])
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N.index by rw [N.index_eq_card]; exact Nat.card_pos)
  change N.index * Nat.card N = N.index * (Nat.card (N.map q) * Nat.card K)
  rw [index_mul_card, ← mul_assoc, ← hi, index_mul_card, ← K.index_eq_card, index_mul_card]

/-- L2p4 §3. Choose a maximal proper normal intermediate group; the remaining
minimal normal factor has a central subgroup of order p, so equals it. -/
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ K : Subgroup P, L ≤ K ∧ K < N ∧ K.Normal ∧ Nat.card N = p * Nat.card K := by
  have : Fact p.Prime := ⟨hp⟩
  let s := {J : Subgroup P | L ≤ J ∧ J < N ∧ J.Normal}
  obtain ⟨K, ⟨hlk, hkn, kn⟩, hmax⟩ := s.toFinite.exists_maximal ⟨L, le_rfl, hlt, inferInstance⟩
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  have hker : q.ker = K := QuotientGroup.ker_mk' _
  let A := N.map q
  have an : A.Normal := Normal.map inferInstance q hq
  have ha : A ≠ ⊥ := by
    rw [Ne, show A = N.map q from rfl, Subgroup.map_eq_bot_iff, hker]
    exact hkn.not_ge
  have hQ := hP.to_quotient K
  let C := A ⊓ center (P ⧸ K)
  have hnt : Nontrivial C := (nontrivial_iff_ne_bot _).mpr (central_hit hp hQ A ha)
  obtain ⟨n, hn, hc⟩ := (hQ.to_subgroup C).nontrivial_iff_card.mp hnt
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let Z := (zpowers z).map C.subtype
  have hzp : Nat.card Z = p := by
    rw [show Z = (zpowers z).map C.subtype from rfl, card_map_of_injective C.subtype_injective,
      Nat.card_zpowers, hz]
  have hzc : Z ≤ C := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have zn : Z.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [mem_center_iff.mp (hzc hx).2, mul_inv_cancel_right]
    exact hx
  let J := Z.comap q
  have hkj : K ≤ J := hker ▸ Z.ker_le_comap q
  have hjn : J ≤ N := (comap_mono (hzc.trans inf_le_left)).trans
    (comap_map_eq_self (show q.ker ≤ N by rw [hker]; exact hkn.le)).le
  have hj : J = N := by
    by_contra h
    have hjk : J ≤ K := hmax (show J ∈ s from ⟨hlk.trans hkj, lt_of_le_of_ne hjn h,
      inferInstance⟩) hkj
    have he : Z = ⊥ := (map_comap_eq_self_of_surjective hq Z).symm.trans
      ((Subgroup.map_eq_bot_iff J).mpr (by rw [hker]; exact hjk))
    rw [he, card_bot] at hzp
    exact hp.one_lt.ne hzp
  refine ⟨K, hlk, hkn, kn, ?_⟩
  rw [quotient_layer_size hkn.le, ← hj, show J = Z.comap q from rfl,
    show QuotientGroup.mk' K = q from rfl, map_comap_eq_self_of_surjective hq, hzp]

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

lemma prime_layer [Finite P] [N.Normal] [K.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hkn : K ≤ N) (hi : Nat.card N = p * Nat.card K) :
    ∃ f : N →* Multiplicative (ZMod p), Function.Surjective f ∧
      (∀ x : N, f x = 1 ↔ x.val ∈ K) ∧ ∀ g : P, ∀ x : N, f (MulAut.conjNormal g x) = f x := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' K
  let A := N.map q
  have ha : Nat.card A = p := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
    ((quotient_layer_size hkn).symm.trans hi)
  have an : A.Normal := Normal.map inferInstance q (QuotientGroup.mk'_surjective K)
  have hc := central_hit hp (hP.to_quotient K) A (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ K) := by
    have hd : Nat.card ↥(A ⊓ center (P ⧸ K)) ∣ p := ha ▸ card_dvd_of_le inf_le_left
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left
      ((one_lt_card_iff_ne_bot _).mpr hc).ne'
    exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [ha, he]))
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (q.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  refine ⟨E.toMonoidHom.comp f, E.surjective.comp ?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x
    change E (f x) = 1 ↔ _
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff _
  · intro g x
    apply congrArg E
    apply Subtype.ext
    change q (g * x.val * g⁻¹) = q x.val
    have hx : q x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]

lemma extra_coordinates [Fact p.Prime] [M.Normal] [L.Normal] (hM : IsElemAb p M)
    (hlm : L ≤ M) (hz : M ⊓ center P ≤ L)
    {q : P →* W} (hq : q.ker = M) {ρ : W →* MulAut L}
    {β : W → W → ZMod p} {coord : P → ZMod p} (hc : Coordinates M L q ρ β coord)
    (hβ : ScalarClass β) (hzero : ∀ m ∈ M, coord m = 0 → m ∈ L)
    (t : W → P) (ht : ∀ x, q (t x) = x) (ht0 : ∀ x, coord (t x) = 0) :
    Enhanced ρ β := by
  let : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun x y => Subtype.ext (hM.1 _ x.property _ y.property) }
  let i : L →* M := Subgroup.inclusion hlm
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun x : M => x.val) h)
  have mem (x : P) : q x = 1 ↔ x ∈ M := by rw [← MonoidHom.mem_ker, hq]
  have qm (m : M) := (mem m).mpr m.property
  have left (m : M) (x : P) : coord (m * x) = coord m + coord x := by
    rw [hc.factor, qm, (hβ.1 _).1, add_zero]
  have right (m : M) (x : P) : coord (x * m) = coord x + coord m := by
    rw [hc.factor, qm, (hβ.1 _).2, add_zero]
  let T (x : W) : MulAut M := MulAut.conjNormal (t x)
  have act (x : W) (m : M) (g : P) (hg : q g = x) :
      (T x m : P) = g * m * g⁻¹ := by
    have hn : (t x)⁻¹ * g ∈ M := (mem _).mp (by rw [map_mul, map_inv, ht, hg, inv_mul_cancel])
    have he := congrArg (fun y => t x * y * g⁻¹) (hM.1 _ hn m m.property)
    change t x * (m : P) * (t x)⁻¹ = _
    simpa [mul_assoc] using he.symm
  have acti (x : W) (l : L) : i (ρ x l) = T x (i l) := by
    apply Subtype.ext
    change (ρ x l : P) = t x * (l : P) * (t x)⁻¹
    exact (congrArg (fun u => (ρ u l : P)) (ht x).symm).trans (hc.action _ _)
  have prod (x y : W) (m : M) : T (x * y) m = T x (T y m) := by
    apply Subtype.ext
    rw [act _ _ (t x * t y) (by rw [map_mul, ht, ht])]
    simp only [T, MulAut.conjNormal_apply, mul_inv_rev, mul_assoc]
  have inv (x : W) (m : M) : coord (T x m) = coord m := by
    have h := left (T x m) (t x)
    rw [show (T x m : P) * t x = t x * m from inv_mul_cancel_right _ _, right, ht0,
      zero_add, add_zero] at h
    exact h.symm
  obtain ⟨w, hw, hw'⟩ := hc.unit
  let v : M := ⟨w, (mem _).mp hw⟩
  have hv : coord v = 1 := hw'
  have hvp : v ^ p = 1 := Subtype.ext (by simpa using hM.2 v v.property)
  have hpv (n : ℕ) : coord ((v ^ n : M) : P) = (n : ZMod p) := by
    induction n with
    | zero => rw [pow_zero, coe_one, (hc.zero _ L.one_mem).2, Nat.cast_zero]
    | succ n ih => rw [pow_succ, coe_mul, left, ih, hv, Nat.cast_succ]
  have diff (m n : M) (he : coord m = coord n) : ∃ l : L, i l * n = m := by
    have h : coord ((m / n : M) : P) = 0 := by
      apply add_right_cancel (b := coord n)
      rw [← left, ← coe_mul, div_mul_cancel, zero_add, he]
    exact ⟨⟨m / n, hzero _ (m / n).property h⟩, div_mul_cancel m n⟩
  choose c hc' using fun x => diff (T x v) v (inv x v)
  let α (x y : W) : M := ⟨t x * t y * (t (x * y))⁻¹,
    (mem _).mp (by rw [map_mul, map_mul, map_inv, ht, ht, ht, mul_inv_cancel])⟩
  have hα (x y : W) : coord (α x y) = β x y := by
    have h := left (α x y) (t (x * y))
    rw [show (α x y : P) * t (x * y) = t x * t y from inv_mul_cancel_right _ _,
      hc.factor, ht, ht, ht0, ht0, ht0, zero_add, zero_add, add_zero] at h
    exact h.symm
  choose a ha using fun x y => diff (α x y) (v ^ (β x y).val)
    (by rw [hpv, ZMod.natCast_zmod_val, hα])
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro x y
    apply hi
    apply mul_right_cancel (b := v)
    rw [hc', prod, ← hc' y, map_mul, ← hc' x, map_mul, acti]
    simp only [mul_comm, mul_left_comm]
  · rintro ⟨u, hu⟩
    have hz' : ((v / i u : M) : P) ∈ center P := by
      refine mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp ?_
      rw [← act (q g) _ g rfl]
      apply congrArg Subtype.val
      rw [map_div, ← acti, ← hu, map_mul, ← hc', mul_div_mul_left_eq_div]
    have h0 := (hc.zero _ (hz ⟨(v / i u).property, hz'⟩)).2
    have h := left (v / i u) (i u)
    rw [← coe_mul, div_mul_cancel, hv, h0, zero_add,
      show coord (i u) = 0 from (hc.zero _ u.property).2] at h
    exact one_ne_zero h
  · intro x y z
    have eq : α x y * α (x * y) z = T x (α y z) * α x (y * z) := by
      apply Subtype.ext
      simp only [coe_mul, T, MulAut.conjNormal_apply, α]
      group
    apply hi
    apply mul_right_cancel (b := v ^ (β x y + β (x * y) z).val)
    rw [map_mul, map_mul, map_mul, acti, map_pow]
    calc
      _ = α x y * α (x * y) z := by
        rw [scalar_add hvp, ← ha x y, ← ha (x * y) z]
        ac_rfl
      _ = _ := by
        rw [eq, ← ha y z, ← ha x (y * z), map_mul, map_pow, ← hc', mul_pow,
          hβ.2, scalar_add hvp]
        simp only [mul_assoc, mul_comm, mul_left_comm]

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
  have := d.nNorm
  have := d.kNorm
  have := d.lNorm
  let q := QuotientGroup.mk' N
  have hq : q.ker = N := QuotientGroup.ker_mk' _
  have hmem (x : P) : q x = 1 ↔ x ∈ N := by rw [← MonoidHom.mem_ker, hq]
  have hact : N ≤ (MulAut.conjNormal : P →* MulAut L).ker := by
    intro n hn
    refine MonoidHom.mem_ker.mpr (MulEquiv.ext fun l => Subtype.ext ?_)
    change n * (l : P) * n⁻¹ = (l : P)
    rw [mem_centralizer_iff.mp (d.central l.property) n hn, mul_inv_cancel_right]
  let ρ := QuotientGroup.lift N MulAut.conjNormal hact
  obtain ⟨f, hf, hfk, hfinv⟩ := prime_layer hp hP d.kN d.index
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
  let coord (x : P) := (f (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (f x).toAdd := by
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
    have hn : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, hn, map_mul, hfinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have co : Coordinates M K q ρ β coord := by
    refine ⟨QuotientGroup.mk'_surjective N, by rw [hq]; exact d.mN, ?_, ?_, fun _ _ => rfl, fac⟩
    · intro x hx
      exact ⟨(hmem _).mpr (d.kN hx), (hcoord ⟨x, d.kN hx⟩).trans
        (toAdd_eq_zero.mpr ((hfk _).mpr hx))⟩
    · obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
      exact ⟨x, (hmem _).mpr x.property, (hcoord x).trans (by rw [hx]; rfl)⟩
  refine ⟨ρ, β, coord, co, sc, ?_⟩
  intro he
  obtain ⟨_, rfl, rfl, hz⟩ := d.extra.resolve_left (by omega)
  refine extra_coordinates hM d.lM hz hq co sc ?_ t ht ht0
  intro m hm hm0
  exact (hfk ⟨m, hm⟩).mp (toAdd_eq_zero.mp ((hcoord ⟨m, hm⟩).symm.trans hm0))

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
  constB : ∀ c, ∃ v, conv B v = fun _ => c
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
      ComplexPair D B ∧ (∀ c, ∃ v, conv B v = fun _ => c) ∧
      (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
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
    obtain ⟨v, hv⟩ := hgc c
    exact ⟨v, (hb v).trans hv⟩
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

/-! ## The first-order twisted product

Weight each summand at `(a,t)` by `1 + ε β(a,t)`, with `ε² = 0`. Since `BD = 0`,
the first-order coefficient `T = δB D + B δD` is translation-equivariant. On
constants it is the obstruction. After restricting input to a section of the
obstruction, `T` is injective: any nonzero kernel would contain a constant.

Now `T` embeds `ker D` in `range B`, while `range D ≤ ker B`. Rank-nullity
gives the bound, and equality makes both inclusions onto. In particular, in
equality no nonzero `b ∈ ker B` can satisfy `δB b ∈ range B`.
-/

section Variation
open LinearMap Module

lemma linear_cost {k X Y Z : Type} [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup Z] [Module k Z]
    (d d' : X →ₗ[k] Y) (b b' : Y →ₗ[k] Z) (hz : ∀ x, b (d x) = 0)
    (hinj : Function.Injective (fun x => b' (d x) + b (d' x))) :
    finrank k X ≤ finrank k Y ∧ (finrank k X = finrank k Y →
      ∀ y, b y = 0 → b' y ∈ LinearMap.range b → y = 0) := by
  have hle : LinearMap.range d ≤ ker b := by
    rintro _ ⟨x, rfl⟩
    exact hz x
  let f := b.rangeRestrict.comp (d'.comp (ker d).subtype)
  have hf : Function.Injective f := by
    intro x y he
    refine Subtype.ext (hinj ?_)
    dsimp only
    rw [mem_ker.mp x.property, mem_ker.mp y.property]
    exact congrArg (b' 0 + ·) (congrArg Subtype.val he)
  have h₁ := Submodule.finrank_mono hle
  have h₂ := LinearMap.finrank_le_finrank_of_injective hf
  have hd := d.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  refine ⟨by omega, fun eq y hy hy' => ?_⟩
  have hr := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  obtain ⟨x, rfl⟩ := (show y ∈ LinearMap.range d by rw [hr]; exact hy)
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hf
  obtain ⟨u, hu⟩ := hs ⟨b' (d x) + b (d' x), (LinearMap.range b).add_mem hy' ⟨_, rfl⟩⟩
  have hx : x = u := hinj (by
    dsimp only
    rw [mem_ker.mp u.property, map_zero, zero_add]
    exact (congrArg Subtype.val hu).symm)
  rw [hx, mem_ker.mp u.property]

noncomputable def convolution (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by ext1 t; simp [conv, Finset.sum_add_distrib]
  map_smul' c u := by ext1 t; simp [conv, Finset.smul_sum]

noncomputable def variation (β : W → W → ZMod p) (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun u t := ∑ a, β a t • D a (u (a * t))
  map_add' u v := by ext1 t; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext1 t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

noncomputable def carry (β : W → W → ZMod p) (x : W) (u : W → Col p r) (t : W) :=
  β t x • u (t * x)

lemma vary_translate (hβ : ScalarClass β) (D : Coeff W p r h) (x : W) (u : W → Col p r) :
    variation β D (translate p r x u) =
      translate p h x (variation β D u) + carry β x (convolution D u) -
        convolution D (carry β x u) := by
  funext t
  simp only [variation, translate, convolution, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.add_apply, conv, carry, map_smul, Finset.smul_sum, mul_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← add_smul, ← sub_smul, add_comm, ← hβ.2, add_sub_cancel_right]

lemma conv_translate (D : Coeff W p r h) (x : W) (u : W → Col p r) :
    convolution D (translate p r x u) = translate p h x (convolution D u) := by
  funext t
  change conv D (fun a => u (a * x)) t = conv D u (t * x)
  simp only [conv, mul_assoc]

noncomputable def tangent (β : W → W → ZMod p) (D : Coeff W p r h) (B : Coeff W p h j) :=
  (variation β B).comp (convolution D) + (convolution B).comp (variation β D)

lemma tangent_translate (hβ : ScalarClass β) (hc : ComplexPair D B) (x : W)
    (u : W → Col p r) :
    tangent β D B (translate p r x u) = translate p j x (tangent β D B u) := by
  have hz (v) : convolution B (convolution D v) = 0 := hc.zero v
  have h0 : carry β x (0 : W → Col p j) = 0 := by ext1; simp [carry]
  simp only [tangent, LinearMap.add_apply, comp_apply, conv_translate, vary_translate hβ,
    map_add, map_sub, hz, h0]
  abel

lemma tangent_const (hβ : ScalarClass β) (s : Col p r) :
    tangent β D B (fun _ => s) 1 = obstruction β D B s := by
  simp only [tangent, LinearMap.add_apply, comp_apply, Pi.add_apply, variation, convolution,
    LinearMap.coe_mk, AddHom.coe_mk, conv, mul_one, fun a => (hβ.1 a).2,
    zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul, obstruction,
    LinearMap.sum_apply, LinearMap.smul_apply]

lemma obstruction_section [Fact p.Prime] (O : Col p r →ₗ[ZMod p] Col p j) :
    ∃ J : Col p (finrank (ZMod p) (LinearMap.range O)) →ₗ[ZMod p] Col p r,
      Function.Injective (O.comp J) := by
  obtain ⟨i, hi⟩ := O.rangeRestrict.exists_rightInverse_of_surjective O.range_rangeRestrict
  let e := (Module.finBasis (ZMod p) (LinearMap.range O)).equivFun.symm
  refine ⟨i.comp e.toLinearMap, fun x y h => e.injective ?_⟩
  have eq (a : LinearMap.range O) : O (i a) = a := congrArg Subtype.val (DFunLike.congr_fun hi a)
  apply Subtype.ext
  rw [← eq, ← eq (e y)]
  exact h

lemma first_order_bound (hp : p.Prime) (hW : IsPGroup p W) (hβ : ScalarClass β)
    (hc : ComplexPair D B) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h → ∀ b, conv B b = 0 →
      variation β B b ∈ LinearMap.range (convolution B) → b = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := obsRank β D B
  obtain ⟨J, hJ⟩ := obstruction_section (obstruction β D B)
  let I : (W → Col p q) →ₗ[ZMod p] (W → Col p r) :=
    LinearMap.pi (fun t => J.comp (LinearMap.proj t))
  let A := (tangent β D B).comp I
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply orbit_detection hW (translate p q)
    · exact fun u => funext fun t => congrArg u (mul_one t)
    · exact fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm
    · intro x u hu
      have eq : A (translate p q x u) = translate p j x (A u) :=
        tangent_translate hβ hc x (I u)
      exact mem_ker.mpr (eq.trans (by rw [mem_ker.mp hu, map_zero]))
    · intro u hu hfix
      have hconst : u = fun _ => u 1 := by
        funext x
        have h : u (1 * x) = u 1 := congrFun (hfix x) 1
        rwa [one_mul] at h
      have hz : A (fun _ => u 1) 1 = 0 := congrFun (hconst ▸ mem_ker.mp hu) 1
      have hzero : u 1 = 0 := hJ ((tangent_const (D := D) (B := B) hβ (J (u 1))).symm.trans
        (hz.trans (map_zero _).symm))
      exact hconst.trans (by rw [hzero]; rfl)
  have out := linear_cost ((convolution D).comp I) ((variation β D).comp I)
    (convolution B) (variation β B) (fun x => hc.zero (I x)) hinj
  have dim (n : ℕ) : finrank (ZMod p) (W → Col p n) = Fintype.card W * n := by
    rw [Module.finrank_pi_fintype]
    simp [Col]
  rw [dim, dim] at out
  refine ⟨Nat.le_of_mul_le_mul_left out.1 Fintype.card_pos, ?_⟩
  intro he
  exact out.2 (congrArg (Fintype.card W * ·) he)

end Variation

def Boundary (β : W → W → ZMod p) (s : Col p r) (f : W → W → Col p r) : Prop :=
  ∀ x y t, f x t + f y (t * x) - f (x * y) t = β x y • s

lemma variation_boundary (hc : ∀ c, ∃ v, conv B v = fun _ => c)
    {s : Col p h} {f : W → W → Col p h}
    (hf : Boundary β s f) (hB : ∀ x, conv B (f x) = 0) :
    variation β B (fun _ => s) ∈ LinearMap.range (convolution B) := by
  let u (x : W) := f x 1
  obtain ⟨v, hv⟩ := hc (conv B u 1)
  refine ⟨v - u, ?_⟩
  rw [map_sub, show convolution B v = _ from hv]
  funext t
  have eq (a : W) : β a t • B a s = B a (u a) + B a (f t a) - B a (u (a * t)) := by
    have hh := hf a t 1
    rw [one_mul] at hh
    simp only [← map_smul, ← hh, map_sub, map_add, u]
  have hz := congrFun (hB t) 1
  simp only [conv, mul_one, Pi.zero_apply] at hz
  change conv B u 1 - conv B u t = ∑ a, β a t • B a s
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, add_zero, conv, mul_one]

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
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hle, hrev⟩ := first_order_bound hp hW hβ R.toComplexPair
  rcases he with rfl | rfl
  · exact hle
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨b, f, hb, hf⟩ := enhanced_witness R (hplus rfl)
    have hz := hrev heq (fun _ => b) (funext fun _ => R.augB b)
      (variation_boundary R.constB hf (fun x => R.zero (f x)))
    exact hb (congrFun hz 1)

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
  obtain ⟨r, h, j, D, B, ι, R⟩ := regular_resolution hp hW hc hexp ρ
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
end RankLift

variable {p : ℕ} {P : Type} [Group P]

/-- L2p4 §§1–4 (6). No assumption on the prime divisors of `|Aut P|` is needed. -/
theorem rank_mono [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) : eaRank p P ≤ eaRank p (MulAut P) := by
  obtain ⟨A, ha, hcard, _⟩ := RankLift.rank_mono_strong hp hP hn
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp (hcard.trans (RankLift.card_bound hp ha))


end PG
end MO27861Skel
