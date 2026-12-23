import Mathlib

/-!
# s29Bg — the derived cost and uniqueness (Lp5b §§1–4, rev1)

Shared sub-leaves:
* `normal_generation` (Lp5b §2, medium): a normal subgroup covering `N/[P,N]N^p` equals `N`.
* `single_obstruction` (Lp5b §2 (3), L2p4 §§1–2,4, hard): shifts for one character number at least `|L|`.
* `saturated_obstruction` (Lp5b §§1–2, hard): sharpness for one character bounds the joint obstruction.

Additional sub-leaves for `q_mono`:
* `invariant_hyperplane` (Lp5b §§1–2, medium): a characteristic maximum has an invariant hyperplane above `S`.
* `lifted_obstruction` (L2p4 §2 (4), Lp5b §2 + rev1, hard): the lifted factor set gives a one-unit gain.

Additional sub-leaves for `normal_max_unique`:
* `abelian_overgroup` (Lp5b §4, medium): pull back an order-`p` central line from the large centralizer.
* `split_lifts` (Lp5b §1 splitting lemma and §4 (4), hard): sharpness forces conjugacy of cyclic lifts.

The proof uses cardinalities rather than dimensions. In the multiple-line case of §3,
characteristic generation by elements with central commutators replaces the explicit
two-line normal form. The normal-maximum argument does not assume `h₀ = 1`.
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

/-- §2, a nontrivial `N/H` has a nonzero `P`-invariant character
to the group of order `p`, hence cannot be generated by commutators
with `P` and `p`th powers alone. -/
lemma normal_generation [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hle : H ≤ N)
    (h : N ≤ H ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}) : H = N := by
  sorry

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

/-- §2 (3), the cocycle count with restriction `λs` for `ker λ = J`.
This is the single-character obstruction bound `rank U_β ≤ h`. -/
lemma single_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p) :
    Nat.card L ≤ Nat.card (shiftGroup N L J (b.lk.trans hkj)) := by
  sorry

/-- §§1–2, equality for a single obstruction forces `j = h`, so the
all-character obstruction imposes at most `h` independent conditions. -/
lemma saturated_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (he : Nat.card (shiftGroup N L J (b.lk.trans hkj)) = Nat.card L) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  sorry

/-- §§1–2, `a > r` and the `p`-group action on `(M/S)*` give an invariant
hyperplane in the characteristic maximum `M`, containing `S`. -/
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) (hc : M.Characteristic) :
    ∃ J : Subgroup P, J.Characteristic ∧ J ≤ M ∧ J.relIndex M = p ∧
      ∀ x ∈ center P, x ^ p = 1 → x ∈ J := by
  sorry

/-- §2, L2p4 (4), the obstruction of the `J`-valued shifts has rank
at most `h₀ - 1` by the factor set lift. No unconditional `h₀ = 1` is used. -/
lemma lifted_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hj : J.Normal) (hjm : J ≤ M) (hi : J.relIndex M = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) :
    Nat.card M ≤ Nat.card (shiftGroup M J J le_rfl) := by
  sorry

/-- §4, pull back a central order-`p` subgroup of `P/M` inside `C_P(M)/M`. -/
lemma abelian_overgroup [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    ∃ N : Subgroup P, N.Normal ∧ M < N ∧ Nat.card N = Nat.card M * p ∧
      N ≤ centralizer (N : Set P) := by
  sorry

/-- §§1,4 (4), cyclic norm kernel equals the augmentation image for a
noncentralizing lift `y` of order `p`. Equivalently, all order-`p` lifts in
its coset are `M`-conjugate. The image of `y` avoids the central line `N/M`. -/
lemma split_lifts [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hn : N.Normal) (hmn : M < N)
    (hi : Nat.card N = Nat.card M * p) (ha : N ≤ centralizer (N : Set P))
    (he : Nat.card (shiftGroup N M M le_rfl) = Nat.card M)
    {y z : P} (hy : y ^ p = 1) (hyc : y ∉ centralizer (M : Set P))
    (hz : z ^ p = 1) (hzy : z * y⁻¹ ∈ M) :
    ∃ t ∈ M, z = t * y * t⁻¹ := by
  sorry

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

/-- Choose a hyperplane in `N/K` missing a point of the projected maximum.
Maximality among subgroups avoiding that point forces index `p`. -/
lemma choose_character [Finite P] (hp : p.Prime)
    (b : Layers p N L K) (hmn : M ≤ N) (hne : ¬ M ≤ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ M ⊔ J = N := by
  obtain ⟨x, hx, hxk⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ K from hne)
  let s : Set ℕ := {i | ∃ J : Subgroup P, Nat.card J = i ∧ K ≤ J ∧ J ≤ N ∧ x ∉ J}
  have hs : s.Nonempty := ⟨_, K, rfl, le_rfl, b.knle, hxk⟩
  have hb : BddAbove s := by
    refine ⟨Nat.card N, ?_⟩
    rintro _ ⟨J, rfl, _, hj, _⟩
    exact card_le_of_le hj
  obtain ⟨J, he, hkj, hjn, hxj⟩ := Nat.sSup_mem hs hb
  have hj : J.Normal := by
    apply commutator_top_left_le_iff.mp
    refine (commutator_mono le_rfl hjn).trans (le_trans ?_ hkj)
    rw [b.base]
    exact le_sup_right.trans le_sup_left
  have idx (y : P) (hy : y ∈ N) (hyj : y ∉ J) : J.relIndex (zpowers y ⊔ J) = p := by
    rw [relIndex_sup_right]
    have hyp : y ^ p ∈ J := by
      apply hkj
      rw [b.base]
      exact mem_sup_right (subset_closure ⟨y, hy, rfl⟩)
    have hpow : (QuotientGroup.mk' J y) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hyp
    have hne' : QuotientGroup.mk' J y ≠ 1 := fun h => hyj ((QuotientGroup.eq_one_iff _).mp h)
    have hi := relIndex_ker (zpowers y) (QuotientGroup.mk' J)
    rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at hi
    have : Fact p.Prime := ⟨hp⟩
    exact hi.trans (orderOf_eq_prime hpow hne')
  have hxn := hmn hx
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
  refine ⟨J, hkj, hjn, by rw [← hall]; exact idx x hxn hxj, ?_⟩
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
      (single_obstruction hp hE.1 hn b hm hmn hkj hjn hi))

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

lemma two_maxima [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsNormalMax p M) (hb : IsNormalMax p B) (hne : B ≠ M) :
    sCard p P ≤ p ∧ ∃ y : P, y ^ p = 1 ∧ y ∉ centralizer (M : Set P) ∧
      ∀ x ∈ M, ⁅y,x⁆ ∈ center P := by
  have := hm.2
  have := hb.2
  let N := M ⊔ B
  have hn : N.Normal := inferInstance
  obtain ⟨L, K, b, _⟩ := layers_exist hp hE.1 hn
  have hmN : M ≤ N := le_sup_left
  have hbN : B ≤ N := le_sup_right
  have hLm := layer_le hp hE.1 b hm.1 hmN
  have hLb := layer_le hp hE.1 b hb.1 hbN
  have hm' : M ⊔ K ≠ N := by
    intro h
    exact hne (eq_of_le_of_card_ge (hbN.trans (b.generate M hm.2 hLm h).ge)
      (hm.1.2.trans hb.1.2.symm).le)
  have hb' : B ⊔ K ≠ N := by
    intro h
    exact hne (eq_of_le_of_card_ge (hmN.trans (b.generate B hb.2 hLb h).ge)
      (hb.1.2.trans hm.1.2.symm).le).symm
  have hmk : ¬ M ≤ K := fun h => hb' (le_antisymm (sup_le hbN b.knle)
    (sup_le (h.trans le_sup_right) le_sup_left))
  have hbk : ¬ B ≤ K := fun h => hm' (le_antisymm (sup_le hmN b.knle)
    (sup_le le_sup_left (h.trans le_sup_right)))
  have hi := (realize hp hE hn b hm.1 hmN hmk).1
  obtain ⟨_, R, r, _⟩ := realize hp hE hn b hb.1 hbN hbk
  have hmb : M ⊓ B ≤ L := by
    have hc : M ⊓ B ≤ centralizer (N : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (fun _ hx _ hy => hm.1.1.1 _ hy.1 _ hx)
        (fun _ hx _ hy => hb.1.1.1 _ hy.2 _ hx)
    exact fun y hy => (b.soc y).mpr ⟨hmN hy.1, hc hy, hm.1.1.2 y hy.1⟩
  have hr := line_bound hp hE.1 hm.1 hb.1 hi r
    (fun _ hy => hmb ⟨hy.2.1, r.le hy.1⟩)
  refine ⟨Nat.le_of_mul_le_mul_left ((r.large hb').trans hr) Nat.card_pos, ?_⟩
  have hnle : ¬ R ≤ centralizer (M : Set P) := by
    intro h
    have hrl : R ≤ L := fun y hy => hmb
      ⟨max_contains hp hE.1 hm.1 (hb.1.1.2 y (r.le hy)) (h hy), r.le hy⟩
    exact (s_gt_one hp hE).not_ge (Nat.le_of_mul_le_mul_left
      ((r.large hb').trans ((card_le_of_le hrl).trans (Nat.mul_one _).ge)) Nat.card_pos)
  obtain ⟨y, hy, hyc⟩ := Set.not_subset.mp (show ¬ (R : Set P) ⊆ centralizer (M : Set P) from hnle)
  exact ⟨y, hb.1.1.2 y (r.le hy), hyc, fun x hx => r.cent y hy x (hmN hx)⟩

/-- The cyclic splitting conclusion makes the inner automorphism of `y`
commute with every shift. Maximality then forces it to fix `M`. -/
lemma no_moving_lift [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P))
    {y : P} (hy : y ^ p = 1) (hyc : y ∉ centralizer (M : Set P))
    (hcent : ∀ x ∈ M, ⁅y,x⁆ ∈ center P) : False := by
  obtain ⟨N, hn, hmn, hi, ha⟩ := abelian_overgroup hp hE.1 hm hc
  obtain ⟨L, K, b, _⟩ := layers_exist hp hE.1 hn
  have hl : L = M := le_antisymm (layer_le hp hE.1 b hm.1 hmn.le)
    (fun x hx => (b.soc x).mpr ⟨hmn.le hx, ha (hmn.le hx), hm.1.1.2 x hx⟩)
  subst L
  have hk : K < N := ⟨b.knle, fun h => hmn.ne (b.generate M hm.2 le_rfl
    (le_antisymm (sup_le hmn.le b.knle) (h.trans le_sup_right)))⟩
  have hkm : M = K := by
    apply eq_of_le_of_card_ge b.lk
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [← hi, ← card_index hk.le]
    exact Nat.mul_le_mul_left _ (prime_step hp hE.1 hk.not_ge)
  subst K
  have hidx : M.relIndex N = p := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((card_index hmn.le).trans hi)
  let D := shiftGroup N M M le_rfl
  have d : Shifts p N M M D := shift_properties hm.1.1 le_rfl N
  have hD : Nat.card M ≤ Nat.card D := single_obstruction hp hE.1 hn b hm.1 hmn.le
    le_rfl hmn.le hidx
  have hd := auto_max hp hE d.elem hm.1 hD
  have heq : Nat.card D = Nat.card M := hd.2.trans (by rw [hE.2.2.2, hm.1.2])
  have hcomm : MulAut.conj y ∈ centralizer (D : Set (MulAut P)) := by
    intro a ha'
    have hz : (a y) ^ p = 1 := by rw [← map_pow, hy, map_one]
    obtain ⟨t, ht, he⟩ := split_lifts hp hE.1 hm hn hmn hi ha heq hy hyc hz (d.move a ha' y)
    apply Eq.symm
    apply conj_comm
    rw [he]
    exact (show ⁅t,y⁆ ∈ center P from
      commutatorElement_inv y t ▸ (center P).inv_mem (hcent t ht))
  have hyD := max_contains hp hE.2.1 hd
    (show (MulAut.conj y) ^ p = 1 by rw [← map_pow, hy, map_one]) hcomm
  exact hyc fun x hx => (mul_inv_eq_iff_eq_mul.mp
    (show y * x * y⁻¹ = x from d.fixK _ hyD x (b.lk hx))).symm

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

theorem normal_max_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (h : p < sCard p P ∨ M < centralizer (M : Set P)) : B = M := by
  -- Only the characteristic-maximum construction needs the Frattini hypothesis.
  clear hS
  by_contra hne
  obtain ⟨hr, y, hy, hyc, hcent⟩ := two_maxima hp hE hM hB hne
  exact no_moving_lift hp hE hM (h.resolve_left hr.not_gt) hy hyc hcent
end PG
end MO27861Skel
