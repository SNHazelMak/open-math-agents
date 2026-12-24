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

namespace OrderStep

abbrev inner (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

theorem conjKernel (G : Type) [Group G] :
    (MulAut.conj : G →* MulAut G).ker = center G := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h y
    exact (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · intro h
    exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm

theorem innerNormal (G : Type) [Group G] : (inner G).Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ a
  refine ⟨a x, ?_⟩
  apply MulEquiv.ext
  intro y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

theorem rangeCount {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact (card_eq_card_quotient_mul_card_subgroup f.ker).symm

theorem innerCount (G : Type) [Group G] :
    Nat.card (inner G) * Nat.card (center G) = Nat.card G := by
  rw [← conjKernel]
  exact rangeCount _

theorem innerIndex [Finite P] (he : Nat.card (MulAut P) = Nat.card P) :
    (inner P).index = Nat.card (center P) := by
  apply Nat.mul_left_cancel (Nat.card_pos (α := inner P))
  rw [card_mul_index, innerCount, he]

theorem imageCount {G H : Type} [Group G] [Group H] (f : G →* H) {M : Subgroup G}
    (hle : f.ker ≤ M) : Nat.card (M.map f) * Nat.card f.ker = Nat.card M := by
  have h := rangeCount (f.comp M.subtype)
  have hr : (f.comp M.subtype).range = M.map f := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have hk : (f.comp M.subtype).ker = f.ker.subgroupOf M := rfl
  rw [hr, hk, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at h
  exact h

/-- Product order formula with the intersection expressed upstairs, before conjugation. -/
theorem productCount [Finite P] {D : Subgroup (MulAut P)} (hn : D.Normal)
    {M : Subgroup P} (hd : Nat.card D = Nat.card M) {t : ℕ}
    (hk : Nat.card (D.comap MulAut.conj) = t * Nat.card M) :
    Nat.card (MulAut P) * t = (inner P ⊔ D).index * Nat.card P := by
  have h : (D.comap MulAut.conj).index * (inner P ⊔ D).index = D.index := by
    rw [index_comap, ← relIndex_sup_right (inner P) D]
    exact relIndex_mul_index le_sup_right
  calc
    _ = (D.comap MulAut.conj).index * (inner P ⊔ D).index * Nat.card M * t := by
      rw [h, ← hd, index_mul_card]
    _ = (inner P ⊔ D).index * ((D.comap MulAut.conj).index * (t * Nat.card M)) := by ring
    _ = _ := by rw [← hk, index_mul_card]

theorem characteristicMax [Finite P] {M : Subgroup P} (hm : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) : M.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro a
  apply hu
  refine ⟨⟨?_, (card_map_of_injective a.injective).trans hm.1.2⟩,
    hm.2.map _ a.surjective⟩
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_mul, ← map_mul, hm.1.1.1 _ hx _ hy]
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow, hm.1.1.2 _ hx, map_one]

theorem elemBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsElemAb p M) : Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
    refine ⟨Nat.log p (Nat.card P), ?_⟩
    rintro k ⟨H, _, hk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
  obtain ⟨k, hk⟩ := (hg.to_subgroup M).exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (le_csSup hb ⟨M,hm,hk⟩)

theorem elemJoin {M L : Subgroup P} (hm : IsElemAb p M) (hl : IsElemAb p L)
    (hc : ∀ x ∈ M, ∀ y ∈ L, Commute x y) :
    IsElemAb p (M ⊔ L) := by
  have h : ∀ x y, Commute (M.subtype x) (L.subtype y) :=
    fun x y => hc _ x.property _ y.property
  have hr := MonoidHom.noncommCoprod_range M.subtype L.subtype h
  rw [range_subtype,range_subtype] at hr
  rw [← hr]
  constructor
  · rintro _ ⟨⟨m,l⟩,rfl⟩ _ ⟨⟨n,k⟩,rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (Subtype.ext (hm.1 _ m.property _ n.property))
      (Subtype.ext (hl.1 _ l.property _ k.property))
  · rintro _ ⟨⟨m,l⟩,rfl⟩
    rw [← map_pow]
    have e : (m,l) ^ p = (1 : M × L) := Prod.ext (Subtype.ext (hm.2 _ m.property))
      (Subtype.ext (hl.2 _ l.property))
    rw [e,map_one]

theorem centerInMax [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsMaximum p M) : center P ≤ M := by
  have h : IsElemAb p (center P) :=
    ⟨fun x _ y hy => mem_center_iff.mp hy x, hz⟩
  have he := elemJoin hm.1 h (fun x _ y hy => mem_center_iff.mp hy x)
  have hs : M = M ⊔ center P := eq_of_le_of_card_ge le_sup_left
    ((elemBound hp hg he).trans hm.2.ge)
  exact le_sup_right.trans hs.ge

/-- Shifts fixing K and inducing the identity modulo L, where L ≤ K. -/
def shifts (K L : Subgroup P) (hle : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ ∀ y : P, a y * y⁻¹ ∈ L}
  one_mem' := ⟨fun _ _ => rfl, fun y => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], ?_⟩
    intro y
    have h := ha.1 _ (hle (hb.2 y))
    rw [map_mul, map_inv] at h
    rw [MulAut.mul_apply, ← inv_mul_cancel_left (a y) y⁻¹, ← mul_assoc, h]
    exact L.mul_mem (hb.2 y) (ha.2 y)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => by
      exact (congrArg (fun y => a⁻¹ y) (ha.1 x hx)).symm.trans (MulAut.inv_apply_self _ a x), ?_⟩
    intro y
    simpa using L.inv_mem (ha.2 (a⁻¹ y))

abbrev full (M : Subgroup P) := shifts M M le_rfl
abbrev upstairs (M : Subgroup P) := (full M).comap MulAut.conj

theorem shiftAct {K L : Subgroup P} {hle : L ≤ K} {a b : MulAut P}
    (ha : a ∈ shifts K L hle) (hb : b ∈ shifts K L hle) (y : P) :
    (a * b) y * y⁻¹ = (b y * y⁻¹) * (a y * y⁻¹) := by
  have h := ha.1 _ (hle (hb.2 y))
  rw [map_mul, map_inv] at h
  rw [MulAut.mul_apply, ← h]
  group

theorem shiftsElem {K L : Subgroup P} (hle : L ≤ K) (hl : IsElemAb p L) :
    IsElemAb p (shifts K L hle) := by
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [shiftAct ha hb, shiftAct hb ha, hl.1 _ (hb.2 x) _ (ha.2 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have act (n : ℕ) : (a ^ n) x * x⁻¹ = (a x * x⁻¹) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', shiftAct ha ((shifts K L hle).pow_mem ha n), ih, pow_succ]
    exact mul_inv_eq_one.mp ((act p).trans (hl.2 _ (ha.2 x)))

theorem fullNormal {M : Subgroup P} (hc : M.Characteristic) : (full M).Normal := by
  have h : ∀ a : MulAut P, ∀ x ∈ M, a x ∈ M :=
    fun a _ hx => characteristic_iff_le_comap.mp hc a hx
  constructor
  intro b hb a
  constructor
  · intro x hx
    rw [MulAut.mul_apply, MulAut.mul_apply, hb.1 _ (h a⁻¹ x hx), MulAut.apply_inv_self]
  · intro x
    simpa only [map_mul, map_inv, MulAut.apply_inv_self, MulAut.mul_apply] using
      h a _ (hb.2 (a⁻¹ x))

theorem innerMax {M : Subgroup P} (hm : IsNormalMax p M) : M ≤ upstairs M := by
  intro m h
  refine ⟨fun x hx => mul_inv_eq_iff_eq_mul.mpr (hm.1.1.1 m h x hx), ?_⟩
  intro y
  rw [MulAut.conj_apply, mul_assoc m y, mul_assoc m]
  exact M.mul_mem h (hm.2.conj_mem _ (M.inv_mem h) y)

theorem upstairsLe (M : Subgroup P) : upstairs M ≤ centralizer (M : Set P) := by
  intro x hx
  exact mem_centralizer_iff.mpr fun y hy =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from hx.1 y hy)).symm

/-- A nontrivial normal subgroup of a finite p-group meets the centre. -/
theorem normalMeets [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (N : Subgroup P)
    [N.Normal] (hn : N ≠ ⊥) : ∃ z ∈ N, z ∈ center P ∧ z ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn',he⟩ := (hg.to_subgroup N).nontrivial_iff_card.mp
    (N.nontrivial_iff_ne_bot.mpr hn)
  let _ := MulDistribMulAction.compHom N (MulAut.conjNormal : P →* MulAut N)
  obtain ⟨z,hz,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point N
    (by rw [he]; exact dvd_pow_self _ hn'.ne')
    (a := 1) (MulAction.mem_fixedPoints.mpr fun _ => smul_one _)
  refine ⟨z,z.property,mem_center_iff.mpr fun x => ?_, fun h => hne (Subtype.ext h.symm)⟩
  exact mul_inv_eq_iff_eq_mul.mp (show x * (z : P) * x⁻¹ = z from
    congrArg Subtype.val (MulAction.mem_fixedPoints.mp hz x))

theorem bigKernel [Finite P] (hp : p.Prime) (hg : IsPGroup p P) {M : Subgroup P}
    (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    M < upstairs M := by
  have : M.Normal := hm.2
  let q := QuotientGroup.mk' M
  let C := centralizer (M : Set P)
  have : (C.map q).Normal := (normal_centralizer (H := M)).map q
    (QuotientGroup.mk'_surjective M)
  have hn : C.map q ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, show q.ker = M from QuotientGroup.ker_mk' M]
    exact hc.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩,hz,hne⟩ := normalMeets hp (hg.to_quotient M) _ hn
  refine lt_of_le_of_ne (innerMax hm) fun he => hne ((QuotientGroup.eq_one_iff x).mpr ?_)
  rw [he]
  refine ⟨fun y hy => mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hx y hy).symm, ?_⟩
  intro y
  apply (QuotientGroup.eq_one_iff _).mp
  change q (MulAut.conj x y * y⁻¹) = 1
  rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
    ← mem_center_iff.mp hz (q y), mul_inv_cancel_right, mul_inv_cancel]

theorem quotientNoncyclic {M : Subgroup P} [M.Normal] (hz : center P ≤ M)
    (hc : M < centralizer (M : Set P)) : ¬ IsCyclic (P ⧸ M) := by
  intro h
  let q := QuotientGroup.mk' M
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ M)
  obtain ⟨y,rfl⟩ := (QuotientGroup.mk'_surjective M) w
  have express (g : P) : ∃ n : ℤ, (y ^ n)⁻¹ * g ∈ M := by
    obtain ⟨n,hn⟩ := hw (q g)
    exact ⟨n, QuotientGroup.eq.mp ((map_zpow q y n).trans hn)⟩
  obtain ⟨x,hx,hne⟩ := SetLike.exists_of_lt hc
  obtain ⟨n,hn⟩ := express x
  have hy : y ^ n ∈ centralizer (M : Set P) := by
    simpa using (centralizer (M : Set P)).mul_mem hx
      ((centralizer (M : Set P)).inv_mem (hc.le hn))
  have hz' : y ^ n ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    obtain ⟨k,hk⟩ := express g
    have h1 : Commute (y ^ k) (y ^ n) := (Commute.refl y).zpow_zpow k n
    have h2 : Commute ((y ^ k)⁻¹ * g) (y ^ n) := mem_centralizer_iff.mp hy _ hk
    simpa using (h1.mul_left h2).eq
  exact hne (by simpa using M.mul_mem (hz hz') hn)

theorem primeCoatom [Finite P] (hp : p.Prime) {H : Subgroup P}
    (hi : H.index = p) : IsCoatom H := by
  refine ⟨fun h => hp.ne_one (hi.symm.trans (index_eq_one.mpr h)), ?_⟩
  intro K h
  rcases (Nat.dvd_prime hp).mp ((index_dvd_of_le h.le).trans (dvd_of_eq hi)) with h1|h2
  · exact index_eq_one.mp h1
  have e : Nat.card H = Nat.card K := by
    apply Nat.mul_left_cancel hp.pos
    calc
      _ = Nat.card P := by rw [← hi, index_mul_card]
      _ = _ := by rw [← h2, index_mul_card]
  exact (h.ne (eq_of_le_of_card_ge h.le e.ge)).elim

theorem supplementGenerator [Finite P] (hp : p.Prime) {H : Subgroup P}
    (hi : H.index = p) : ∃ a : P, H ⊔ zpowers a = ⊤ := by
  have hc := primeCoatom hp hi
  obtain ⟨a,_,ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hc.1)
  exact ⟨a, hc.2 _ ⟨le_sup_left, fun h => ha (h (mem_sup_right (mem_zpowers a)))⟩⟩

section Translations
variable {M : Subgroup P} [M.Normal]

def translateSub {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P)
    (f : (P ⧸ M) →* R) : MulAut P :=
  let t := R.subtype.comp (f.comp (QuotientGroup.mk' M))
  have tk (x : P) : t (t x) = 1 := by
    have ht : QuotientGroup.mk' M (t x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hz (f (QuotientGroup.mk' M x)).property)
    change R.subtype (f (QuotientGroup.mk' M (t x))) = 1
    rw [ht, map_one, map_one]
  { toFun := fun x => x * t x
    invFun := fun x => x / t x
    left_inv := by intro x; simp [tk]
    right_inv := by intro x; simp [tk]
    map_mul' := by
      intro x y
      have hx : t x ∈ center P := hr (f (QuotientGroup.mk' M x)).property
      rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp hx y, mul_assoc] }

theorem translateSub_inj {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Function.Injective (translateSub hz hr) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M w
  exact Subtype.ext (mul_left_cancel (a := x) (DFunLike.congr_fun e x))

abbrev translate (hz : center P ≤ M) := translateSub hz le_rfl

theorem translate_inj (hz : center P ≤ M) : Function.Injective (translate hz) :=
  translateSub_inj hz le_rfl

theorem translationCount [Finite P] {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Nat.card ((P ⧸ M) →* R) ≤ Nat.card (shifts M R hz) := by
  have hmem (f : (P ⧸ M) →* R) : translateSub hz hr f ∈ shifts M R hz := by
    constructor
    · intro x h
      change x * (f (QuotientGroup.mk' M x) : P) = x
      rw [show QuotientGroup.mk' M x = 1 from (QuotientGroup.eq_one_iff x).mpr h, map_one]
      exact mul_one _
    · intro x
      change x * (f (QuotientGroup.mk' M x) : P) * x⁻¹ ∈ R
      rw [mem_center_iff.mp (hr (f _).property),mul_inv_cancel_right]
      exact (f _).property
  exact Nat.card_le_card_of_injective (fun f => ⟨translateSub hz hr f,hmem f⟩)
    fun _ _ e => translateSub_inj hz hr (congrArg Subtype.val e)

theorem translate_base (hz : center P ≤ M) (f : (P ⧸ M) →* center P) :
    inner P ⊔ full M ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
  let q := QuotientGroup.mk' M
  have test (a : MulAut P) (ha : ∀ x : P, (f (q (a x)) : P) = a (f (q x))) :
      a ∈ centralizer ({translate hz f} : Set (MulAut P)) := by
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (q (a x)) : P) = a (x * (f (q x) : P))
    rw [map_mul, ha]
  apply sup_le
  · rintro _ ⟨g,rfl⟩
    apply test
    intro x
    have hf : f (q (MulAut.conj g x)) = f (q x) := by
      have e : f (q g) * f (q x) = f (q x) * f (q g) :=
        Subtype.ext (mem_center_iff.mp (f (q x)).property _)
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul, map_mul,
        map_inv, e, mul_inv_cancel_right]
    rw [hf, MulAut.conj_apply, mem_center_iff.mp (f (q x)).property g, mul_inv_cancel_right]
  · intro a ha
    apply test
    intro x
    have he : q (a x) = q x := QuotientGroup.eq_iff_div_mem.mpr
      (by rw [div_eq_mul_inv]; exact ha.2 x)
    rw [he, ha.1 _ (hz (f (q x)).property)]

theorem translate_central (hz : center P ≤ M) (f : (P ⧸ M) →* center P)
    (a : MulAut P) (hgen : (inner P ⊔ full M) ⊔ zpowers a = ⊤)
    (ha : ∀ x : P, (f (QuotientGroup.mk' M (a x)) : P) = a (f (QuotientGroup.mk' M x))) :
    translate hz f ∈ center (MulAut P) := by
  have h : (⊤ : Subgroup (MulAut P)) ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
    rw [← hgen]
    refine sup_le (translate_base hz f) (zpowers_le.mpr (mem_centralizer_iff.mpr ?_))
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (QuotientGroup.mk' M (a x)) : P) =
      a (x * (f (QuotientGroup.mk' M x) : P))
    rw [map_mul,ha]
  exact mem_center_iff.mpr fun b =>
    (mem_centralizer_iff.mp (h (mem_top b)) _ rfl).symm

end Translations

namespace Blocks

variable {K E F : Type} [Field K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
  (s : Module.End K E) (t : Module.End K F)

/-- Sum of the rank-one operators `t^i v ⊗ l s^(m-i)` along an anti-diagonal. -/
def strip : ℕ → (E →ₗ[K] K) → F → (E →ₗ[K] F)
  | 0, l, v => l.smulRight v
  | m+1, l, v => strip m (l.comp s) v + l.smulRight ((t ^ (m+1)) v)

theorem left (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t (m+1) l v x = strip s t m (l.comp s) v x + l x • (t ^ (m+1)) v := by
  rw [strip, LinearMap.add_apply, LinearMap.smulRight_apply]

theorem right (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t (m+1) l v x = strip s t m l (t v) x + l ((s ^ (m+1)) x) • v := by
  induction m generalizing l with
  | zero => simp [strip, add_comm]
  | succ m ih =>
    rw [left, ih, left s t m, LinearMap.comp_apply, pow_succ' s (m+1),
      Module.End.mul_apply, pow_succ t (m+1), Module.End.mul_apply, add_right_comm]

theorem moveS (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t m l v (s x) = strip s t m (l.comp s) v x := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [left,left,ih,LinearMap.comp_apply]

theorem moveT (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    t (strip s t m l v x) = strip s t m l (t v) x := by
  induction m generalizing v with
  | zero => simp [strip]
  | succ m ih => rw [right,right,map_add,ih,map_smul]

theorem compatible (m : ℕ) (hs : s ^ (m+1) = 0) (ht : t ^ (m+1) = 0)
    (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t m l v (s x) = t (strip s t m l v x) := by
  have h := (left s t m l v x).symm.trans (right s t m l v x)
  simpa only [moveS, moveT, hs, ht, LinearMap.zero_apply, map_zero, zero_smul, smul_zero,
    add_zero] using h

theorem injectV (m : ℕ) (l : E →ₗ[K] K) (h0 : ∀ x, l ((s ^ (m+1)) x) = 0)
    (x : E) (hx : l ((s ^ m) x) ≠ 0) : Function.Injective (strip s t m l) := by
  induction m generalizing l with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hx
    intro v w h
    exact smul_right_injective F hx (DFunLike.congr_fun h x)
  | succ m ih =>
    intro v w h
    have h0' (z : E) : (l.comp s) ((s ^ (m+1)) z) = 0 := by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_succ']
      exact h0 z
    have hx' : (l.comp s) ((s ^ m) x) ≠ 0 := by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_succ']
      exact hx
    have e : t v = t w := by
      apply ih (l.comp s) h0' hx'
      apply LinearMap.ext
      intro y
      have eq := DFunLike.congr_fun h (s y)
      rw [right,right,moveS,moveS,← Module.End.mul_apply,← pow_succ,h0,zero_smul,zero_smul,
        add_zero,add_zero] at eq
      exact eq
    have eq := DFunLike.congr_fun h x
    rw [right,right,e,add_right_inj] at eq
    exact smul_right_injective F hx eq

theorem injectL (m : ℕ) (v : F) (h0 : (t ^ (m+1)) v = 0) (hv : (t ^ m) v ≠ 0) :
    Function.Injective (fun l => strip s t m l v) := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hv
    intro l k h
    exact LinearMap.ext fun x => smul_left_injective K hv (DFunLike.congr_fun h x)
  | succ m ih =>
    intro l k h
    change strip s t (m+1) l v = strip s t (m+1) k v at h
    have e : l.comp s = k.comp s := by
      apply ih (t v) (by rw [← Module.End.mul_apply, ← pow_succ]; exact h0)
        (by rw [← Module.End.mul_apply, ← pow_succ]; exact hv)
      apply LinearMap.ext
      intro y
      have eq := congrArg t (DFunLike.congr_fun h y)
      rw [left,left,map_add,map_add,moveT,moveT,map_smul,map_smul,← Module.End.mul_apply,
        ← pow_succ', h0,smul_zero,smul_zero,add_zero,add_zero] at eq
      exact eq
    apply LinearMap.ext
    intro x
    have eq := DFunLike.congr_fun h x
    rw [left,left,e,add_right_inj] at eq
    exact smul_left_injective K hv eq

variable [Finite E] [Finite F]

abbrev maps := {f : E →ₗ[K] F // ∀ x, f (s x) = t (f x)}

/-- At the largest surviving power one of the two triangular injections applies.
This gives the full min bound without a Jordan normal form theorem. -/
theorem floorBound [Nontrivial E] (k : ℕ) (hs : s ^ k = 0) (ht : t ^ k = 0) :
    min (Nat.card E) (Nat.card F) ≤ Nat.card (maps s t) := by
  have : Module.Finite K E := Module.Finite.of_finite
  have : Finite (E →ₗ[K] F) := Finite.of_injective (fun f : E →ₗ[K] F => (f : E → F))
    DFunLike.coe_injective
  induction k with
  | zero => simp at hs
  | succ m ih =>
    let op (l : E →ₗ[K] K) (v : F) : maps s t := ⟨strip s t m l v,compatible s t m hs ht l v⟩
    by_cases hS : s ^ m = 0
    · by_cases hT : t ^ m = 0
      · exact ih hS hT
      obtain ⟨v,hv⟩ : ∃ v, (t ^ m) v ≠ 0 := by
        by_contra! h
        exact hT (LinearMap.ext h)
      have hi : Function.Injective fun l => op l v := fun _ _ h =>
        injectL s t m v (by rw [ht]; rfl) hv (congrArg Subtype.val h)
      have hcard : Nat.card E = Nat.card (E →ₗ[K] K) :=
        Nat.card_congr (Module.finBasis K E).toDualEquiv.toEquiv
      exact (min_le_left _ _).trans (hcard.le.trans (Nat.card_le_card_of_injective _ hi))
    · obtain ⟨x,hx⟩ : ∃ x, (s ^ m) x ≠ 0 := by
        by_contra! h
        exact hS (LinearMap.ext h)
      obtain ⟨l,hl⟩ : ∃ l : E →ₗ[K] K, l ((s ^ m) x) ≠ 0 := by
        by_contra! h
        let b := Module.finBasis K E
        apply hx
        apply b.ext_elem
        intro i
        rw [map_zero]
        exact h (b.coord i)
      have hi : Function.Injective (op l) := fun _ _ h =>
        injectV s t m l (fun z => by rw [hs,LinearMap.zero_apply,map_zero]) x hl
          (congrArg Subtype.val h)
      exact (min_le_right _ _).trans (Nat.card_le_card_of_injective _ hi)

end Blocks

section Jordan
variable {X Y : Type} [Group X] [Group Y]

local instance finiteHom [Finite X] [Finite Y] : Finite (X →* Y) :=
  Finite.of_injective (fun f : X →* Y => (f : X → Y)) DFunLike.coe_injective

abbrev intertwine (a : MulAut X) (b : MulAut Y) :=
  {f : X →* Y // ∀ x : X, f (a x) = b (f x)}

theorem primeQuotientMax [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    {H : Subgroup X} (hc : IsCoatom H) : H.Normal ∧ H.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent X := hg.isNilpotent
  have hn := normalizer_eq_top_iff.mp
    (hc.2 _ (Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hc.1)))
  refine ⟨hn, ?_⟩
  have : Nontrivial (X ⧸ H) := not_subsingleton_iff_nontrivial.mp fun h =>
    hc.1 (QuotientGroup.subgroup_eq_top_of_subsingleton H h)
  obtain ⟨k,hk,he⟩ := (hg.to_quotient H).nontrivial_iff_card.mp this
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := X ⧸ H) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  let q := QuotientGroup.mk' H
  have hq := QuotientGroup.mk'_surjective H
  have hkq : q.ker = H := QuotientGroup.ker_mk' H
  have hgt : H < (zpowers x).comap q := by
    refine lt_of_le_of_ne (hkq.ge.trans (ker_le_comap q _)) fun h => ?_
    obtain ⟨y,hy⟩ := hq x
    have hy' : y ∈ H := h.ge (show q y ∈ zpowers x by rw [show q y = x from hy]; exact mem_zpowers _)
    have he' : x = 1 := hy.symm.trans ((QuotientGroup.eq_one_iff _).mpr hy')
    exact (orderOf_eq_prime_iff.mp hx).2 he'
  have htop : zpowers x = ⊤ := comap_injective hq ((hc.2 _ hgt).trans (comap_top q).symm)
  rw [index_eq_card,← card_top,← htop,Nat.card_zpowers,hx]

theorem basisElementary [Finite X] (hp : p.Prime) (hg : IsPGroup p X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hall (z : X) (hz : ∀ (H : Subgroup X), IsCoatom H → z ∈ H) : z ∈ frattini X := by
    change z ∈ ⨅ H ∈ {H : Subgroup X | IsCoatom H}, H
    simp only [Subgroup.mem_iInf,Set.mem_ofPred_eq]
    exact hz
  constructor
  · intro a _ b _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) b
    rw [← map_mul,← map_mul]
    apply QuotientGroup.eq.mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    have : IsCyclic (X ⧸ H) := isCyclic_of_prime_card (H.index_eq_card.symm.trans hi)
    apply QuotientGroup.eq.mp
    let r := QuotientGroup.mk' H
    change r (x*y) = r (y*x)
    rw [map_mul,map_mul]
    obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ H)
    obtain ⟨i,hi⟩ := hg (r x)
    obtain ⟨j,hj⟩ := hg (r y)
    rw [← hi,← hj]
    exact (Commute.refl g).zpow_zpow i j
  · intro a _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (x ^ p) = 1
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans
      (dvd_of_eq (H.index_eq_card.symm.trans hi)))

/-- Burnside's basis theorem: a noncyclic p-group has an elementary Frattini
quotient with at least two generators. -/
theorem basisQuotient [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    (hn : ¬ IsCyclic X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) ∧ p < Nat.card (X ⧸ frattini X) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨basisElementary hp hg, ?_⟩
  by_contra! h
  have hcy : IsCyclic (X ⧸ frattini X) := by
    rcases subsingleton_or_nontrivial (X ⧸ frattini X) with h0|h0
    · exact isCyclic_of_subsingleton
    obtain ⟨n,hn,he⟩ := (hg.to_quotient (frattini X)).nontrivial_iff_card.mp h0
    exact isCyclic_of_prime_card (le_antisymm h (by rw [he]; exact Nat.le_self_pow hn.ne' p))
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ frattini X)
  let q := QuotientGroup.mk' (frattini X)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) w
  apply hn
  refine _root_.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,frattini_nongenerating ?_⟩
  apply (Subgroup.eq_top_iff' _).mpr
  intro y
  obtain ⟨n,hn⟩ := hw (q y)
  have hm : (x ^ n)⁻¹ * y ∈ frattini X := QuotientGroup.eq.mp ((map_zpow q x n).trans hn)
  simpa using mul_mem_sup (show x ^ n ∈ zpowers x from mem_zpowers_iff.mpr ⟨n,rfl⟩) hm

section Linearize

theorem torsionAdd (hx : IsElemAb p (⊤ : Subgroup X)) (x : Additive X) : p • x = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul,hx.2 _ (Subgroup.mem_top _)]
  rfl

theorem unipotent {U : Type} [CommGroup U] [Nontrivial U] [Fact p.Prime]
    [Module (ZMod p) (Additive U)] (a : MulAut U) {n : ℕ} (ha : a ^ p ^ n = 1) :
    ((MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p -
      (1 : Module.End (ZMod p) (Additive U))) ^ p ^ n = 0 := by
  let f : Module.End (ZMod p) (Additive U) :=
    (MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p
  have : CharP (Module.End (ZMod p) (Additive U)) p :=
    (RingHom.charP_iff_charP (algebraMap (ZMod p) _) p).mp inferInstance
  have h (m : ℕ) (x : U) : (f ^ m) (Additive.ofMul x) = Additive.ofMul ((a ^ m) x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',pow_succ',Module.End.mul_apply,ih,MulAut.mul_apply]; rfl
  have hf : f ^ p ^ n = 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := Additive.ofMul.surjective y
    rw [h,ha]
    rfl
  change (f - 1) ^ p ^ n = 0
  rw [sub_pow_char_pow_of_commute p n (Commute.one_right f),hf,one_pow,sub_self]

theorem jordanHomComm {X Y : Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
    [Fact p.Prime] [Module (ZMod p) (Additive X)] [Module (ZMod p) (Additive Y)]
    (a : MulAut X) (b : MulAut Y) {n : ℕ} (ha : a ^ p ^ n = 1) (hb : b ^ p ^ n = 1) :
    min (Nat.card X) (Nat.card Y) ≤ Nat.card (intertwine a b) := by
  have : Nonempty (intertwine a b) := ⟨⟨1,fun x => (map_one b).symm⟩⟩
  rcases subsingleton_or_nontrivial X with h|h
  · apply (min_le_left _ _).trans
    rw [Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩]
    exact Nat.card_pos
  rcases subsingleton_or_nontrivial Y with h|h
  · apply (min_le_right _ _).trans
    rw [Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩]
    exact Nat.card_pos
  let s : Module.End (ZMod p) (Additive X) :=
    (MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p
  let t : Module.End (ZMod p) (Additive Y) :=
    (MonoidHom.toAdditive b.toMonoidHom).toZModLinearMap p
  have bound := Blocks.floorBound (s - 1) (t - 1) (p ^ n) (unipotent a ha) (unipotent b hb)
  let lift : Blocks.maps (s-1) (t-1) → intertwine a b := fun f =>
    ⟨MonoidHom.toAdditive.symm f.val.toAddMonoidHom, fun x => by
      have h := f.property (Additive.ofMul x)
      rw [LinearMap.sub_apply, LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,
        map_sub,sub_left_inj] at h
      exact congrArg Additive.toMul h⟩
  have hi : Function.Injective lift := by
    intro f g e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrArg Additive.ofMul (DFunLike.congr_fun (congrArg Subtype.val e) x.toMul)
  rw [Nat.card_congr (Additive.ofMul (α := X)),Nat.card_congr (Additive.ofMul (α := Y))]
  exact bound.trans (Nat.card_le_card_of_injective lift hi)

theorem manyHomComm {X Y : Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
    [hp : Fact p.Prime] [Module (ZMod p) (Additive X)] [Module (ZMod p) (Additive Y)]
    {k : ℕ} (hd : p ^ k ≤ Nat.card X) : Nat.card Y ^ k ≤ Nat.card (X →* Y) := by
  have : Module.Finite (ZMod p) (Additive X) := Module.Finite.of_finite
  have h := Nat.card_congr (Module.finBasis (ZMod p) (Additive X)).equivFun.toEquiv
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at h
  rw [Nat.card_congr (Additive.ofMul (α := X)),h] at hd
  have hk := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hd
  let e : (X →* Y) ≃ (Fin (Module.finrank (ZMod p) (Additive X)) → Additive Y) :=
    MonoidHom.toAdditive.trans ((AddMonoidHom.toZModLinearMapEquiv p).toEquiv.trans
      ((Module.finBasis (ZMod p) (Additive X)).constr (ZMod p)).symm.toEquiv)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_congr (Additive.ofMul (α := Y))]
  exact Nat.pow_le_pow_right Nat.card_pos hk

abbrev commOfElementary (hx : IsElemAb p (⊤ : Subgroup X)) : CommGroup X :=
  { ‹Group X› with mul_comm := fun x y => hx.1 x (Subgroup.mem_top _) y (Subgroup.mem_top _) }

theorem jordanHom [Finite X] [Finite Y] (hp : p.Prime)
    (hx : IsElemAb p (⊤ : Subgroup X)) (hy : IsElemAb p (⊤ : Subgroup Y))
    (a : MulAut X) (b : MulAut Y) {n : ℕ} (ha : a ^ p ^ n = 1) (hb : b ^ p ^ n = 1) :
    min (Nat.card X) (Nat.card Y) ≤ Nat.card (intertwine a b) := by
  let gx := commOfElementary hx
  let gy := commOfElementary hy
  have : Fact p.Prime := ⟨hp⟩
  let mx : Module (ZMod p) (Additive X) := AddCommGroup.zmodModule (torsionAdd hx)
  let my : Module (ZMod p) (Additive Y) := AddCommGroup.zmodModule (torsionAdd hy)
  exact jordanHomComm a b ha hb

theorem manyHom [Finite X] [Finite Y] (hp : p.Prime)
    (hx : IsElemAb p (⊤ : Subgroup X)) (hy : IsElemAb p (⊤ : Subgroup Y))
    {k : ℕ} (hd : p ^ k ≤ Nat.card X) : Nat.card Y ^ k ≤ Nat.card (X →* Y) := by
  let gx := commOfElementary hx
  let gy := commOfElementary hy
  have : Fact p.Prime := ⟨hp⟩
  let mx : Module (ZMod p) (Additive X) := AddCommGroup.zmodModule (torsionAdd hx)
  let my : Module (ZMod p) (Additive Y) := AddCommGroup.zmodModule (torsionAdd hy)
  exact manyHomComm hd

end Linearize

theorem quotientAction {N : Subgroup X} [N.Normal] (a : MulAut X)
    (hn : N.map a.toMonoidHom = N) {k : ℕ} (ha : a ^ k = 1) :
    ∃ b : MulAut (X ⧸ N), b ^ k = 1 ∧
      ∀ x : X, b (QuotientGroup.mk' N x) = QuotientGroup.mk' N (a x) := by
  let b := QuotientGroup.congr N N a hn
  have step (x : X) : b (QuotientGroup.mk' N x) = QuotientGroup.mk' N (a x) :=
    QuotientGroup.congr_mk N N a hn x
  refine ⟨b,?_,step⟩
  apply MulEquiv.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N w
  have act (i : ℕ) : (b ^ i) (QuotientGroup.mk' N x) = QuotientGroup.mk' N ((a ^ i) x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', MulAut.mul_apply, ih, step, MulAut.mul_apply]
  rw [act, ha]
  rfl

theorem quotientHomInj (N : Subgroup X) [N.Normal] :
    Function.Injective (fun f : (X ⧸ N) →* Y => f.comp (QuotientGroup.mk' N)) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N w
  exact DFunLike.congr_fun e x

theorem jordanLower [Finite X] [Finite Y] (hp : p.Prime) (hg : IsPGroup p X)
    (hn : ¬ IsCyclic X) (hy : IsElemAb p (⊤ : Subgroup Y)) (hr : p < Nat.card Y)
    (a : MulAut X) (b : MulAut Y) {n : ℕ} (ha : a ^ p ^ n = 1) (hb : b ^ p ^ n = 1) :
    p < Nat.card (intertwine a b) := by
  obtain ⟨hx,hd⟩ := basisQuotient hp hg hn
  obtain ⟨a',ha',he⟩ := quotientAction a
    (characteristic_iff_map_eq.mp (inferInstance : (frattini X).Characteristic) a) ha
  let lift : intertwine a' b → intertwine a b := fun f =>
    ⟨f.val.comp (QuotientGroup.mk' (frattini X)), fun x => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← he, f.property]⟩
  have hi : Function.Injective lift := fun _ _ h =>
    Subtype.ext (quotientHomInj (frattini X) (congrArg Subtype.val h))
  exact (lt_min hd hr).trans_le ((jordanHom hp hx hy a' b ha' hb).trans
    (Nat.card_le_card_of_injective lift hi))

theorem centerElementary (hz : ZElem p P) : IsElemAb p (⊤ : Subgroup (center P)) :=
  ⟨fun x _ y _ => Subtype.ext (mem_center_iff.mp y.property x),
    fun x _ => Subtype.ext (hz _ x.property)⟩

theorem centerAction (a : MulAut P) {k : ℕ} (ha : a ^ k = 1) :
    (centerCongr a : MulAut (center P)) ^ k = 1 := by
  apply MulEquiv.ext
  intro x
  have act (i : ℕ) : (((centerCongr a : MulAut (center P)) ^ i) x : P) = (a ^ i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ih]
      rfl
  apply Subtype.ext
  rw [act, ha]
  rfl

theorem fixedShifts [Finite P] (hp : p.Prime) (he : Edge p P) (hz : ZElem p P)
    (hr : p < Nat.card (center P)) {M : Subgroup P} [M.Normal] (hchar : M.Characteristic)
    (hzM : center P ≤ M) (hc : M < centralizer (M : Set P))
    (hi : (inner P ⊔ full M).index = p) : p < Nat.card (center (MulAut P)) := by
  obtain ⟨a,hgen⟩ := supplementGenerator hp hi
  obtain ⟨n,ha⟩ := he.2.1 a
  obtain ⟨b,hb,hq⟩ := quotientAction a (characteristic_iff_map_eq.mp hchar a) ha
  have h := jordanLower hp (he.1.to_quotient M) (quotientNoncyclic hzM hc)
    (centerElementary hz) hr b (centerCongr a) hb (centerAction a ha)
  let lift : intertwine b (centerCongr a) → center (MulAut P) := fun f =>
    ⟨translate hzM f.val, translate_central hzM f.val a hgen fun x => by
      rw [← hq, f.property]
      rfl⟩
  exact h.trans_le (Nat.card_le_card_of_injective lift fun _ _ e =>
    Subtype.ext (translate_inj hzM (congrArg Subtype.val e)))

theorem allShifts [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : ZElem p P)
    {M : Subgroup P} [M.Normal] (hzM : center P ≤ M) (hc : M < centralizer (M : Set P))
    (ht : inner P ⊔ full M = ⊤) : Nat.card (center P) ^ 2 ≤ Nat.card (center (MulAut P)) := by
  obtain ⟨hx,hd⟩ := basisQuotient hp (hg.to_quotient M) (quotientNoncyclic hzM hc)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := ((hg.to_quotient M).to_quotient (frattini (P ⧸ M))).exists_card_eq
  have h := manyHom hp hx (centerElementary hz) (k := 2) (by
    rw [hi] at hd ⊢
    have hi' : 1 < i := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hd)
    exact Nat.pow_le_pow_right hp.pos hi')
  let lift : ((P ⧸ M) →* center P) → center (MulAut P) := fun f =>
    ⟨translate hzM f, translate_central hzM f 1 (by simp [ht]) (fun _ => rfl)⟩
  exact h.trans ((Nat.card_le_card_of_injective _ (quotientHomInj (Y := center P)
    (frattini (P ⧸ M)))).trans (Nat.card_le_card_of_injective lift fun _ _ e =>
      translate_inj hzM (congrArg Subtype.val e)))

end Jordan

section Budget

theorem primeCentralCount [Finite P] (hp : p.Prime) (hz : ZElem p P)
    {J : Subgroup P} [J.Normal] (hi : J.index = p) (hzj : center P ≤ J) :
    Nat.card (center P) ≤ Nat.card (shifts J (center P) hzj) := by
  have : Fact p.Prime := ⟨hp⟩
  have hj : Nat.card (P ⧸ J) = p := J.index_eq_card.symm.trans hi
  have : IsCyclic (P ⧸ J) := isCyclic_of_prime_card hj
  have hx : IsElemAb p (⊤ : Subgroup (P ⧸ J)) := by
    refine ⟨fun x _ y _ => ?_,fun x _ => ?_⟩
    · obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ J)
      obtain ⟨m,rfl⟩ := hg x
      obtain ⟨n,rfl⟩ := hg y
      exact (Commute.refl g).zpow_zpow m n
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (dvd_of_eq hj))
  have h := manyHom hp hx (centerElementary hz) (k := 1) (by rw [pow_one,hj])
  rw [pow_one] at h
  exact h.trans (translationCount hzj le_rfl)

theorem disjointProduct [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {B C : Subgroup P} (hb : IsElemAb p B) (hc : IsElemAb p C)
    (hcomm : ∀ x ∈ B, ∀ y ∈ C, Commute x y) (hd : Disjoint B C) :
    Nat.card B * Nat.card C ≤ p ^ eaRank p P := by
  let f : B × C → (B ⊔ C : Subgroup P) :=
    fun z => ⟨z.1 * z.2, mul_mem_sup z.1.property z.2.property⟩
  have hi : Function.Injective f := fun _ _ e =>
    mul_injective_of_disjoint hd (congrArg Subtype.val e)
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective f hi).trans (elemBound hp hg (elemJoin hb hc hcomm))

end Budget

section Cochains

variable {V : Type} [Group V]

/-- Unnormalized inhomogeneous 2-cocycles for the action on L by conjugation
through q. We test the identity on lifts, so no coset section is needed. -/
abbrev two (q : P →* V) (L : Subgroup P) :=
  {c : V → V → L // ∀ x y z : P,
    (c (q x) (q y) : P) * c (q (x*y)) (q z) =
      (x * (c (q y) (q z) : P) * x⁻¹) * c (q x) (q (y*z))}

abbrev one (q : P →* V) (L : Subgroup P) :=
  {c : V → L // ∀ x y : P,
    (c (q (x*y)) : P) = (c (q x) : P) * (x * (c (q y) : P) * x⁻¹)}

theorem actionEq {M : Subgroup P} {q : P →* V}
    (hc : q.ker ≤ centralizer (M : Set P)) {x y m : P} (hm : m ∈ M)
    (he : q x = q y) : x * m * x⁻¹ = y * m * y⁻¹ := by
  have hk : y⁻¹ * x ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  have h := mem_centralizer_iff.mp (hc hk) m hm
  calc
    _ = y * (y⁻¹ * x * m) * x⁻¹ := by group
    _ = _ := by rw [← h]; group

theorem boundary (q : P →* V) (hq : Function.Surjective q) {M : Subgroup P}
    (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hc : q.ker ≤ centralizer (M : Set P)) :
    ∃ d : (V → M) →* (V → V → M), ∀ (u : V → M) (x y : P),
      (d u (q x) (q y) : P) =
        u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ := by
  choose s hs using hq
  let t (i : V) : MulAut M := MulAut.conjNormal (s i)
  let d (u : V → M) (i j : V) := u i * t i (u j) * (u (i*j))⁻¹
  have hcomm (a b : M) : a*b=b*a := Subtype.ext (hab _ a.property _ b.property)
  have hm (u v : V → M) : d (u*v) = d u * d v := by
    funext i j
    simp only [d,Pi.mul_apply,map_mul,mul_inv_rev]
    have : Std.Commutative (fun a b : M => a*b) := ⟨hcomm⟩
    ac_rfl
  refine ⟨{toFun := d, map_one' := by ext i j; simp [d], map_mul' := hm},?_⟩
  intro u x y
  change (u (q x) : P) * (s (q x) * (u (q y) : P) * (s (q x))⁻¹) *
    (u (q x * q y) : P)⁻¹ = _
  rw [actionEq hc (u _).property (hs (q x)), map_mul]

theorem liftedBoundary (q : P →* V) (hq : Function.Surjective q)
    {M : Subgroup P} (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hc : q.ker ≤ centralizer (M : Set P)) (u : V → M) :
    ∃ c : two q M, ∀ x y : P, (c.val (q x) (q y) : P) =
      u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ := by
  obtain ⟨d,hd⟩ := boundary q hq hn hab hc
  refine ⟨⟨d u, ?_⟩,hd u⟩
  intro x y z
  rw [hd u x y,hd u (x*y) z,hd u x (y*z),← mul_assoc (x * _ * x⁻¹),
    ← mul_assoc (x * _ * x⁻¹),
    hab _ (hn.conj_mem _ (d u (q y) (q z)).property x) _ (u _).property,hd u y z,mul_assoc x y z]
  group

/-- Factor set of the central extension P/L → V, expressed on lifts. -/
theorem centralCoordinates (q : P →* V) (hq : Function.Surjective q)
    {L : Subgroup P} [L.Normal] (hl : L ≤ q.ker)
    (hcent : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ L) :
    let R := q.ker.map (QuotientGroup.mk' L)
    ∃ (a : P → R) (b : V → V → R),
      (∀ x y, a (x*y) = a x * a y * b (q x) (q y)) ∧
      (∀ i j k, b i j * b (i*j) k = b j k * b i (j*k)) ∧
      (∃ s : V → P, (∀ i, q (s i) = i) ∧ ∀ i j,
        (b i j : P ⧸ L) = QuotientGroup.mk' L (s i * s j * (s (i*j))⁻¹)) ∧
      (∀ l ∈ L, ∀ x, a (l*x) = a x) ∧
      (∀ t : R, ∃ n ∈ q.ker, ∀ x, a (n*x) = t * a x) := by
  let π := QuotientGroup.mk' L
  let R := q.ker.map π
  choose s hs using fun i => hq i
  have hr : R ≤ center (P ⧸ L) := by
    rintro _ ⟨n,hn,rfl⟩
    apply mem_center_iff.mpr
    intro w
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L w
    have h := (QuotientGroup.eq_one_iff _).mpr (hcent n hn x)
    change π (n*x*n⁻¹*x⁻¹) = 1 at h
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  let a (x : P) : R := ⟨π (x * (s (q x))⁻¹),mem_map_of_mem π
    (show x * (s (q x))⁻¹ ∈ q.ker by rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel])⟩
  let b (i j : V) : R := ⟨π (s i * s j * (s (i*j))⁻¹),mem_map_of_mem π
    (show s i * s j * (s (i*j))⁻¹ ∈ q.ker by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs,hs,hs,mul_inv_cancel])⟩
  have mul (x y : P) : a (x*y) = a x * a y * b (q x) (q y) := by
    apply Subtype.ext
    have h := mem_center_iff.mp (hr (a y).property) (π (s (q x)))
    simp only [a,b,Subgroup.coe_mul,map_mul,map_inv] at h ⊢
    rw [mul_assoc (π x * _), ← mul_assoc (π y * _), ← mul_assoc (π y * _), ← h]
    group
  have normal (n : P) (hn : n ∈ q.ker) (x : P) :
      (a (n*x) : P ⧸ L) = π n * (a x : P ⧸ L) := by
    simp only [a,map_mul,MonoidHom.mem_ker.mp hn,one_mul,mul_assoc]
  refine ⟨a,b,mul,?_,⟨s,hs,fun _ _ => rfl⟩,?_,?_⟩
  · intro i j k
    obtain ⟨x,rfl⟩ := hq i
    obtain ⟨y,rfl⟩ := hq j
    obtain ⟨z,rfl⟩ := hq k
    have e := congrArg a (mul_assoc x y z)
    rw [mul,mul,mul,mul,map_mul,map_mul] at e
    have comm : b (q x) (q y) * a z = a z * b (q x) (q y) :=
      Subtype.ext (mem_center_iff.mp (hr (a z).property) _)
    rw [mul_assoc (a x * a y),comm] at e
    simp only [mul_assoc,mul_left_cancel_iff] at e
    exact e
  · intro l h x
    apply Subtype.ext
    rw [normal l (hl h),show π l = 1 from (QuotientGroup.eq_one_iff _).mpr h,one_mul]
  · rintro ⟨_,n,hn,rfl⟩
    exact ⟨n,hn,fun x => Subtype.ext (normal n hn x)⟩

theorem rawShift {L K : Subgroup P} (hlk : L ≤ K) (u : P → L)
    (hfix : ∀ l ∈ K, ∀ x, u (l*x) = u x)
    (hc : ∀ x y, (u (x*y) : P) = u x * (x * (u y : P) * x⁻¹)) :
    ∃ a : shifts K L hlk, ∀ x, a.val x = (u x : P) * x := by
  let a : MulAut P :=
    { toFun := fun x => (u x : P) * x
      invFun := fun x => (u x : P)⁻¹ * x
      left_inv := by intro x; simp only [hfix _ (hlk (u x).property),inv_mul_cancel_left]
      right_inv := by intro x; simp only [hfix _ (hlk (L.inv_mem (u x).property)),mul_inv_cancel_left]
      map_mul' := by intro x y; rw [hc]; group }
  refine ⟨⟨a,?_,?_⟩,fun _ => rfl⟩
  · intro l h
    have h1 : (u 1 : P) = 1 := by
      have h : (u 1 : P) = (u 1 : P) * (u 1 : P) := by simpa using hc 1 1
      exact (mul_left_cancel ((mul_one _).trans h)).symm
    have h2 := hfix l h 1
    rw [mul_one] at h2
    change (u l : P) * l = l
    rw [h2,h1,one_mul]
  · intro x
    change (u x : P) * x * x⁻¹ ∈ L
    rw [mul_inv_cancel_right]
    exact (u _).property

theorem obstructionKernel [Finite P] [Finite V] {R : Type} [Group R] [Finite R]
    (q : P →* V) (hq : Function.Surjective q) {L K : Subgroup P} (hlk : L ≤ K)
    (a : P → R) (b : V → V → R)
    (ha : ∀ x y, a (x*y) = a x * a y * b (q x) (q y))
    (hl : ∀ l ∈ K, ∀ x, a (l*x) = a x) (hlq : K ≤ q.ker)
    (hr : ∀ t : R, ∃ n ∈ q.ker, ∀ x, a (n*x) = t * a x)
    {B : Type} [Finite B] (f : B → R →* center P) (u : B → V → L)
    (hi : ∀ i j, f i = f j → u i = u j → i = j)
    (hz : center P ≤ L)
    (he : ∀ i x y, (u i (q x) : P) * (x * (u i (q y) : P) * x⁻¹) *
       (u i (q (x*y)) : P)⁻¹ = f i (b (q x) (q y))) :
    Nat.card B ≤ Nat.card (shifts K L hlk) := by
  let c (i : B) (x : P) : L :=
    ⟨(f i (a x) : P) * u i (q x), L.mul_mem (hz (f i _).property) (u i _).property⟩
  have hfix (i : B) (l : P) (h : l ∈ K) (x : P) : c i (l*x) = c i x := by
    simp only [c,hl l h,map_mul,MonoidHom.mem_ker.mp (hlq h),one_mul]
  have hmul (i : B) (x y : P) :
      (c i (x*y) : P) = c i x * (x * (c i y : P) * x⁻¹) := by
    have h := mul_inv_eq_iff_eq_mul.mp (he i x y)
    simp only [c,ha,map_mul,Subgroup.coe_mul] at h ⊢
    rw [mul_assoc _ (f i (b _ _) : P),← h]
    rw [← mul_assoc x, mem_center_iff.mp (f i (a y)).property x]
    simp only [mul_assoc]
    rw [← mul_assoc (u i (q x) : P) (f i (a y) : P),mem_center_iff.mp (f i (a y)).property,mul_assoc]
  choose sh hsh using fun i => rawShift hlk (c i) (hfix i) (hmul i)
  apply Nat.card_le_card_of_injective sh
  intro i j hij
  have e (x : P) : (f i (a x) : P) * u i (q x) = (f j (a x) : P) * u j (q x) := by
    have e := hsh i x
    rw [hij,hsh] at e
    exact mul_right_cancel e.symm
  have hf : f i = f j := by
    ext t
    obtain ⟨n,hn,ht⟩ := hr t
    have h := e (n*1)
    rw [ht,map_mul,map_mul,map_mul,Subgroup.coe_mul,Subgroup.coe_mul,
      MonoidHom.mem_ker.mp hn,one_mul,mul_assoc,mul_assoc,e] at h
    exact mul_right_cancel h
  apply hi i j hf
  funext w
  obtain ⟨x,rfl⟩ := hq w
  have h := e x
  rw [hf] at h
  exact Subtype.ext (mul_left_cancel h)

theorem multiplyTwo {q : P →* V} {M S : Subgroup P} (hn : M.Normal)
    (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x) (hk : S ≤ M) (c : two q M) (b : two q S) :
    ∃ e : two q M, ∀ i j, (e.val i j : P) = c.val i j * (b.val i j : P) := by
  let e (i j : V) : M := ⟨(c.val i j : P) * (b.val i j : P),M.mul_mem (c.val i j).property
    (hk (b.val i j).property)⟩
  refine ⟨⟨e,?_⟩,fun _ _ => rfl⟩
  intro x y z
  simp only [e]
  rw [mul_assoc (c.val (q x) (q y) : P),← mul_assoc (b.val (q x) (q y) : P),
    hab _ (hk (b.val _ _).property) _ (c.val _ _).property,
    mul_assoc (c.val (q (x*y)) (q z) : P),← mul_assoc,c.property,b.property]
  have h := hab _ (c.val (q x) (q (y*z))).property _
    (hn.conj_mem _ (hk (b.val (q y) (q z)).property) x)
  rw [mul_assoc (x * _ * x⁻¹),← mul_assoc (c.val (q x) (q (y*z)) : P),h]
  group

/-- The inverse image in Z² of the image of the scalar obstruction map
`s ↦ [βs]`. Keeping boundaries avoids quotienting cochains. -/
abbrev obstructionSpace {R : Type} [Group R] (q : P →* V) (L : Subgroup P)
    (b : V → V → R) :=
  {c : two q L // ∃ (f : R →* center P) (u : V → L), ∀ x y : P,
    (c.val (q x) (q y) : P) =
      u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ *
        (f (b (q x) (q y)) : P)⁻¹}

/-- For any central kernel R = ker(q)/K, count simultaneous restrictions R → Z(P).
The obstruction is the coboundary of a cochain divided by the factor set
pushed forward along the restriction. Its kernel embeds in the shifts. -/
theorem restrictionCount [Finite P] [Finite V] (q : P →* V) (hq : Function.Surjective q)
    {L K : Subgroup P} [hn : L.Normal] [K.Normal] (hlk : L ≤ K)
    (hab : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x)
    (hz : center P ≤ L) (hl : K ≤ q.ker) (hc : q.ker ≤ centralizer (L : Set P))
    (hcent : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ K) :
    let R := q.ker.map (QuotientGroup.mk' K)
    ∃ b : V → V → R,
      (∀ i j k, b i j * b (i*j) k = b j k * b i (j*k)) ∧
      (∃ s : V → P, (∀ i, q (s i) = i) ∧ ∀ i j,
        (b i j : P ⧸ K) = QuotientGroup.mk' K (s i * s j * (s (i*j))⁻¹)) ∧
      Nat.card (R →* center P) * Nat.card L ^ Nat.card V ≤
        Nat.card (obstructionSpace q L b) * Nat.card (shifts K L hlk) := by
  let R := q.ker.map (QuotientGroup.mk' K)
  obtain ⟨a,b,ha,hb,hs,hl',hr⟩ := centralCoordinates q hq hl hcent
  refine ⟨b,hb,hs,?_⟩
  obtain ⟨d,hd⟩ := boundary q hq hn hab hc
  let _ : CommGroup (center P) :=
    { (inferInstance : Group (center P)) with
      mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x) }
  let Y := (R →* center P) × (V → L)
  have : Finite (R →* center P) := Finite.of_injective (fun f => ⇑f)
    (fun f g h => DFunLike.ext' h)
  have : Finite Y := by unfold Y; infer_instance
  let c (z : Y) (i j : V) : L := d z.2 i j * (inclusion hz (z.1 (b i j)))⁻¹
  have hcomm (x y : L) : x * y = y * x := Subtype.ext (hab _ x.property _ y.property)
  let δ : Y →* (V → V → L) :=
    { toFun := c
      map_one' := by funext i j; simp [c]
      map_mul' := by
        intro x y
        funext i j
        simp only [c,Y, Prod.snd_mul,Prod.fst_mul,map_mul,Pi.mul_apply,
          MonoidHom.mul_apply,mul_inv_rev]
        have : Std.Commutative (fun x y : L => x*y) := ⟨hcomm⟩
        ac_rfl }
  have him : Nat.card δ.range ≤ Nat.card (obstructionSpace q L b) := by
    have im (w : δ.range) : ∃ e : obstructionSpace q L b, e.val.val = w.val := by
      obtain ⟨_,z,rfl⟩ := w
      obtain ⟨u,hu⟩ := liftedBoundary q hq hn hab hc z.2
      have hδ : u.val = d z.2 := by
        funext i j
        obtain ⟨x,rfl⟩ := hq i
        obtain ⟨y,rfl⟩ := hq j
        exact Subtype.ext ((hu x y).trans (hd _ x y).symm)
      let v (i j : V) := (z.1 (b i j))⁻¹
      have hv (x y t : P) : (v (q x) (q y) : P) * v (q (x*y)) (q t) =
          (x * (v (q y) (q t) : P) * x⁻¹) * v (q x) (q (y*t)) := by
        rw [mem_center_iff.mp (v (q y) (q t)).property, mul_inv_cancel_right,map_mul,map_mul]
        have e := congrArg (fun r => (z.1 r)⁻¹) (hb (q x) (q y) (q t))
        simp only [map_mul,mul_inv] at e
        exact congrArg Subtype.val e
      obtain ⟨e,he⟩ := multiplyTwo hn hab hz u ⟨v,hv⟩
      refine ⟨⟨e,z.1,z.2,?_⟩,?_⟩
      · intro x y
        rw [he,hδ,hd]
        rfl
      funext i j
      apply Subtype.ext
      rw [he,hδ]
      rfl
    choose g hg using im
    exact Nat.card_le_card_of_injective g fun i j h =>
      Subtype.ext (by rw [← hg,← hg,h])
  have hker : Nat.card δ.ker ≤ Nat.card (shifts K L hlk) := by
    refine obstructionKernel q hq hlk a b ha hl' hl hr (fun z : δ.ker => z.val.1)
      (fun z => z.val.2) (fun i j h k => Subtype.ext (Prod.ext h k)) hz ?_
    intro z x y
    have e := congrFun (congrFun (MonoidHom.mem_ker.mp z.property) (q x)) (q y)
    change d z.val.2 (q x) (q y) * (inclusion hz (z.val.1 (b (q x) (q y))))⁻¹ = 1 at e
    rw [← hd, mul_inv_eq_one.mp e]
    rfl
  have h := Nat.mul_le_mul him hker
  rw [rangeCount, show Nat.card Y = Nat.card (R →* center P) * Nat.card L ^ Nat.card V by
    unfold Y; rw [Nat.card_prod,Nat.card_fun]] at h
  exact h

/-- L2p4 (3), Lp5b §1: the scalar obstruction has rank at most h.
The boundary factor |L|^|V| / |Z¹| is included on both sides. -/
theorem obstructionRank [Finite P] [Finite V] {R : Type} [Group R] [Finite R]
    (hp : p.Prime) (hg : IsPGroup p P) (q : P →* V) (hq : Function.Surjective q)
    {L : Subgroup P} [L.Normal] (he : IsElemAb p L) (hz : center P ≤ L)
    (hc : q.ker ≤ centralizer (L : Set P)) (hr : Nat.card R = p)
    (b : V → V → R) (hb : ∀ i j k, b i j * b (i*j) k = b j k * b i (j*k)) :
    Nat.card (obstructionSpace q L b) * Nat.card L ≤ Nat.card (center P) * Nat.card L ^ Nat.card V := by
  sorry

/-- L2p4 §2, Lp5b §1: equality of obstruction rank and h implies j = h.
Thus the scalar obstruction surjects on H², i.e. its preimage is all Z². -/
theorem obstructionSurjective [Finite P] [Finite V] {R : Type} [Group R] [Finite R]
    (hp : p.Prime) (hg : IsPGroup p P) (q : P →* V) (hq : Function.Surjective q)
    {L : Subgroup P} [L.Normal] (he : IsElemAb p L) (hz : center P ≤ L)
    (hc : q.ker ≤ centralizer (L : Set P)) (hr : Nat.card R = p)
    (b : V → V → R) (hb : ∀ i j k, b i j * b (i*j) k = b j k * b i (j*k))
    (heq : Nat.card (obstructionSpace q L b) * Nat.card L =
      Nat.card (center P) * Nat.card L ^ Nat.card V) :
    Nat.card (two q L) = Nat.card (obstructionSpace q L b) := by
  sorry

/-- L2p4 (4): improve by one dimension when the scalar cocycle lifts to
the factor set in an elementary kernel and all fixed vectors lie in L. -/
theorem liftedObstructionRank [Finite P] [Finite V]
    (hp : p.Prime) (hg : IsPGroup p P) (q : P →* V) (hq : Function.Surjective q)
    {L : Subgroup P} [L.Normal] (he : IsElemAb p q.ker) (hz : center P ≤ L)
    (hl : L ≤ q.ker) (hi : Nat.card q.ker = p * Nat.card L)
    (hc : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ L)
    (b : V → V → q.ker.map (QuotientGroup.mk' L))
    (hs : ∃ s : V → P, (∀ i, q (s i) = i) ∧ ∀ i j,
      (b i j : P ⧸ L) = QuotientGroup.mk' L (s i * s j * (s (i*j))⁻¹)) :
    Nat.card (obstructionSpace q L b) * Nat.card q.ker ≤
      Nat.card (center P) * Nat.card L ^ Nat.card V := by
  sorry

theorem lineAmount [Finite P] [Finite V] (hp : p.Prime) (hz : ZElem p P)
    (q : P →* V) {K : Subgroup P} [K.Normal] (hk : K ≤ q.ker)
    (hi : Nat.card q.ker = p * Nat.card K) :
    let R := q.ker.map (QuotientGroup.mk' K)
    Nat.card R = p ∧ Nat.card (center P) ≤ Nat.card (R →* center P) := by
  have : Fact p.Prime := ⟨hp⟩
  let R := q.ker.map (QuotientGroup.mk' K)
  have hr : Nat.card R = p := by
    have h := imageCount (QuotientGroup.mk' K) (M := q.ker)
      (by rw [QuotientGroup.ker_mk']; exact hk)
    rw [QuotientGroup.ker_mk',hi] at h
    exact Nat.mul_right_cancel Nat.card_pos h
  have : IsCyclic R := isCyclic_of_prime_card hr
  have hR : IsElemAb p (⊤ : Subgroup R) := by
    refine ⟨fun x _ y _ => ?_,fun x _ => ?_⟩
    · obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := R)
      obtain ⟨m,rfl⟩ := hg x
      obtain ⟨n,rfl⟩ := hg y
      exact (Commute.refl g).zpow_zpow m n
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (dvd_of_eq hr))
  refine ⟨hr,?_⟩
  simpa only [pow_one] using manyHom hp hR (centerElementary hz) (k := 1) (by rw [pow_one,hr])

theorem lineLowerBalance [Finite P] [Finite V] (hp : p.Prime) (hg : IsPGroup p P)
    (hz : ZElem p P) (q : P →* V) (hq : Function.Surjective q)
    {L K : Subgroup P} [L.Normal] [K.Normal] (he : IsElemAb p L) (hzl : center P ≤ L)
    (hlk : L ≤ K) (hk : K ≤ q.ker) (hc : q.ker ≤ centralizer (L : Set P))
    (hi : Nat.card q.ker = p * Nat.card K) (hcent : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ K) :
    Nat.card L ≤ Nat.card (shifts K L hlk) ∧
    (Nat.card (shifts K L hlk) ≤ Nat.card L →
     Nat.card (two q L) * Nat.card L = Nat.card L ^ Nat.card V * Nat.card (center P)) := by
  obtain ⟨hr,hamt⟩ := lineAmount hp hz q hk hi
  obtain ⟨b,hb,_,hcount⟩ := restrictionCount q hq hlk he.1 hzl hk hc hcent
  have hle := (Nat.mul_le_mul_right _ hamt).trans hcount
  have hbnd := obstructionRank hp hg q hq he hzl hc hr b hb
  have pos : 0 < Nat.card (obstructionSpace q L b) :=
    Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos Nat.card_pos (pow_pos Nat.card_pos _)) hle)
  refine ⟨Nat.le_of_mul_le_mul_left (hbnd.trans hle) pos,fun hd => ?_⟩
  have heq := le_antisymm hbnd (hle.trans (Nat.mul_le_mul_left _ hd))
  rw [obstructionSurjective hp hg q hq he hzl hc hr b hb heq,heq,mul_comm]

theorem hyperplaneLower [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    (hz : ZElem p P) {M L : Subgroup P} (hm : IsNormalMax p M)
    (hl : L.Normal) (hzl : center P ≤ L)
    (hlm : L ≤ M) (hi : Nat.card M = p * Nat.card L)
    (hc : ∀ x : P, ∀ m ∈ M, x * m * x⁻¹ * m⁻¹ ∈ L) :
    Nat.card M ≤ Nat.card (full L) := by
  have : M.Normal := hm.2
  let q := QuotientGroup.mk' M
  have hk : q.ker = M := QuotientGroup.ker_mk' _
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hc' : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ L := by
    intro n hn g
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using L.inv_mem (hc g n (hk.le hn))
  have hcen : q.ker ≤ centralizer (L : Set P) := fun x hx => mem_centralizer_iff.mpr
    fun y hy => hm.1.1.1 _ (hlm hy) _ (hk.le hx)
  have hi' : Nat.card q.ker = p * Nat.card L := by rw [hk]; exact hi
  have hlq := hlm.trans hk.ge
  have hab : ∀ x ∈ L, ∀ y ∈ L, x*y=y*x := fun _ h _ k => hm.1.1.1 _ (hlm h) _ (hlm k)
  obtain ⟨b,_,hs,hcount⟩ := restrictionCount q hq le_rfl hab hzl hlq hcen hc'
  have hle := (Nat.mul_le_mul_right _ (lineAmount hp hz q hlq hi').2).trans hcount
  have h := liftedObstructionRank hp hg q hq (by rw [hk]; exact hm.1.1) hzl hlq hi' hc' b hs
  rw [← hk]
  exact Nat.le_of_mul_le_mul_left (h.trans hle) (Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (Nat.mul_pos Nat.card_pos (pow_pos Nat.card_pos _)) hle))

theorem intermediateNormal {L K : Subgroup P} (hlk : L ≤ K) (hk : K ≤ upstairs L) :
    K.Normal := by
  constructor
  intro n hn g
  have h : g*n*g⁻¹*n⁻¹ ∈ L := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,MulAut.conj_apply] using L.inv_mem ((hk hn).2 g)
  simpa using K.mul_mem (hlk h) hn

theorem upstairsPower {L : Subgroup P} (he : IsElemAb p L) (hz : center P ≤ L)
    {x : P} (hx : x ∈ upstairs L) : x ^ p ∈ L := by
  apply hz
  rw [← conjKernel, MonoidHom.mem_ker, map_pow]
  exact (shiftsElem le_rfl he).2 _ hx

theorem nextLine [Finite P] (hp : p.Prime) {L K : Subgroup P}
    (he : IsElemAb p L) (hz : center P ≤ L) (hlk : L ≤ K) (hk : K ≤ upstairs L)
    {x : P} (hx : x ∈ upstairs L) (hxn : x ∉ K) :
    ∃ N : Subgroup P, K ≤ N ∧ N ≤ upstairs L ∧ N = K ⊔ zpowers x ∧ Nat.card N = p * Nat.card K := by
  have : Fact p.Prime := ⟨hp⟩
  have : K.Normal := intermediateNormal hlk hk
  let q := QuotientGroup.mk' K
  have hq : q.ker = K := QuotientGroup.ker_mk' _
  have ho : orderOf (q x) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (hlk (upstairsPower he hz hx)))
    (fun e => hxn ((QuotientGroup.eq_one_iff _).mp e))
  let N := K ⊔ zpowers x
  have hNK : K ≤ N := le_sup_left
  refine ⟨N,hNK,sup_le hk (zpowers_le.mpr hx),rfl,?_⟩
  have h := imageCount q (M := N) (hq.le.trans hNK)
  have heq : K.map q = ⊥ := by rw [Subgroup.map_eq_bot_iff]; exact hq.ge
  unfold N at *
  rw [Subgroup.map_sup,heq,bot_sup_eq,MonoidHom.map_zpowers,Nat.card_zpowers,ho,hq] at h
  exact h.symm

theorem nextBalance [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : ZElem p P)
    {L K N : Subgroup P} [L.Normal] [N.Normal] (he : IsElemAb p L)
    (hzl : center P ≤ L) (hlk : L ≤ K) (hkn : K ≤ N) (hn : N ≤ upstairs L)
    (hi : Nat.card N = p * Nat.card K) :
    Nat.card L ≤ Nat.card (shifts K L hlk) ∧
    (Nat.card (shifts K L hlk) ≤ Nat.card L →
     Nat.card (two (QuotientGroup.mk' N) L) * Nat.card L =
       Nat.card L ^ Nat.card (P ⧸ N) * Nat.card (center P)) := by
  have : K.Normal := intermediateNormal hlk (hkn.trans hn)
  have hk := QuotientGroup.ker_mk' N
  exact lineLowerBalance hp hg hz _ (QuotientGroup.mk'_surjective N) he hzl hlk
    (hkn.trans hk.ge) ((hk.le.trans hn).trans (upstairsLe _))
    (by rw [hk]; exact hi) (fun _ h _ => hlk ((hn (hk.le h)).2 _))

/-- Two independent central lines give at least |S||L| shifts if fixing
the first line costs enough to attain equality in (3) on the second.
This counts simultaneous restrictions instead of using the splitting lemma. -/
theorem planeBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : ZElem p P)
    {L K : Subgroup P} [L.Normal] (he : IsElemAb p L) (hzl : center P ≤ L)
    (hlk : L ≤ K) (hk : K ≤ upstairs L) (hi : Nat.card K = p * Nat.card L)
    (hproper : ¬ upstairs L ≤ K) (hlim : Nat.card (shifts K L hlk) ≤ Nat.card L) :
    Nat.card (center P) * Nat.card L ≤ Nat.card (full L) := by
  obtain ⟨x,hx,hxn⟩ := Set.not_subset.mp (show ¬ (upstairs L : Set P) ⊆ K from hproper)
  obtain ⟨N,hkn,hn,_,hnc⟩ := nextLine hp he hzl hlk hk hx hxn
  have : N.Normal := intermediateNormal (hlk.trans hkn) hn
  let q := QuotientGroup.mk' N
  let π := QuotientGroup.mk' L
  let R := q.ker.map π
  have hq : q.ker = N := QuotientGroup.ker_mk' N
  have hπ : π.ker = L := QuotientGroup.ker_mk' L
  have hlq := (hlk.trans hkn).trans hq.ge
  have hqu := hq.le.trans hn
  have hc : ∀ n ∈ q.ker, ∀ g : P, n*g*n⁻¹*g⁻¹ ∈ L := fun _ h => (hqu h).2
  have hR : IsElemAb p (⊤ : Subgroup R) := by
    constructor
    · rintro ⟨_,u,hu,rfl⟩ _ ⟨_,v,hv,rfl⟩ _
      have e : π (u*v*u⁻¹*v⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hc _ hu _)
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at e
      exact Subtype.ext e
    · rintro ⟨_,u,hu,rfl⟩ _
      apply Subtype.ext
      change π u ^ p = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (upstairsPower he hzl (hqu hu))
  have hRcard : Nat.card R = p ^ 2 := by
    have e := imageCount π (M := q.ker) (hπ.le.trans hlq)
    rw [hπ,show Nat.card q.ker = p^2 * Nat.card L by rw [hq,hnc,hi,pow_two,mul_assoc]] at e
    exact Nat.mul_right_cancel Nat.card_pos e
  have htwo := (nextBalance hp hg hz he hzl hlk hkn hn hnc).2 hlim
  obtain ⟨b,_,_,hcount⟩ := restrictionCount q (QuotientGroup.mk'_surjective _) le_rfl he.1
    hzl hlq (hqu.trans (upstairsLe L)) hc
  have hb : Nat.card (obstructionSpace q L b) ≤ Nat.card (two q L) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h := ((Nat.mul_le_mul_right _ (manyHom hp hR (centerElementary hz) hRcard.ge)).trans
    hcount).trans (Nat.mul_le_mul_right _ hb)
  have pos : 0 < Nat.card (two q L) := Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _)) h)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = Nat.card (two q L) * Nat.card L * Nat.card (center P) := by ring
    _ = Nat.card (center P) ^ 2 * Nat.card L ^ Nat.card (P ⧸ N) := by
      rw [show Nat.card (two q L) * Nat.card L = _ from htwo]
      ring
    _ ≤ _ := h

end Cochains

theorem bigData [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) (hr : p < Nat.card (center P)) {M : Subgroup P}
    (hm : IsNormalMax p M) (hchar : M.Characteristic)
    (hc : M < centralizer (M : Set P)) :
    IsNormalMax p (full M) ∧ Nat.card (upstairs M) = p * Nat.card M ∧
      Nat.card (MulAut P) * p = (inner P ⊔ full M).index * Nat.card P := by
  have : M.Normal := hm.2
  have hdel : IsElemAb p (full M) := shiftsElem le_rfl hm.1.1
  have hzm := centerInMax hp he.1 hz hm.1
  have hlt := bigKernel hp he.1 hm hc
  obtain ⟨x,hx,hxn⟩ := Set.not_subset.mp (show ¬ (upstairs M : Set P) ⊆ M from hlt.not_ge)
  obtain ⟨K,hmk,hk,_,hkc⟩ := nextLine hp hm.1.1 hzm le_rfl hlt.le hx hxn
  have : K.Normal := intermediateNormal hmk hk
  have hcard : Nat.card (full M) = Nat.card M := le_antisymm
    (by rw [hm.1.2,← he.2.2.2]; exact elemBound hp he.2.1 hdel)
    (nextBalance hp he.1 hz hm.1.1 hzm le_rfl hmk hk hkc).1
  have hkm : upstairs M = K := by
    refine le_antisymm ?_ hk
    by_contra hn
    have hle : shifts K M hmk ≤ full M := fun _ h => ⟨fun _ h' => h.1 _ (hmk h'),h.2⟩
    have h := planeBound hp he.1 hz hm.1.1 hzm hmk hk hkc hn
      ((card_le_of_le hle).trans hcard.le)
    rw [hcard] at h
    exact (Nat.mul_lt_mul_of_pos_right (hp.one_lt.trans hr) (Nat.card_pos (α := M))).not_ge
      (by simpa only [one_mul] using h)
  have hn := fullNormal hchar
  have heq : Nat.card (upstairs M) = p * Nat.card M := by rw [hkm,hkc]
  exact ⟨⟨⟨hdel, by rw [hcard,hm.1.2,he.2.2.2]⟩,hn⟩, heq, productCount hn hcard heq⟩

/-- A proper subgroup of an elementary shift group of order p|L| has order at most |L|. -/
theorem properSize [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {B D : Subgroup P} (h : B < D) {t : ℕ} (he : Nat.card D = p * t) :
    Nat.card B ≤ t := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := (hg.to_subgroup B).exists_card_eq
  obtain ⟨j,hj⟩ := (hg.to_subgroup D).exists_card_eq
  have hij : i < j := by
    by_contra! hu
    exact h.ne (eq_of_le_of_card_ge h.le (by rw [hi,hj]; exact Nat.pow_le_pow_right hp.pos hu))
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [← he,hi,hj,← pow_succ']
  exact Nat.pow_le_pow_right hp.pos hij

/-- If the shifts fixing L have order p|L| and |S| > p, any two lifts
of central lines centralizing L commute. Otherwise imposing that shifts fix
the first line costs a dimension, and the two-line count contradicts |S| > p. -/
theorem upstairsComm [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) (hr : p < Nat.card (center P)) {L : Subgroup P}
    [L.Normal] (hl : IsElemAb p L) (hzl : center P ≤ L)
    (hcard : Nat.card (full L) = p * Nat.card L) :
    ∀ x ∈ upstairs L, ∀ y ∈ upstairs L, y*x = x*y := by
  intro x hx y hy
  by_contra hne
  have hxn : x ∉ L := fun h => hne (mem_centralizer_iff.mp (upstairsLe _ hy) _ h).symm
  have hlu : L ≤ upstairs L := by
    intro l h
    refine ⟨fun z hz' => mul_inv_eq_iff_eq_mul.mpr (hl.1 _ h _ hz'),?_⟩
    intro g
    rw [MulAut.conj_apply,mul_assoc,mul_assoc,← mul_assoc g]
    exact L.mul_mem h (‹L.Normal›.conj_mem _ (L.inv_mem h) g)
  obtain ⟨K,hlk,hk,hdef,hi⟩ := nextLine hp hl hzl le_rfl hlu hx hxn
  have hxk : x ∈ K := by rw [hdef]; exact (show zpowers x ≤ L ⊔ zpowers x from le_sup_right) (mem_zpowers x)
  have hproper : ¬ upstairs L ≤ K := by
    intro h
    obtain ⟨l,hl',z,hz',rfl⟩ := mem_sup_of_normal_left.mp (hdef.le (h hy))
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hz'
    exact hne (Commute.mul_left (show Commute l x from mem_centralizer_iff.mp
      (upstairsLe _ hx) _ hl') ((Commute.refl x).zpow_left n))
  have hlt : shifts K L hlk < full L := by
    refine lt_of_le_not_ge (fun _ h => ⟨fun _ h' => h.1 _ (hlk h'),h.2⟩) ?_
    intro h
    exact hne (mul_inv_eq_iff_eq_mul.mp ((h hy).1 x hxk))
  have h := planeBound hp he.1 hz hl hzl hlk hk hi hproper (properSize hp he.2.1 hlt hcard)
  rw [hcard] at h
  exact hr.not_ge (Nat.le_of_mul_le_mul_right h Nat.card_pos)

