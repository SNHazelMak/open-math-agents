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

/-- A maximum can supplement a normal subgroup only in codimension at most one:
the quotient is elementary, so this follows from (2) at the same group. -/
theorem maximumSupplement [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) {M J : Subgroup P} (hm : IsMaximum p M) (hj : J.Normal)
    (ht : J ⊔ M = ⊤) : J.index ≤ p := by
  sorry

/-- A fixed hyperplane on the dual of M/S (the p-group acting here is Aut P). -/
theorem hyperplane [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) (hz : ZElem p P) {M : Subgroup P} (hm : IsNormalMax p M)
    (hchar : M.Characteristic) :
    ∃ L : Subgroup P, L.Characteristic ∧ center P ≤ L ∧ L ≤ M ∧
      Nat.card M = p * Nat.card L ∧ ∀ x : P, ∀ m ∈ M, x * m * x⁻¹ * m⁻¹ ∈ L := by
  sorry

/-- Normal-maximum construction for a chosen invariant character: shifts into L
fixing L pointwise, with central displacement on M, contain the inner image of M. -/
theorem hyperplaneShifts [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) (hz : ZElem p P) {M L : Subgroup P} (hm : IsNormalMax p M)
    (hchar : M.Characteristic) (hl : L.Characteristic) (hzl : center P ≤ L)
    (hlm : L ≤ M) (hi : Nat.card M = p * Nat.card L)
    (hc : ∀ x : P, ∀ m ∈ M, x * m * x⁻¹ * m⁻¹ ∈ L) :
    ∃ D : Subgroup (MulAut P), IsNormalMax p D ∧ M.map MulAut.conj ≤ D ∧
      ∀ a ∈ D, (∀ l ∈ L, a l = l) ∧ (∀ y : P, a y * y⁻¹ ∈ L) ∧
        ∀ m ∈ M, a m * m⁻¹ ∈ center P := by
  sorry

/-- The realization rule for N = M⟨x⟩: x centralizes L but not M, so
Z(N)[p] = L. In the elementary quotient N/L each displacement on x occurs. -/
theorem realizeOnGenerator [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) (hz : ZElem p P) {M L : Subgroup P} (hm : IsNormalMax p M)
    (hl : L.Normal) (hzl : center P ≤ L) (hlm : L ≤ M)
    (hi : Nat.card M = p * Nat.card L) (hc : ∀ g : P, ∀ m ∈ M, g * m * g⁻¹ * m⁻¹ ∈ L)
    {x : P} (hn : x ∉ centralizer (M : Set P)) (hx : x ∈ centralizer (L : Set P))
    (hxp : x ^ p ∈ L) (hxl : ∀ y : P, x * y * x⁻¹ * y⁻¹ ∈ L) :
    ∀ z ∈ center P, ∃ m ∈ M, m * x * m⁻¹ * x⁻¹ = z := by
  sorry

theorem lineBound [Finite P] {L M : Subgroup P} [L.Normal] (hle : L ≤ M)
    (hi : Nat.card M = p * Nat.card L) {x : P} (hx : x ∈ centralizer (L : Set P))
    (hall : ∀ z ∈ center P, ∃ m ∈ M, m * x * m⁻¹ * x⁻¹ = z) :
    Nat.card (center P) ≤ p := by
  let q := QuotientGroup.mk' L
  have hk : q.ker = L := QuotientGroup.ker_mk' L
  have hc := imageCount q (M := M) (by rw [hk]; exact hle)
  rw [hk, hi] at hc
  rw [← Nat.mul_right_cancel (Nat.card_pos (α := L)) hc]
  choose m hm he using fun z : center P => hall z z.property
  let f : center P → M.map q := fun z => ⟨q (m z), m z, hm z, rfl⟩
  apply Nat.card_le_card_of_injective f
  intro z w h
  have heq : q (m z) = q (m w) := congrArg Subtype.val h
  have hmem : (m z)⁻¹ * m w ∈ L := QuotientGroup.eq.mp heq
  have comm := mem_centralizer_iff.mp hx _ hmem
  have e : m w * x * (m w)⁻¹ = m z * x * (m z)⁻¹ := by
    calc
      _ = m z * ((m z)⁻¹ * m w * x) * (m w)⁻¹ := by group
      _ = _ := by rw [comm]; group
  exact Subtype.ext (by rw [← he z, ← he w, e])

theorem selfKernel [Finite P] (hp : p.Prime) (he : Edge p P) (hs : SLeFrat p P)
    (hz : ZElem p P) (hr : p < Nat.card (center P)) {M : Subgroup P}
    (hm : IsNormalMax p M) (hchar : M.Characteristic) (hc : centralizer (M : Set P) = M) :
    ∃ D : Subgroup (MulAut P), IsNormalMax p D ∧ D.comap MulAut.conj = M := by
  obtain ⟨L,hl,hzl,hlm,hi,hcL⟩ := hyperplane hp he hs hz hm hchar
  obtain ⟨D,hd,hmD,ha⟩ := hyperplaneShifts hp he hs hz hm hchar hl hzl hlm hi hcL
  refine ⟨D, hd, le_antisymm ?_ (map_le_iff_le_comap.mp hmD)⟩
  intro x hx
  by_contra hn
  have hn' : x ∉ centralizer (M : Set P) := by rw [hc]; exact hn
  have hxd : MulAut.conj x ∈ D := hx
  have hxL : x ∈ centralizer (L : Set P) := by
    exact mem_centralizer_iff.mpr fun l h =>
      (mul_inv_eq_iff_eq_mul.mp (show x * l * x⁻¹ = l from (ha _ hxd).1 l h)).symm
  have hxp : x ^ p ∈ L := by
    apply hzl
    rw [← conjKernel, MonoidHom.mem_ker, map_pow]
    exact hd.1.1.2 _ hxd
  exact hr.not_ge (lineBound hlm hi hxL (realizeOnGenerator hp he hs hz hm
    inferInstance hzl hlm hi hcL hn' hxL hxp (ha _ hxd).2.1))

end OrderStep

open OrderStep

theorem noDrop_selfCentralizing [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P)
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : centralizer (M : Set P) = M) :
    Nat.card P < Nat.card (MulAut P) := by
  obtain ⟨D,hd,hk⟩ := selfKernel hp hE hS hz hr hM (characteristicMax hM hu) hc
  have hdM : Nat.card D = Nat.card M := by rw [hd.1.2, hE.2.2.2, hM.1.2]
  have count := productCount hd.2 hdM (t := 1) (by rw [hk, one_mul])
  rw [mul_one] at count
  have hpos : 0 < (inner P ⊔ D).index := by rw [index_eq_card]; exact Nat.card_pos
  by_contra! hle
  have hidx : (inner P ⊔ D).index = 1 := by
    have h := Nat.le_of_mul_le_mul_right
      (show (inner P ⊔ D).index * Nat.card P ≤ 1 * Nat.card P by
        rw [← count, one_mul]; exact hle) (Nat.card_pos (α := P))
    omega
  rw [hidx, one_mul] at count
  have h := maximumSupplement hp hEA hSA hd.1 (innerNormal P) (index_eq_one.mp hidx)
  rw [innerIndex count] at h
  exact hr.not_ge h

theorem noDrop_bigCentralizer [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P)) :
    Nat.card P ≤ Nat.card (MulAut P) := by
  -- noDrop_bigCentralizer

theorem jordan_center [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P))
    (hcard : Nat.card (MulAut P) = Nat.card P) : p < Nat.card (center (MulAut P)) := by
  -- jordan_center

end PG
end MO27861Skel
