import Mathlib

/- Lp5b §5: the two large-centralizer obstructions.
   Local inputs:
   * shift_lower_bound (§§2,4 (3), hard): there are at least |M| shifts.
   * norm_off_central_line (§§1,4 splitting lemma, hard): sharpness makes norms onto off T.
   * second_max_witness (§4 realization in MB, hard): another maximum gives a central displacement.
   * norm_fixed_card (free cyclic modules, medium): the fixed space has 1/p of the dimension.
   * norm_conjugacy (cyclic H¹, medium): order-p lifts are conjugate by M.
   * nested_powers (finite abelian p-groups, medium): commuting cyclic subgroups are nested
     when there is at most one subgroup of order p.
   We compare the kernels of the two evaluations instead of computing logarithms;
   strict inclusion is enough, so only one nonidentity central vector is needed. -/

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

namespace Large

def fixes (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | ∀ m ∈ M, a m = m}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb m hm
    rw [MulAut.mul_apply, hb m hm, ha m hm]
  inv_mem' := by
    intro a ha m hm
    apply a.injective
    rw [MulAut.apply_inv_self, ha m hm]

def onCosets (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, x⁻¹ * a x ∈ M}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    simpa only [MulAut.mul_apply, mul_assoc, mul_inv_cancel_left] using
      M.mul_mem (hb x) (ha (b x))
  inv_mem' := by
    intro a ha x
    simpa only [MulAut.apply_inv_self, mul_inv_rev, inv_inv] using M.inv_mem (ha (a⁻¹ x))

def shifts (M : Subgroup P) := fixes M ⊓ onCosets M

def fixedPart (M : Subgroup P) (x : P) : Subgroup M :=
  (centralizer ({x} : Set P)).subgroupOf M

/-- When `x^p ∈ M`, the powers of lifts are the cyclic norm image translated by `x^p`. -/
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z

variable {M B : Subgroup P}

/-- Lp5b §§2,4 (3): apply the obstruction rank bound to the preimage of a
central line in C/M. This lower bound does not require an equality edge. -/
lemma shift_lower_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    Nat.card M ≤ Nat.card (shifts M) := by
  sorry

/-- Lp5b §§1,4: equality in (3) and splitting over the image of the line
generated by xM imply that the cyclic norm hits the whole fixed space. -/
lemma norm_off_central_line [Finite P] [M.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hc : Nat.card (shifts M) = Nat.card M)
    (U : Subgroup (P ⧸ M)) (hu : Nat.card U = p) (hz : U ≤ center (P ⧸ M))
    (ht : U.comap (QuotientGroup.mk' M) ≤ centralizer (M : Set P))
    (x : P) (hx : QuotientGroup.mk' M x ∉ U) (hxp : x ^ p ∈ M) :
    NormOnto p M x := by
  sorry

/-- Lp5b §4, realization in MB: one nonzero central displacement suffices here.
This statement does not assume a large centralizer. -/
lemma second_max_witness [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hM : IsNormalMax p M) (hB : IsNormalMax p B) (hne : B ≠ M) :
    ∃ y ∈ B, y ∉ centralizer (M : Set P) ∧
      ∀ m ∈ M, y⁻¹ * MulAut.conj m y ∈ center P := by
  sorry

/-- Classical cyclic module criterion: surjective norm means every Jordan block has
length p. Each contributes exactly one fixed dimension. -/
lemma norm_fixed_card [Finite P] (hp : p.Prime) (hM : IsElemAb p M) (hn : M.Normal)
    {x : P} (hx : x ^ p = 1) (hf : NormOnto p M x) :
    Nat.card (fixedPart M x) ^ p = Nat.card M := by
  sorry

/-- Vanishing of cyclic H¹ for a free module: two lifts killed by p differ by a
principal cocycle (kernel of norm = image of x-1). -/
lemma norm_conjugacy [Finite P] (hp : p.Prime) (hM : IsElemAb p M) (hn : M.Normal)
    {x : P} (hx : x ^ p = 1) (hf : NormOnto p M x)
    {y : P} (hy : y ^ p = 1) (hxy : x⁻¹ * y ∈ M) :
    ∃ m ∈ M, MulAut.conj m x = y := by
  sorry

lemma rank_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {N : Subgroup P}
    (he : IsElemAb p N) : Nat.card N ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
    refine ⟨Nat.log p (Nat.card P), ?_⟩
    rintro k ⟨H, _, hk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
  obtain ⟨k, hk⟩ := (hP.to_subgroup N).exists_card_eq
  have hle : k ≤ eaRank p P := le_csSup hb ⟨N, he, hk⟩
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le hle

lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hM : IsMaximum p M)
    {x : P} (hx : x ^ p = 1) (hc : x ∈ centralizer (M : Set P)) : x ∈ M := by
  have hcomm (a : P) (ha : a ∈ M) (b : P) (hb : b ∈ zpowers x) : Commute a b := by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hb
    exact (show Commute a x from mem_centralizer_iff.mp hc a ha).zpow_right n
  let N : Subgroup P :=
    { carrier := {y | ∃ a ∈ M, ∃ b ∈ zpowers x, a * b = y}
      one_mem' := ⟨1, M.one_mem, 1, one_mem _, one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hcc, d, hd, rfl⟩
        refine ⟨_, M.mul_mem ha hcc, _, (zpowers x).mul_mem hb hd, ?_⟩
        rw [mul_assoc, ← mul_assoc c, (hcomm c hcc b hb).eq, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨_, M.inv_mem ha, _, (zpowers x).inv_mem hb, by
          rw [← mul_inv_rev, (hcomm a ha b hb).eq]⟩ }
  have he : IsElemAb p N := by
    constructor
    · intro y hy z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨c, hcc, d, hd, rfl⟩ := hz
      have hbd : Commute b d := by
        obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hb
        obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hd
        exact zpow_mul_comm x i j
      exact ((show Commute a c from hM.1.1 a ha c hcc).mul_right
        (hcomm a ha d hd)).mul_left ((hcomm c hcc b hb).symm.mul_right hbd)
    · intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      rw [(hcomm a ha b hb).mul_pow, hM.1.2 a ha, one_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_of_mem_zpowers hb).trans (orderOf_dvd_of_pow_eq_one hx))
  have hMN : M ≤ N := fun a ha => ⟨a, ha, 1, one_mem _, mul_one _⟩
  have heq : M = N := eq_of_le_of_card_ge hMN (by rw [hM.2]; exact rank_bound hp hP he)
  exact heq.ge (show x ∈ N from ⟨1, M.one_mem, x, mem_zpowers x, one_mul _⟩)

lemma shift_elem (hM : IsElemAb p M) : IsElemAb p (shifts M) := by
  have act (a : MulAut P) (ha : a ∈ shifts M) (x : P) (m : P) (hm : m ∈ M) :
      a (x * m) = a x * m := by rw [map_mul, ha.1 m hm]
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    have h (d e : MulAut P) (hd : d ∈ shifts M) (he : e ∈ shifts M) :
        (d * e) x = x * ((x⁻¹ * d x) * (x⁻¹ * e x)) := by
      rw [← mul_assoc, mul_inv_cancel_left, ← act d hd x _ (he.2 x), mul_inv_cancel_left]
      rfl
    rw [h a b ha hb, h b a hb ha, hM.1 _ (ha.2 x) _ (hb.2 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have iter (n : ℕ) : (a ^ n) x = x * (x⁻¹ * a x) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, act a ha x _ (M.pow_mem (ha.2 x) n),
          pow_succ', ← mul_assoc, mul_inv_cancel_left]
    rw [iter, hM.2 _ (ha.2 x), mul_one, MulAut.one_apply]

lemma shift_card [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    Nat.card (shifts M) = Nat.card M := by
  refine le_antisymm ?_ (shift_lower_bound hp hE.1 hM hC)
  rw [hM.1.2, ← hE.2.2.2]
  exact rank_bound hp hE.2.1 (shift_elem hM.1.1)

lemma shift_max [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    IsMaximum p (shifts M) :=
  ⟨shift_elem hM.1.1, by rw [shift_card hp hE hM hC, hM.1.2, hE.2.2.2]⟩

lemma comap_card [Finite P] (M : Subgroup P) [M.Normal] (H : Subgroup (P ⧸ M)) :
    Nat.card (H.comap (QuotientGroup.mk' M)) = Nat.card H * Nat.card M := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < H.index from Nat.card_pos (α := (P ⧸ M) ⧸ H))
  rw [← mul_assoc, H.index_mul_card, ← M.card_eq_card_quotient_mul_card_subgroup,
    ← H.index_comap_of_surjective (QuotientGroup.mk'_surjective M), index_mul_card]

lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal] (hne : C ≠ ⊥) :
    ∃ U : Subgroup P, U ≤ C ∧ Nat.card U = p ∧ U ≤ center P := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := (hP.to_subgroup C).card_eq_or_dvd.resolve_left
    (fun h => hne (eq_bot_of_card_eq C h))
  obtain ⟨z, hz, hne'⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point C
      hd (a := 1) (fun g => smul_one g)
  have hz1 : z.val ≠ 1 := fun he => hne' (Subtype.ext he.symm)
  have hzc : z.val ∈ center P := by
    change z.val ∈ (center P : Set P)
    rw [← ConjAct.fixedPoints_eq_center]
    exact fun g => congrArg Subtype.val (hz g)
  let n := orderOf z.val / p
  have ho : orderOf (z.val ^ n) = p :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne' (hP.dvd_orderOf hz1)
  exact ⟨zpowers (z.val ^ n), zpowers_le.mpr (C.pow_mem z.property n),
    (Nat.card_zpowers _).trans ho, zpowers_le.mpr ((center P).pow_mem hzc n)⟩

lemma free_off_line [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    ∃ T : Subgroup P, M ≤ T ∧ Nat.card T = p * Nat.card M ∧ T ≤ centralizer (M : Set P) ∧
      ∀ x : P, x ∉ T → x ^ p ∈ M → NormOnto p M x := by
  have : M.Normal := hM.2
  let C := centralizer (M : Set P)
  let q := QuotientGroup.mk' M
  have he : (C.map q).comap q = C := (QuotientGroup.comap_map_mk' M C).trans
    (sup_eq_right.mpr hC.le)
  have hne : C.map q ≠ ⊥ := by
    intro h
    apply hC.not_ge
    intro x hx
    have hxq : q x ∈ C.map q := ⟨x, hx, rfl⟩
    rw [h] at hxq
    exact (QuotientGroup.eq_one_iff x).mp (mem_bot.mp hxq)
  obtain ⟨U, hUC, hu, hz⟩ := central_line hp (hE.1.to_quotient M) hne
  have ht : U.comap q ≤ C := (comap_mono hUC).trans he.le
  exact ⟨U.comap q, QuotientGroup.le_comap_mk' M _, by rw [comap_card, hu], ht,
    norm_off_central_line hp hE.1 hM (shift_card hp hE hM hC) U hu hz ht⟩

lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]

lemma inner_comm {x : P} {a : MulAut P} (hz : x⁻¹ * a x ∈ center P) :
    a * MulAut.conj x = MulAut.conj x * a := by
  apply MulEquiv.ext
  intro y
  have h : a x * a y = x * a y * (x⁻¹ * a x) := by
    rw [mul_assoc, mem_center_iff.mp hz (a y), ← mul_assoc, mul_inv_cancel_left]
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  rw [h, mul_assoc, mul_assoc (x⁻¹), mul_inv_cancel, mul_one]

lemma large_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hB : IsNormalMax p B) :
    B = M := by
  by_contra hne
  obtain ⟨y, hy, hnc, hdisp⟩ := second_max_witness hp hE hS hM hB hne
  obtain ⟨T, _, _, hTC, hfree⟩ := free_off_line hp hE hM hC
  have hyP := hB.1.1.2 y hy
  have hf := hfree y (fun h => hnc (hTC h)) (hyP ▸ M.one_mem)
  have hc : MulAut.conj y ∈ centralizer (shifts M : Set (MulAut P)) := by
    apply mem_centralizer_iff.mpr
    intro d hd
    have hdp : (d y) ^ p = 1 := by rw [← map_pow, hyP, map_one]
    obtain ⟨m, hm, he⟩ := norm_conjugacy hp hM.1.1 hM.2 hyP hf hdp (hd.2 y)
    apply inner_comm
    rw [← he]
    exact hdisp m hm
  have hmax := shift_max hp hE hM hC
  have hpow : MulAut.conj y ^ p = 1 := by rw [← map_pow, hyP, map_one]
  exact hnc ((inner_fixes y).mp (max_contains hp hE.2.1 hmax hpow hc).1)

lemma shift_normal [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    (shifts M).Normal := by
  have hch : M.Characteristic := by
    refine characteristic_iff_map_eq.mpr fun a => large_unique hp hE hS hM hC ?_
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hM.2.map a.toMonoidHom a.surjective⟩
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
      rw [← map_mul, ← map_mul, hM.1.1.1 _ hm _ hn]
    · rintro _ ⟨m, hm, rfl⟩
      rw [← map_pow, hM.1.1.2 _ hm, map_one]
    · rw [card_map_of_injective a.injective, hM.1.2]
  have keep (a : MulAut P) {m : P} (hm : m ∈ M) : a m ∈ M :=
    characteristic_iff_le_comap.mp hch a hm
  constructor
  intro d hd a
  constructor
  · intro m hm
    rw [MulAut.mul_apply, MulAut.mul_apply, hd.1 _ (keep a⁻¹ hm), MulAut.apply_inv_self]
  · intro x
    simpa only [map_mul, map_inv, MulAut.mul_apply, MulAut.apply_inv_self] using
      keep a (hd.2 (a⁻¹ x))

lemma next_max [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    IsNormalMax p (shifts M) ∧ shifts M < centralizer (shifts M : Set (MulAut P)) := by
  have hd : IsNormalMax p (shifts M) :=
    ⟨shift_max hp hE hM hC, shift_normal hp hE hS hM hC⟩
  obtain ⟨B, hB, hBC⟩ := hBA
  exact ⟨hd, by rw [large_unique hp hEA hSA hB hBC hd]; exact hBC⟩

def evaluation (M : Subgroup P) (x : P) : shifts M →* P where
  toFun d := x⁻¹ * d.val x
  map_one' := inv_mul_cancel x
  map_mul' := by
    intro d e
    change x⁻¹ * d.val (e.val x) = (x⁻¹ * d.val x) * (x⁻¹ * e.val x)
    rw [mul_assoc, ← d.property.1 _ (e.property.2 x), ← map_mul, mul_inv_cancel_left]

lemma inner_shift (hM : IsNormalMax p M) {m : P} (hm : m ∈ M) : MulAut.conj m ∈ shifts M := by
  refine ⟨(inner_fixes _).mpr (mem_centralizer_iff.mpr fun z hz => hM.1.1.1 z hz m hm), ?_⟩
  intro x
  rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
  simpa only [inv_inv] using M.mul_mem (hM.2.conj_mem m hm x⁻¹) (M.inv_mem hm)

def inners (hM : IsNormalMax p M) : M →* shifts M :=
  (MulAut.conj.comp M.subtype).codRestrict (shifts M) fun m => inner_shift hM m.property

lemma eval_kernel_card [Finite P] (hp : p.Prime) (hM : IsNormalMax p M)
    (hcard : Nat.card (shifts M) = Nat.card M) {x : P}
    (hx : x ^ p = 1) (hf : NormOnto p M x) :
    Nat.card (evaluation M x).ker = Nat.card (fixedPart M x) := by
  let e := evaluation M x
  let f := e.comp (inners hM)
  have hr : f.range = e.range := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨inners hM m, rfl⟩
    · rintro _ ⟨d, rfl⟩
      have hdp : (d.val x) ^ p = 1 := by rw [← map_pow, hx, map_one]
      obtain ⟨m, hm, he⟩ := norm_conjugacy hp hM.1.1 hM.2 hx hf hdp (d.property.2 x)
      refine ⟨⟨m, hm⟩, ?_⟩
      change x⁻¹ * MulAut.conj m x = x⁻¹ * d.val x
      rw [he]
  have hk : f.ker = fixedPart M x := by
    ext m
    rw [MonoidHom.mem_ker, fixedPart, mem_subgroupOf, mem_centralizer_singleton_iff]
    change x⁻¹ * MulAut.conj (m : P) x = 1 ↔ _
    rw [inv_mul_eq_one, MulAut.conj_apply, eq_comm, mul_inv_eq_iff_eq_mul]
  change Nat.card e.ker = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := e.range))
  calc
    _ = Nat.card (shifts M) := by rw [← index_ker, index_mul_card]
    _ = Nat.card M := hcard
    _ = _ := by rw [← hr, ← hk, ← index_ker, index_mul_card]

lemma central_vector [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    ∃ z ∈ M, z ∈ center P ∧ z ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, _, hy⟩ := SetLike.not_le_iff_exists.mp hC.not_ge
  have : Nontrivial P := ⟨⟨y, 1, fun h => hy (h ▸ M.one_mem)⟩⟩
  have : Nontrivial (center P) := hP.center_nontrivial
  have hd := (hP.to_subgroup (center P)).card_eq_or_dvd.resolve_left
    (ne_of_gt (Finite.one_lt_card (α := center P)))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center P) p hd
  have hzp : (z : P) ^ p = 1 := by rw [← coe_pow, ← hz, pow_orderOf_eq_one, coe_one]
  have hzc : (z : P) ∈ centralizer (M : Set P) :=
    mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp z.property y
  refine ⟨z, max_contains hp hP hM.1 hzp hzc, z.property, fun h => ?_⟩
  have he : z = 1 := Subtype.ext h
  exact hp.ne_one (by rw [← hz, he, orderOf_one])

/-- The kernel of evaluation is strictly smaller than the centralizer of cₓ
in the shifts: every nontrivial central vector supplies a witness. -/
lemma fixed_strict [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    {x : P} (hx : x ^ p = 1) (hf : NormOnto p M x) :
    (evaluation M x).ker < fixedPart (shifts M) (MulAut.conj x) := by
  have le : (evaluation M x).ker ≤ fixedPart (shifts M) (MulAut.conj x) := by
    intro d hd
    apply mem_centralizer_singleton_iff.mpr
    apply inner_comm (a := d.val)
    change x⁻¹ * d.val x = 1 at hd
    rw [hd]
    exact one_mem _
  obtain ⟨z, hz, hzc, hne⟩ := central_vector hp hP hM hC
  have hzP : (x * z) ^ p = 1 := by
    rw [(show Commute x z from mem_center_iff.mp hzc x).mul_pow, hx, hM.1.1.2 z hz, one_mul]
  obtain ⟨m, hm, he⟩ := norm_conjugacy hp hM.1.1 hM.2 hx hf hzP (by rwa [inv_mul_cancel_left])
  let d := inners hM ⟨m, hm⟩
  have hz' : x⁻¹ * d.val x = z := by
    change x⁻¹ * MulAut.conj m x = _
    rw [he, inv_mul_cancel_left]
  have hd : d ∈ fixedPart (shifts M) (MulAut.conj x) := by
    apply mem_centralizer_singleton_iff.mpr
    exact inner_comm (a := d.val) (by rw [hz']; exact hzc)
  refine lt_of_le_of_ne le fun heq => hne ?_
  exact hz'.symm.trans (MonoidHom.mem_ker.mp (heq.ge hd))

lemma impossible_lift [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    {x : P} (hx : x ^ p = 1) (hxM : x ∉ M) (hf : NormOnto p M x) : False := by
  obtain ⟨hD, hDC⟩ := next_max hp hE hEA hS hSA hBA hM hC
  obtain ⟨T, _, _, hTC, hfree⟩ := free_off_line hp hEA hD hDC
  have hxp : MulAut.conj x ^ p = 1 := by rw [← map_pow, hx, map_one]
  have hxt : MulAut.conj x ∉ T := by
    intro ht
    have hd := max_contains hp hE.2.1 hD.1 hxp (hTC ht)
    exact hxM (max_contains hp hE.1 hM.1 hx ((inner_fixes x).mp hd.1))
  have hf' := hfree _ hxt (by rw [hxp]; exact one_mem _)
  have hcard := shift_card hp hE hM hC
  have he : Nat.card (fixedPart M x) = Nat.card (fixedPart (shifts M) (MulAut.conj x)) := by
    apply Nat.pow_left_injective hp.ne_zero
    exact (norm_fixed_card hp hM.1.1 hM.2 hx hf).trans
      ((norm_fixed_card hp hD.1.1 hD.2 hxp hf').trans hcard).symm
  have hlt := fixed_strict hp hE.1 hM hC hx hf
  exact hlt.ne (eq_of_le_of_card_ge hlt.le ((eval_kernel_card hp hM hcard hx hf).trans he).ge)

lemma quotient_card [Finite P] [M.Normal] (h : M ≤ B) (hc : Nat.card B = p * Nat.card M) :
    Nat.card (B.map (QuotientGroup.mk' M)) = p := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M))
  rw [← comap_card, QuotientGroup.comap_map_mk', sup_eq_right.mpr h, hc]

end Large

open Large

theorem uniq_above [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P)) :
    UniqAbove p P := by
  intro M hM hC
  have : M.Normal := hM.2
  obtain ⟨T, hMT, hT, _, hfree⟩ := free_off_line hp hE hM hC
  refine ⟨T, ⟨hMT, hT⟩, ?_⟩
  rintro H ⟨hMH, hH⟩
  apply eq_of_le_of_card_ge _ (hT.trans hH.symm).le
  intro x hx
  by_contra hxt
  have hxp : x ^ p ∈ M := by
    let K := H.map (QuotientGroup.mk' M)
    let w : K := ⟨QuotientGroup.mk' M x, ⟨x, hx, rfl⟩⟩
    have hw : w ^ p = 1 := by rw [← quotient_card hMH hH]; exact pow_card_eq_one'
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' M (x ^ p) = 1
    rw [map_pow]
    exact congrArg Subtype.val hw
  obtain ⟨m, hm, hxm⟩ := hfree x hxt hxp 1 M.one_mem (Commute.one_right x)
  have hout : x * m ∉ T := fun h => hxt ((T.mul_mem_cancel_right (hMT hm)).mp h)
  exact impossible_lift hp hE hEA hS hSA hBA hM hC hxm (fun h => hout (hMT h))
    (hfree _ hout (by rw [hxm]; exact M.one_mem))

namespace Large

variable {M : Subgroup P} {Q : Type} [Group Q]

def OneLine (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ H K : Subgroup P, Nat.card H = p → Nat.card K = p → H = K

lemma quotient_line [Finite P] [M.Normal] (hU : UniqAbove p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    OneLine p (P ⧸ M) := by
  obtain ⟨T, _, hu⟩ := hU M hM hC
  have aux (H : Subgroup (P ⧸ M)) (hc : Nat.card H = p) :
      H.comap (QuotientGroup.mk' M) = T :=
    hu _ ⟨QuotientGroup.le_comap_mk' M H, by rw [comap_card, hc]⟩
  intro H K hH hK
  have h := congrArg (Subgroup.map (QuotientGroup.mk' M)) ((aux H hH).trans (aux K hK).symm)
  simpa only [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)] using h

/-- Classical finite abelian p-group criterion, applied just in the subgroup generated
by a commuting pair. Its cyclic subgroups are ordered by cardinality. -/
lemma nested_powers [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hU : OneLine p P)
    {x y : P} (hc : Commute x y) (ho : orderOf x ≤ orderOf y) : x ∈ zpowers y := by
  sorry

lemma line_cyclic [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hU : OneLine p P)
    (hc : IsMulCommutative P) : IsCyclic P := by
  obtain ⟨x, _, hmax⟩ := Set.exists_max_image (Set.univ : Set P) orderOf
    (Set.finite_univ) Set.univ_nonempty
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, (zpowers x).eq_top_iff'.mpr
    fun y => nested_powers hp hP hU (hc.is_comm.comm y x) (hmax y (Set.mem_univ _))⟩

lemma commute_of_image_power (f : P →* Q) (hk : f.ker ≤ center P)
    {x y : P} (h : f x ∈ zpowers (f y)) : Commute x y := by
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp h
  have hz : x * (y ^ n)⁻¹ ∈ center P := by
    apply hk
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  have hc : Commute (x * (y ^ n)⁻¹) y := (mem_center_iff.mp hz y).symm
  simpa only [inv_mul_cancel_right] using hc.mul_left ((Commute.refl y).zpow_left n)

/-- A nonabelian p-group has a noncentral b that is central of order p modulo the
centre. Every commutator with b is then central and killed by p. -/
lemma second_center [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    ∃ b : P, b ∉ center P ∧ ∀ a : P, b⁻¹ * MulAut.conj a b ∈ center P ∧
      (b⁻¹ * MulAut.conj a b) ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' (center P)
  have : Nontrivial (P ⧸ center P) := not_subsingleton_iff_nontrivial.mp fun h => by
    apply hn
    exact isMulCommutative_iff.mpr fun a b =>
      mem_center_iff.mp ((QuotientGroup.eq_one_iff b).mp (Subsingleton.elim _ _)) a
  have hQ := hP.to_quotient (center P)
  have : Nontrivial (center (P ⧸ center P)) := hQ.center_nontrivial
  have hd := (hQ.to_subgroup (center (P ⧸ center P))).card_eq_or_dvd.resolve_left
    (ne_of_gt (Finite.one_lt_card (α := center (P ⧸ center P))))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center (P ⧸ center P)) p hd
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (center P) z.val
  change q b = z.val at hb
  have hbp : b ^ p ∈ center P := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (b ^ p) = 1
    rw [map_pow, hb, ← coe_pow, ← hz, pow_orderOf_eq_one, coe_one]
  refine ⟨b, ?_, fun a => ?_⟩
  · intro h
    have he : z = 1 := Subtype.ext (hb.symm.trans ((QuotientGroup.eq_one_iff b).mpr h))
    exact hp.ne_one (by rw [← hz, he, orderOf_one])
  · have hc : b⁻¹ * MulAut.conj a b ∈ center P := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (b⁻¹ * MulAut.conj a b) = 1
      rw [MulAut.conj_apply, map_mul, map_inv, map_mul, map_mul, map_inv, hb,
        mem_center_iff.mp z.property (q a), mul_assoc z.val, mul_inv_cancel, mul_one, inv_mul_cancel]
    refine ⟨hc, ?_⟩
    have he := (show Commute b (b⁻¹ * MulAut.conj a b) from mem_center_iff.mp hc b).mul_pow p
    rw [mul_inv_cancel_left, ← map_pow, MulAut.conj_apply,
      mem_center_iff.mp hbp a, mul_assoc, mul_inv_cancel, mul_one] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)

/-- Instead of choosing a minimal noncyclic subgroup, use a noncentral element of
the second centre. Its image commutes with every image, so `nested_powers`
and the central kernel would force the element itself to be central. -/
lemma cyclic_from_lines [Finite P] [Finite Q] (hp : p.Prime) (hP : IsPGroup p P)
    (hQ : IsPGroup p Q) (hU : OneLine p P) (hV : OneLine p Q)
    (f : P →* Q) (hk : f.ker ≤ center P)
    (ht : ∀ z ∈ center P, z ^ p = 1 → f z = 1) : IsCyclic P := by
  apply line_cyclic hp hP hU
  by_contra hn
  obtain ⟨b, hb, hd⟩ := second_center hp hP hn
  apply hb
  refine mem_center_iff.mpr fun a => ?_
  have he := ht _ (hd a).1 (hd a).2
  rw [MulAut.conj_apply, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv,
    eq_comm, mul_inv_eq_iff_eq_mul] at he
  rcases le_total (orderOf (f a)) (orderOf (f b)) with h | h
  · exact commute_of_image_power f hk (nested_powers hp hQ hV he h)
  · exact (commute_of_image_power f hk (nested_powers hp hQ hV he.symm h)).symm

lemma inner_cosets [M.Normal] (x : P) :
    MulAut.conj x ∈ onCosets M ↔ QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have aux (y : P) : y⁻¹ * MulAut.conj x y ∈ M ↔ q y * q x = q x * q y := by
    rw [← QuotientGroup.eq_one_iff]
    change q (y⁻¹ * MulAut.conj x y) = 1 ↔ _
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul, eq_comm]
  constructor
  · intro h
    apply mem_center_iff.mpr
    intro w
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M w
    exact (aux y).mp (h y)
  · exact fun h y => (aux y).mpr (mem_center_iff.mp h (q y))

lemma torsion_centralizes [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hx : (QuotientGroup.mk' M x) ^ p = 1) :
    x ∈ centralizer (M : Set P) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hm : QuotientGroup.mk' M x = 1
  · exact hC.le ((QuotientGroup.eq_one_iff _).mp hm)
  obtain ⟨T, hMT, hT, hTC, _⟩ := free_off_line hp hE hM hC
  have he := hU (zpowers (QuotientGroup.mk' M x)) _ ((Nat.card_zpowers _).trans
    (orderOf_eq_prime hx hm)) (quotient_card hMT hT)
  apply hTC
  have h : x ∈ (T.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) :=
    he.le (mem_zpowers _)
  rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hMT] at h

lemma cyclic_quotient [Finite P] [M.Normal] [(shifts M).Normal] (hp : p.Prime)
    (hE : Edge p P) (hM : IsNormalMax p M)
    (hC : M < centralizer (M : Set P)) (hU : OneLine p (P ⧸ M))
    (hV : OneLine p (MulAut P ⧸ shifts M)) : IsCyclic (P ⧸ M) := by
  let f := QuotientGroup.map M (shifts M) MulAut.conj (fun _ h => inner_shift hM h)
  apply cyclic_from_lines hp (hE.1.to_quotient M) (hE.2.1.to_quotient (shifts M)) hU hV f
  · intro w hw
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    have hd : MulAut.conj x ∈ shifts M := (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hw)
    exact (inner_cosets x).mp hd.2
  · intro w hw hwp
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    have hc := torsion_centralizes hp hE hM hC hU hwp
    exact (QuotientGroup.eq_one_iff (MulAut.conj x)).mpr
      (show MulAut.conj x ∈ shifts M from ⟨(inner_fixes _).mpr hc, (inner_cosets _).mpr hw⟩)

lemma normal_form [M.Normal] {x : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) (y : P) :
    ∃ i : ℤ, ∃ m ∈ M, x ^ i * m = y := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hg (QuotientGroup.mk' M y))
  rw [← map_zpow] at hi
  exact ⟨i, (QuotientGroup.mk'_eq_mk' M).mp hi⟩

lemma central_power [M.Normal] {x : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) {n : ℕ}
    (hc : x ^ n ∈ centralizer (M : Set P)) : x ^ n ∈ center P := by
  apply mem_center_iff.mpr
  intro y
  obtain ⟨i, m, hm, rfl⟩ := normal_form hg y
  exact (((Commute.refl x).pow_right n).zpow_left i).mul_left
    (show Commute m (x ^ n) from mem_centralizer_iff.mp hc _ hm)

lemma generator_acts [M.Normal] {x : P} (hM : IsElemAb p M) (hn : ¬ IsMulCommutative P)
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) :
    x ∉ centralizer (M : Set P) := by
  intro hc
  have hz : x ∈ center P := by simpa using central_power hg (n := 1) (by simpa using hc)
  apply hn
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨i, m, hm, rfl⟩ := normal_form hg a
  obtain ⟨j, t, ht, rfl⟩ := normal_form hg b
  have h1 : Commute (x ^ i) (x ^ j * t) :=
    (show Commute x (x ^ j * t) from (mem_center_iff.mp hz _).symm).zpow_left i
  exact h1.mul_left ((show Commute m x from mem_center_iff.mp hz _).zpow_right j
    |>.mul_right (show Commute m t from hM.1 m hm t ht))

/-- The central shear `g ↦ g f(gM)` with `f(xM) = x^n` fixes M. It is onto
because its image contains M and `x^(n+1)`, which generates the same group as x. -/
lemma power_lift [Finite P] [M.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsElemAb p M) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    {n : ℕ} (hn : p ∣ n) (hc : x ^ n ∈ center P) :
    ∃ a : MulAut P, a ∈ fixes M ∧ a x = x ^ (n + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hd : orderOf (x ^ n) ∣ orderOf (q x) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have hm : x ^ orderOf (q x) ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (x ^ orderOf (q x)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (hM.2 _ hm)).trans hn)
  let f : P ⧸ M →* P := monoidHomOfForallMemZpowers hg hd
  have hfx : f (q x) = x ^ n := monoidHomOfForallMemZpowers_apply_gen hg hd
  have hfc (w : P ⧸ M) : f w ∈ center P := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hg w)
    rw [map_zpow, hfx]
    exact (center P).zpow_mem hc i
  let A : P →* P :=
    { toFun := fun g => g * f (q g)
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc h,
          mem_center_iff.mp (hfc (q g)) h, mul_assoc] }
  have ha (m : P) (hm : m ∈ M) : A m = m := by
    have hqm : q m = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    change m * f (q m) = m
    rw [hqm, map_one, mul_one]
  have hax : A x = x ^ (n + 1) := by
    change x * f (q x) = _
    rw [hfx, pow_succ']
  have hcop : p.Coprime (n + 1) :=
    hp.coprime_iff_not_dvd.mpr fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hn).mp h))
  have hx : x ∈ A.range := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP x
    have hpw : x ∈ zpowers (x ^ (n + 1)) := mem_zpowers_pow_iff.mpr (by
      rw [hk]
      exact (hcop.pow_left k).symm)
    exact (zpowers_le.mpr (show x ^ (n + 1) ∈ A.range from ⟨x, hax⟩)) hpw
  have hs : Function.Surjective A := by
    intro y
    obtain ⟨i, m, hm, rfl⟩ := normal_form hg y
    exact A.range.mul_mem (A.range.zpow_mem hx i) (show m ∈ A.range from ⟨m, ha _ hm⟩)
  exact ⟨MulEquiv.ofBijective A ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, ha, hax⟩

lemma nontrivial_power [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) :
    ∃ a ∈ fixes M, a ∉ onCosets M := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hnp : (q x) ^ p ≠ 1 := fun h =>
    generator_acts hM.1.1 hE.2.2.1 hg (torsion_centralizes hp hE hM hC hU h)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (hE.1.to_quotient M) (q x)
  have h2 : 2 ≤ k := by
    by_contra! h
    apply hnp
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hk]
    simpa only [pow_one] using pow_dvd_pow p (show k ≤ 1 by omega)
  let n := p ^ (k - 1)
  have hn : p ∣ n := by
    simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ k - 1 by omega)
  have horder : orderOf (q x) = n * p := by
    rw [hk, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ho : orderOf (q (x ^ n)) = p := by
    rw [map_pow, orderOf_pow_of_dvd (x := q x) (show n ≠ 0 from pow_ne_zero _ hp.ne_zero)
      (by rw [horder]; exact dvd_mul_right _ _), horder,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hcen := torsion_centralizes hp hE hM hC hU (orderOf_eq_prime_iff.mp ho).1
  obtain ⟨a, ha, hax⟩ := power_lift hp hE.1 hM.1.1 hg hn (central_power hg hcen)
  refine ⟨a, ha, fun h => (orderOf_eq_prime_iff.mp ho).2 ?_⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  have hm := h x
  rwa [hax, pow_succ', inv_mul_cancel_left] at hm

/-- If the quotient by the intersection has at most one order-p subgroup,
there cannot be elements supported separately on each of the two factors. -/
lemma two_factors [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H K : Subgroup P)
    [(H ⊓ K : Subgroup P).Normal] (hU : OneLine p (P ⧸ (H ⊓ K : Subgroup P)))
    {a b : P} (ha : a ∈ H) (ha' : a ∉ K) (hb : b ∈ K) (hb' : b ∉ H) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let D := H ⊓ K
  let q := QuotientGroup.mk' D
  have hQ := hP.to_quotient D
  have subline (x : P) (hx : x ∉ D) : ∃ n : ℕ, orderOf (q (x ^ n)) = p := by
    have he : q x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff _).mp h)
    exact ⟨orderOf (q x) / p, by
      rw [map_pow, orderOf_pow_orderOf_div (orderOf_pos _).ne' (hQ.dvd_orderOf he)]⟩
  obtain ⟨i, hi⟩ := subline a (fun h => ha' h.2)
  obtain ⟨j, hj⟩ := subline b (fun h => hb' h.1)
  have hline := hU _ _ ((Nat.card_zpowers _).trans hi) ((Nat.card_zpowers _).trans hj)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hline.le (mem_zpowers _))
  rw [← map_zpow] at hk
  obtain ⟨d, hd, he⟩ := (QuotientGroup.mk'_eq_mk' D).mp hk
  have hka : a ^ i ∈ K := he ▸ K.mul_mem (K.zpow_mem (K.pow_mem hb j) k) hd.2
  exact (orderOf_eq_prime_iff.mp hi).2 ((QuotientGroup.eq_one_iff _).mpr
    (show a ^ i ∈ D from ⟨H.pow_mem ha i, hka⟩))

end Large

theorem big_contra [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hB : BigCent p P) (hBA : BigCent p (MulAut P))
    (hU : UniqAbove p P) (hUA : UniqAbove p (MulAut P)) : False := by
  obtain ⟨M, hM, hC⟩ := hB
  obtain ⟨hD, hDC⟩ := next_max hp hE hEA hS hSA hBA hM hC
  have : M.Normal := hM.2
  have : (shifts M).Normal := hD.2
  have hW := quotient_line hU hM hC
  have hV := quotient_line hUA hD hDC
  have hcyc := cyclic_quotient hp hE hM hC hW hV
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := P ⧸ M)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
  obtain ⟨a, ha, hna⟩ := nontrivial_power hp hE hM hC hW hw
  have hcx : MulAut.conj x ∈ onCosets M := (inner_cosets _).mpr (mem_center_iff.mpr
    fun y => hcyc.isMulCommutative.is_comm.comm y _)
  have hnx : MulAut.conj x ∉ fixes M := fun h =>
    generator_acts hM.1.1 hE.2.2.1 hw ((inner_fixes _).mp h)
  have : (fixes M ⊓ onCosets M : Subgroup (MulAut P)).Normal := hD.2
  exact two_factors hp hE.2.1 (fixes M) (onCosets M) hV ha hna hcx hnx

end PG
end MO27861Skel
