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

namespace BigContra

/- Use uniqueness above the two given maxima M and N before identifying N
with the shift group. Every element killed by p belongs to its maximum.
This makes the kernel of the inner map P/M → Aut(P)/N central, hence P/M
cyclic. Only then is it necessary to count shifts, by a single generator. -/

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

variable {M B : Subgroup P} {Q : Type} [Group Q]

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

lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]

lemma inner_shift (hM : IsNormalMax p M) {m : P} (hm : m ∈ M) : MulAut.conj m ∈ shifts M := by
  refine ⟨(inner_fixes _).mpr (mem_centralizer_iff.mpr fun z hz => hM.1.1.1 z hz m hm), ?_⟩
  intro x
  rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
  simpa only [inv_inv] using M.mul_mem (hM.2.conj_mem m hm x⁻¹) (M.inv_mem hm)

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
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := hP.exists_orderOf_eq_pow x
  obtain ⟨k,hk⟩ := hP.exists_orderOf_eq_pow y
  have hx : x ^ (p ^ k) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hj]
    rw [hj,hk] at ho
    exact pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp ho)
  clear hj ho
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero,pow_one] at hx
    exact hx.symm ▸ (zpowers y).one_mem
  | succ k ih =>
    have hy : orderOf (y ^ p) = p ^ k := by
      rw [orderOf_pow_of_dvd hp.ne_zero (by rw [hk,pow_succ']; exact dvd_mul_right _ _),
        hk,pow_succ',Nat.mul_div_cancel_left _ hp.pos]
    have hx' : (x ^ p) ^ (p ^ k) = 1 := by rw [← pow_mul,← pow_succ',hx]
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (ih ((hc.pow_left p).pow_right p) hy hx')
    have he : (y ^ i) ^ p = x ^ p := by
      rw [← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast,hi]
    have hz : (x * (y ^ i)⁻¹) ^ p = 1 := by
      rw [(Commute.inv_right_iff.mpr (hc.zpow_right i)).mul_pow,inv_pow,he,mul_inv_cancel]
    have hmem : x * (y ^ i)⁻¹ ∈ zpowers y := by
      by_cases ht : x * (y ^ i)⁻¹ = 1
      · rw [ht]; exact one_mem _
      have hline := hU (zpowers (x * (y ^ i)⁻¹)) (zpowers (y ^ (orderOf y / p)))
        ((Nat.card_zpowers _).trans (orderOf_eq_prime hz ht))
        ((Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos _).ne'
          (by rw [hk,pow_succ']; exact dvd_mul_right _ _)))
      exact (zpowers_le.mpr ((zpowers y).pow_mem (mem_zpowers y) _)) (hline.le (mem_zpowers _))
    simpa only [inv_mul_cancel_right] using
      (zpowers y).mul_mem hmem ((zpowers y).zpow_mem (mem_zpowers _) i)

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
    (_hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hx : (QuotientGroup.mk' M x) ^ p = 1) :
    x ∈ centralizer (M : Set P) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hm : QuotientGroup.mk' M x = 1
  · exact hC.le ((QuotientGroup.eq_one_iff _).mp hm)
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
  have he := hU (zpowers (q x)) U ((Nat.card_zpowers _).trans (orderOf_eq_prime hx hm)) hu
  exact ht (show q x ∈ U from he.le (mem_zpowers _))

lemma killed_mem [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hx : x ^ p = 1) : x ∈ M := by
  apply max_contains hp hE.1 hM.1 hx
  apply torsion_centralizes hp hE hM hC hU
  rw [← map_pow, hx, map_one]

variable {N : Subgroup (MulAut P)}

lemma central_of_conj_one {x : P} (hx : MulAut.conj x = 1) : x ∈ center P :=
  mem_center_iff.mpr fun y => (mul_inv_eq_iff_eq_mul.mp
    (show x * y * x⁻¹ = y from DFunLike.congr_fun hx y)).symm

/-- Inner elements lying in the next maximum have central image in W. -/
lemma inner_kernel [Finite P] [M.Normal] [N.Normal] (hp : p.Prime)
    (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hW : OneLine p (P ⧸ M))
    (hN : IsNormalMax p N) (hNC : N < centralizer (N : Set (MulAut P)))
    (hV : OneLine p (MulAut P ⧸ N)) {x : P} (hx : MulAut.conj x ∈ N) :
    QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have hxp : x ^ p ∈ center P := central_of_conj_one (by
    rw [map_pow]; exact hN.1.1.2 _ hx)
  have step (y : P) (hy : MulAut.conj (y ^ p) ∈ N) : Commute (q y) (q x) := by
    have hc : MulAut.conj y ∈ centralizer (N : Set (MulAut P)) := by
      apply torsion_centralizes hp hEA hN hNC hV
      rw [← map_pow, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hy
    have hcomm := mem_centralizer_iff.mp hc _ hx
    have hz : x⁻¹ * MulAut.conj y x ∈ center P := by
      apply central_of_conj_one
      rw [MulAut.conj_apply, map_mul, map_inv, map_mul, map_mul, map_inv, ← hcomm,
        mul_inv_cancel_right, inv_mul_cancel]
    have he := (show Commute x (x⁻¹ * MulAut.conj y x) from mem_center_iff.mp hz x).mul_pow p
    rw [mul_inv_cancel_left, ← map_pow, MulAut.conj_apply,
      mem_center_iff.mp hxp y, mul_assoc, mul_inv_cancel, mul_one] at he
    have hm := killed_mem hp hE hM hC hW (mul_left_cancel (he.symm.trans (mul_one _).symm))
    have hq : q (x⁻¹ * MulAut.conj y x) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul] at hq
    exact hq
  apply mem_center_iff.mpr
  intro w
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M w
  obtain ⟨k,hk⟩ := hE.1 y
  change Commute (q y) (q x)
  -- Climb back through the p-powers. If y^p is a power of x modulo M,
  -- its inner automorphism belongs to N; otherwise x is already a power of y.
  induction k generalizing y with
  | zero =>
    simp only [pow_zero,pow_one] at hk
    rw [hk,map_one]
    exact Commute.one_left _
  | succ k ih =>
    have hc := ih (y ^ p) (by rw [← pow_mul,← pow_succ',hk])
    rcases le_total (orderOf (q (y ^ p))) (orderOf (q x)) with h | h
    · obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (nested_powers hp (hE.1.to_quotient M) hW hc h)
      rw [← map_zpow] at hi
      obtain ⟨m,hm,he⟩ := (QuotientGroup.mk'_eq_mk' M).mp hi
      apply step
      rw [← he, map_mul, map_zpow]
      exact N.mul_mem (N.zpow_mem hx i)
        (killed_mem hp hEA hN hNC hV (by rw [← map_pow, hM.1.1.2 _ hm, map_one]))
    · obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (nested_powers hp (hE.1.to_quotient M) hW hc.symm h)
      rw [← hi,map_pow]
      exact ((Commute.refl (q y)).pow_right p).zpow_right i

lemma cyclic_quotient [Finite P] [M.Normal] [N.Normal] (hp : p.Prime)
    (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hW : OneLine p (P ⧸ M))
    (hN : IsNormalMax p N) (hNC : N < centralizer (N : Set (MulAut P)))
    (hV : OneLine p (MulAut P ⧸ N)) : IsCyclic (P ⧸ M) := by
  have hs : shifts M ≤ N := fun d hd => killed_mem hp hEA hN hNC hV (shift_elem hM.1.1 |>.2 d hd)
  let f := QuotientGroup.map M N MulAut.conj (fun _ h => hs (inner_shift hM h))
  apply cyclic_from_lines hp (hE.1.to_quotient M) (hEA.1.to_quotient N) hW hV f
  · intro w hw
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    apply inner_kernel hp hE hEA hM hC hW hN hNC hV
    exact (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hw)
  · intro w hw hwp
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    have hc := torsion_centralizes hp hE hM hC hW hwp
    exact (QuotientGroup.eq_one_iff (MulAut.conj x)).mpr
      (hs ⟨(inner_fixes _).mpr hc, (inner_cosets _).mpr hw⟩)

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

/-- The normal form `x^i m` allows replacing `x` by any lift `y` of the
same generator that has the same power at the quotient order. -/
lemma shift_of_relation [Finite P] [M.Normal] (hM : IsElemAb p M) {x y : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    (hy : QuotientGroup.mk' M y = QuotientGroup.mk' M x)
    (hr : y ^ orderOf (QuotientGroup.mk' M x) = x ^ orderOf (QuotientGroup.mk' M x)) :
    ∃ a ∈ shifts M, a x = y := by
  let q := QuotientGroup.mk' M
  let d (i : ℤ) := y ^ i * (x ^ i)⁻¹
  have hd (i : ℤ) : d i ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y ^ i * (x ^ i)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,map_zpow,show q y = q x from hy,mul_inv_cancel]
  have well (i j : ℤ) (he : q x ^ i = q x ^ j) : d i = d j := by
    obtain ⟨n,hn⟩ := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
    have h : y ^ (i-j) = x ^ (i-j) := by
      rw [hn,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hr]
    change y ^ i * (x ^ i)⁻¹ = y ^ j * (x ^ j)⁻¹
    rw [show y ^ i = y ^ j * y ^ (i-j) by rw [← zpow_add]; congr 1; omega,
      h, show x ^ (i-j) = (x ^ j)⁻¹ * x ^ i by
        rw [show i-j = -j+i by omega,zpow_add,zpow_neg],mul_assoc,mul_assoc,
      mul_inv_cancel,mul_one]
  choose idx hi using fun g : P => mem_zpowers_iff.mp (hg (q g))
  let f (g : P) := d (idx g) * g
  have eval (g : P) (i : ℤ) (h : q x ^ i = q g) : f g = d i * g := by
    unfold f
    rw [well _ i ((hi g).trans h.symm)]
  have fix (g : P) (h : g ∈ M) : f g = g := by
    rw [eval g 0 ((zpow_zero _).trans ((QuotientGroup.eq_one_iff _).mpr h).symm)]
    simp [d]
  have mul (g t : P) : f (g * t) = f g * f t := by
    let i := idx g
    let j := idx t
    have h : (x ^ i)⁻¹ * g ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ((x ^ i)⁻¹ * g) = 1
      rw [map_mul,map_inv,map_zpow,show q x ^ i = q g from hi g,inv_mul_cancel]
    rw [eval _ (i+j) (by rw [zpow_add,map_mul]; exact congrArg₂ (· * ·) (hi g) (hi t))]
    change (y ^ (i+j) * (x ^ (i+j))⁻¹) * (g * t) =
      (y ^ i * (x ^ i)⁻¹ * g) * (d j * t)
    rw [zpow_add,zpow_add,mul_inv_rev, mul_assoc (y ^ i) (y ^ j),
      ← mul_assoc (y ^ j), mul_assoc (y ^ i), mul_assoc (y ^ i), mul_assoc (d j),
      ← mul_assoc ((x ^ i)⁻¹), ← mul_assoc (d j), hM.1 _ (hd j) _ h]
    simp only [mul_assoc]
  let F : P →* P := { toFun := f, map_one' := fix 1 M.one_mem, map_mul' := mul }
  have cosets (g : P) : g⁻¹ * F g ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g⁻¹ * (d (idx g) * g)) = 1
    rw [map_mul,map_inv,map_mul,show q (d (idx g)) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (hd _), one_mul,inv_mul_cancel]
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro g he
    have hm := cosets g
    rw [he,mul_one] at hm
    exact (fix g (by simpa using M.inv_mem hm)).symm.trans he
  refine ⟨MulEquiv.ofBijective F ⟨inj,Finite.surjective_of_injective inj⟩,⟨fix,cosets⟩,?_⟩
  change f x = y
  rw [eval x 1 (zpow_one _)]
  simp [d]

/-- All choices of displacement at a cyclic quotient generator yield shifts. -/
lemma shift_at_generator [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    (m : P) (hm : m ∈ M) : ∃ a ∈ shifts M, a x = x * m := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hy : q (x * m) = q x := by
    rw [map_mul,show q m = 1 from (QuotientGroup.eq_one_iff _).mpr hm,mul_one]
  apply shift_of_relation hM.1.1 hg hy
  have hx : q x ≠ 1 := fun he => generator_acts hM.1.1 hE.2.2.1 hg
    (hC.le ((QuotientGroup.eq_one_iff _).mp he))
  obtain ⟨n,hn⟩ := (hE.1.to_quotient M).dvd_orderOf hx
  have hc : x ^ n ∈ centralizer (M : Set P) := by
    apply torsion_centralizes hp hE hM hC hU
    rw [map_pow, ← pow_mul, Nat.mul_comm, ← hn, pow_orderOf_eq_one]
  have eq : q (x ^ n) = q ((x * m) ^ n) := by rw [map_pow,map_pow,hy]
  obtain ⟨t,ht,he⟩ := (QuotientGroup.mk'_eq_mk' M).mp eq
  have hcomm : Commute (x ^ n) t := (mem_centralizer_iff.mp hc _ ht).symm
  change (x * m) ^ orderOf (q x) = x ^ orderOf (q x)
  rw [hn,Nat.mul_comm,pow_mul,pow_mul,← he,hcomm.mul_pow,hM.1.1.2 t ht,mul_one]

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

end BigContra

open BigContra in
theorem big_contra [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hB : BigCent p P) (hBA : BigCent p (MulAut P))
    (hU : UniqAbove p P) (hUA : UniqAbove p (MulAut P)) : False := by
  clear hS hSA
  obtain ⟨M, hM, hC⟩ := hB
  obtain ⟨N, hN, hNC⟩ := hBA
  have : M.Normal := hM.2
  have : N.Normal := hN.2
  have hW := quotient_line hU hM hC
  have hV := quotient_line hUA hN hNC
  have hcyc := cyclic_quotient hp hE hEA hM hC hW hN hNC hV
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := P ⧸ M)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
  have hs : shifts M ≤ N := fun d hd => killed_mem hp hEA hN hNC hV ((shift_elem hM.1.1).2 d hd)
  have heq : shifts M = N := by
    apply eq_of_le_of_card_ge hs
    rw [hN.1.2, hE.2.2.2, ← hM.1.2]
    choose a ha he using fun m : M => shift_at_generator hp hE hM hC hW hw m m.property
    apply Nat.card_le_card_of_injective (fun m : M => (⟨a m, ha m⟩ : shifts M))
    intro m n h
    exact Subtype.ext (mul_left_cancel ((he m).symm.trans
      ((DFunLike.congr_fun (congrArg Subtype.val h) x).trans (he n))))
  have hD : IsNormalMax p (shifts M) := heq.symm ▸ hN
  have hDC : shifts M < centralizer (shifts M : Set (MulAut P)) := by rwa [heq]
  have : (shifts M).Normal := hD.2
  have hV' := quotient_line hUA hD hDC
  obtain ⟨a, ha, hna⟩ := nontrivial_power hp hE hM hC hW hw
  have hcx : MulAut.conj x ∈ onCosets M := (inner_cosets _).mpr (mem_center_iff.mpr
    fun y => hcyc.isMulCommutative.is_comm.comm y _)
  have hnx : MulAut.conj x ∉ fixes M := fun h =>
    generator_acts hM.1.1 hE.2.2.1 hw ((inner_fixes _).mp h)
  have : (fixes M ⊓ onCosets M : Subgroup (MulAut P)).Normal := hD.2
  exact two_factors hp hE.2.1 (fixes M) (onCosets M) hV' ha hna hcx hnx

end PG
end MO27861Skel
