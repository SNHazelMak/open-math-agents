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

/-! ## `muller_r1` (attempt 2)

We bypass the full Müller theorem. If the successor centre is small, every shift
associated to a maximal subgroup is inner. If `Φ(P) ≰ Z(P)`, this gives two commuting
second-centre elements `x,y` independent modulo the centre. Extend them to a maximal
normal abelian subgroup `A`. An outer automorphism fixing `A` pointwise would force
both conjugations to be central in `Aut P`, so rigidity holds for `A`. Gaschütz descent
then splits `A` off and yields a cyclic restriction whose norm embeds the two
independent directions into the prime centre, an impossibility.

For `Φ(P) ≤ Z(P)` we use rank equality directly, rather than classifying extraspecial
groups. The inner automorphisms are elementary abelian, hence `P` has an elementary
abelian maximal subgroup `E`. Choose another maximal subgroup `M` containing a chosen
`x ∉ E`. Then `E ∩ M` is central, `M` is abelian, and `P` splits over `M`. Inverting
`M` forces `p = 2`. Choosing `x` of order greater than two makes the product dihedral;
its affine action on the reflections embeds `P` in `Aut P`, hence gives an isomorphism.

Everything else is proved: `|Z(P)| = p`, `Z(P) ≤ Φ(P)` (from `SLeFrat`), `[Aut P : Inn P] = p`
(from `|Aut P| = |P|`), so `Aut P = ⟨Inn P, α⟩` for any non-inner `α`; for `α ∈ Aut^Φ(P)` every
central shift `x ↦ x·f(x)` with `f : P → Z(P)` killing a maximal subgroup commutes with `Inn P`
and with `α` (which fixes `Z(P)` pointwise as `Aut P` is a `p`-group), hence is central in
`Aut P`; two such shifts for distinct maximal subgroups do not generate a group of order `p`
(`P` is noncyclic), so `|Z(Aut P)| > p`.
-/

section MullerR1

variable {p : ℕ} {P : Type} [Group P]

namespace MullerR1

theorem mr_coatom_hom [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsCoatom M) {Z : Type} [Group Z] (hZ : Nat.card Z = p) :
    ∃ f : P →* Z, ∀ x, f x = 1 ↔ x ∈ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hN : M.Normal := (Group.normalizerCondition_of_isNilpotent).normal_of_coatom M hM
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  have hnt : Nontrivial (P ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h)
  obtain ⟨n, hn, hc⟩ := hQ.nontrivial_iff_card.mp hnt
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let H := (zpowers g).comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun he => ?_)
    · change (QuotientGroup.mk' M x) ∈ zpowers g
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
      have hxH : x ∈ H := by
        change (QuotientGroup.mk' M x) ∈ zpowers g
        rw [QuotientGroup.mk'_apply, hx]
        exact mem_zpowers g
      rw [← he] at hxH
      have h1 : g = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxH
      rw [h1, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
  have hHtop : H = ⊤ := hM.2 H hMH
  have hall : ∀ q : P ⧸ M, q ∈ zpowers g := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : x ∈ H := hHtop ▸ mem_top x
    exact hx
  have hcard : Nat.card (P ⧸ M) = p := (orderOf_eq_card_of_forall_mem_zpowers hall).symm.trans hg
  let e := mulEquivOfPrimeCardEq hcard hZ
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun x => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x

theorem mr_shift (F : P →* P) (h : ∀ x, F x ∈ center P) (hk : ∀ x, F (F x) = 1) :
    ∃ a : MulAut P, ∀ x, a x = x * F x := by
  let a : MulAut P :=
    { toFun := fun x => x * F x
      invFun := fun x => x / F x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y,
          mul_assoc] }
  exact ⟨a, fun _ => rfl⟩

theorem mr_center_map (α : MulAut P) {z : P} (hz : z ∈ center P) : α z ∈ center P := by
  rw [mem_center_iff] at hz ⊢
  intro g
  have : g = α (α.symm g) := (MulEquiv.apply_symm_apply α g).symm
  rw [this, ← map_mul, ← map_mul, hz]

theorem mr_fixZ [Finite P] [hp : Fact p.Prime] (hA : IsPGroup p (MulAut P))
    (hZ : Nat.card (center P) = p) (α : MulAut P) : ∀ z ∈ center P, α z = z := by
  intro z hz
  by_cases h1 : z = 1
  · rw [h1, map_one]
  have hzp : z ^ p = 1 := by
    have := pow_card_eq_one' (x := (⟨z, hz⟩ : center P))
    rw [hZ] at this
    exact congrArg Subtype.val this
  have hoz : orderOf z = p := orderOf_eq_prime hzp h1
  have hle : zpowers z ≤ center P := zpowers_le.mpr hz
  have heq : zpowers z = center P :=
    eq_of_le_of_card_ge hle (by rw [hZ, Nat.card_zpowers, hoz])
  have hαz : α z ∈ zpowers z := heq ▸ mr_center_map α hz
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hαz
  simp only at hk
  have hn : ∀ n : ℕ, (α ^ n) z = z ^ (k ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_pow, ← hk, ← pow_mul, pow_succ', mul_comm]
  have : Finite (MulAut P) := inferInstance
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  have h1' : z ^ (k ^ p ^ m) = z ^ 1 := by
    rw [← hn, ← hm, pow_card_eq_one', pow_one, MulAut.one_apply]
  rw [pow_eq_pow_iff_modEq, hoz] at h1'
  have h2 : ((k ^ p ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1'
  rw [Nat.cast_pow, ZMod.pow_card_pow] at h2
  have h3 : k ≡ 1 [MOD orderOf z] := hoz ▸ (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
  rw [← hk, (pow_eq_pow_iff_modEq).mpr h3, pow_one]

theorem mr_top_of_index (A : Type) [Group A] {H K : Subgroup A} (hp : p.Prime) (hHK : H ≤ K)
    (hi : H.index = p) (hK : ¬ K ≤ H) : K = ⊤ := by
  have h := relIndex_mul_index hHK
  rw [hi] at h
  have hd : K.index ∣ p := Dvd.intro_left _ h
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · exact index_eq_one.mp h1
  · rw [h1] at h
    have : H.relIndex K = 1 := by
      have := hp.pos
      nlinarith
    exact absurd (relIndex_eq_one.mp this) hK

theorem mr_ker_conj : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h g
    have := congrArg (fun a : MulAut P => a g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext g
    rw [MulAut.conj_apply, MulAut.one_apply, ← h g, mul_inv_cancel_right]

theorem mr_inn_index [Finite P] (hcard : Nat.card (MulAut P) = Nat.card P) :
    (MulAut.conj : P →* MulAut P).range.index = Nat.card (center P) := by
  have h1 := (MulAut.conj : P →* MulAut P).range.card_mul_index
  have h2 := (center P).card_mul_index
  have h3 := Subgroup.index_ker (MulAut.conj : P →* MulAut P)
  rw [mr_ker_conj] at h3
  rw [hcard, ← h3, ← h2, mul_comm] at h1
  have : 0 < (center P).index := Nat.pos_of_ne_zero (FiniteIndex.index_ne_zero)
  exact Nat.eq_of_mul_eq_mul_right this h1

theorem mr_autPow (a : MulAut P) {x z : P} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']

theorem mr_key [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) (hZ : Nat.card (center P) = p) (hZF : center P ≤ frattini P)
    (α : MulAut P) (hα : ∀ x, x⁻¹ * α x ∈ frattini P)
    (htop : ∀ K : Subgroup (MulAut P), (MulAut.conj : P →* MulAut P).range ≤ K → α ∈ K →
      K = ⊤) :
    p < Nat.card (center (MulAut P)) := by
  have hcent : ∀ M : Subgroup P, IsCoatom M → ∃ τ ∈ center (MulAut P), ∃ F : P →* P,
      (∀ x, τ x = x * F x) ∧ (∀ x, F x = 1 ↔ x ∈ M) ∧ (∀ x, F x ∈ center P) := by
    intro M hM
    obtain ⟨f, hf⟩ := mr_coatom_hom hP hM hZ
    let F : P →* P := (center P).subtype.comp f
    have hFc : ∀ x, F x ∈ center P := fun x => (f x).2
    have hF1 : ∀ x, F x = 1 ↔ x ∈ M := by
      intro x
      rw [← hf x]
      simp [F]
    have hΦ : ∀ x ∈ frattini P, F x = 1 := fun x hx => (hF1 x).mpr (frattini_le_coatom hM hx)
    have hk : ∀ x, F (F x) = 1 := fun x => hΦ _ (hZF (hFc x))
    obtain ⟨τ, hτ⟩ := mr_shift F hFc hk
    refine ⟨τ, ?_, F, hτ, hF1, hFc⟩
    have hK : centralizer {τ} = ⊤ := by
      apply htop
      · rintro _ ⟨g, rfl⟩
        rw [mem_centralizer_singleton_iff]
        ext x
        rw [MulAut.mul_apply, MulAut.mul_apply, hτ, MulAut.conj_apply, MulAut.conj_apply, hτ,
          map_mul, map_mul, map_inv]
        have c1 := mem_center_iff.mp (hFc x) g⁻¹
        have c2 := mem_center_iff.mp (hFc g) (F x)
        rw [← c2, mul_inv_cancel_right]
        simp only [mul_assoc]
        rw [c1]
      · rw [mem_centralizer_singleton_iff]
        ext x
        rw [MulAut.mul_apply, MulAut.mul_apply, hτ, hτ, map_mul,
          mr_fixZ hA hZ α _ (hFc x)]
        congr 1
        have : α x = x * (x⁻¹ * α x) := by group
        rw [this, map_mul, hΦ _ (hα x), mul_one]
    rw [mem_center_iff]
    intro g
    have hg : g ∈ centralizer {τ} := hK ▸ mem_top g
    rw [mem_centralizer_singleton_iff] at hg
    exact hg
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hn isCyclic_of_subsingleton
  obtain ⟨M1, hM1, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_ne_top
  obtain ⟨y, hy⟩ : ∃ y, y ∉ M1 := by
    by_contra h
    push Not at h
    exact hM1.1 (eq_top_iff.mpr fun y _ => h y)
  have hzy : zpowers y ≠ ⊤ := fun h => hn ⟨⟨y, fun x => (h ▸ mem_top x : x ∈ zpowers y)⟩⟩
  obtain ⟨M2, hM2, hyM2⟩ := (eq_top_or_exists_le_coatom (zpowers y)).resolve_left hzy
  obtain ⟨x, hx1, hx2⟩ : ∃ x, x ∈ M1 ∧ x ∉ M2 := by
    by_contra h
    push Not at h
    rcases hM1.le_iff.mp h with h' | h'
    · exact hM2.1 h'
    · exact hy (h' ▸ hyM2 (mem_zpowers y))
  obtain ⟨τ1, hτ1c, F1, hτ1, hF1, hF1c⟩ := hcent M1 hM1
  obtain ⟨τ2, hτ2c, F2, hτ2, hF2, -⟩ := hcent M2 hM2
  by_contra hle
  push Not at hle
  have hτ1ne : τ1 ≠ 1 := by
    intro h
    have := hτ1 y
    rw [h, MulAut.one_apply, left_eq_mul] at this
    exact hy ((hF1 y).mp this)
  obtain ⟨k, hk⟩ := (hA.to_subgroup (center (MulAut P))).exists_card_eq
  have hcard : Nat.card (center (MulAut P)) = p := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exfalso
        rw [pow_zero] at hk
        have := eq_bot_of_card_eq _ hk
        exact hτ1ne (mem_bot.mp (this ▸ hτ1c))
      · rw [hk, pow_one]
    · exfalso
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos h
      have : p < p ^ 2 := by
        rw [sq]; exact lt_mul_left hp.out.pos hp.out.one_lt
      omega
  have hτ1p : τ1 ^ p = 1 := by
    have := pow_card_eq_one' (x := (⟨τ1, hτ1c⟩ : center (MulAut P)))
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hcy : zpowers τ1 = center (MulAut P) :=
    eq_of_le_of_card_ge (zpowers_le.mpr hτ1c)
      (by rw [hcard, Nat.card_zpowers, orderOf_eq_prime hτ1p hτ1ne])
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hcy ▸ hτ2c : τ2 ∈ zpowers τ1)
  simp only at hj
  have hfix : τ1 (F1 x) = F1 x := by
    rw [hτ1, (hF1 _).mpr (frattini_le_coatom hM1 (hZF (hF1c x))), mul_one]
  have h1 := mr_autPow τ1 (hτ1 x) hfix j
  rw [hj, hτ2, (hF1 x).mpr hx1, one_pow, mul_one, mul_eq_left] at h1
  exact hx2 ((hF2 x).mp h1)

section Extra
open scoped commutatorElement
variable [Finite P] [hp : Fact p.Prime]

theorem mr_class_two (hP : IsPGroup p P) (hZ : Nat.card (center P) = p)
    (hΦ : frattini P ≤ center P) :
    (∀ x y : P, ⁅x,y⁆ ∈ center P) ∧ ∀ x : P, x ^ p ∈ center P := by
  have aux (t : P) (ht : ∀ f : P →* center P, f t = 1) : t ∈ center P := by
    apply hΦ
    simp only [frattini, Order.radical, mem_iInf, Set.mem_ofPred_eq]
    intro M hM
    obtain ⟨f,hf⟩ := mr_coatom_hom hP hM hZ
    exact (hf _).mp (ht _)
  constructor
  · intro x y
    apply aux
    intro f
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (mem_center_iff.mp (f y).property (f x))
  · intro x
    apply aux
    intro f
    rw [map_pow, ← hZ]
    exact pow_card_eq_one'

omit hp in
private lemma mr_bdd {G : Type} [Group G] [Finite G] (h : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup G, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card G), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le h.one_lt (hk ▸ H.card_le_card_group)

theorem mr_coatom_index (hP : IsPGroup p P) (hZ : Nat.card (center P) = p)
    {M : Subgroup P} (hm : IsCoatom M) : M.index = p := by
  obtain ⟨f,hf⟩ := mr_coatom_hom hP hm hZ
  have he : M = f.ker := Subgroup.ext fun x => (hf x).symm
  have hd : M.index ∣ p := by
    rw [he, index_ker, ← hZ]
    exact f.range.card_subgroup_dvd_card
  exact ((Nat.dvd_prime hp.out).mp hd).resolve_left (one_lt_index_of_ne_top hm.1).ne'

theorem mr_elem_coatom (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (hr : eaRank p (MulAut P) = eaRank p P)
    (hZ : Nat.card (center P) = p) (hΦ : frattini P ≤ center P) :
    ∃ E : Subgroup P, IsCoatom E ∧ IsElemAb p E := by
  obtain ⟨hc,ht⟩ := mr_class_two hP hZ hΦ
  let c := (MulAut.conj : P →* MulAut P)
  have hi : IsElemAb p c.range := by
    constructor
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact MonoidHom.mem_ker.mp (show ⁅x,y⁆ ∈ c.ker by rw [mr_ker_conj]; exact hc x y)
    · rintro _ ⟨x,rfl⟩
      rw [← map_pow]
      exact MonoidHom.mem_ker.mp (show x ^ p ∈ c.ker by rw [mr_ker_conj]; exact ht x)
  obtain ⟨k,hk⟩ := (hA.to_subgroup c.range).exists_card_eq
  have hle : k ≤ eaRank p (MulAut P) := le_csSup (mr_bdd hp.out) ⟨c.range, hi, hk⟩
  rw [hr] at hle
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨E,hel,hE⟩ := Nat.sSup_mem hs (mr_bdd hp.out)
  have he : E ≠ ⊤ := by
    intro h
    exact hn ⟨⟨fun x y => hel.1 x (h.ge (mem_top _)) y (h.ge (mem_top _))⟩⟩
  obtain ⟨M,hm,hem⟩ := (eq_top_or_exists_le_coatom E).resolve_left he
  have hm' : Nat.card M = Nat.card c.range := by
    apply Nat.eq_of_mul_eq_mul_right hp.out.pos
    rw [← mr_coatom_index hP hZ hm, M.card_mul_index, mr_coatom_index hP hZ hm,
      ← hZ, ← index_ker, mr_ker_conj, index_mul_card]
  have h : E = M := eq_of_le_of_card_ge hem (by
    rw [hm',hk,hE]
    exact pow_le_pow_right₀ hp.out.one_lt.le hle)
  exact ⟨E,h.symm ▸ hm,hel⟩

theorem mr_split (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hZ : Nat.card (center P) = p) (hΦ : frattini P ≤ center P)
    {E : Subgroup P} (he : IsCoatom E) (hel : IsElemAb p E)
    {x : P} (hx : x ∉ E) :
    ∃ M K : Subgroup P, M.Normal ∧ M.IsComplement' K ∧ Nat.card K = p ∧
      IsMulCommutative M ∧ x ∈ M ∧ (∀ k : K, k ≠ 1 → ⁅k.val,x⁆ ≠ 1) ∧
      (∀ m ∈ M, ∃ n : ℤ, ∃ z ∈ center P, m = x ^ n * z) := by
  have gen (H : Subgroup P) (hle : E ≤ H) (hh : x ∈ H) : H = ⊤ :=
    he.2 H (lt_of_le_of_ne hle fun h => hx (h.ge hh))
  have cent (z : P) (hz : z ∈ E) (h : z * x = x * z) : z ∈ center P := by
    have ht : centralizer {z} = ⊤ :=
      gen _ (fun t ht => mem_centralizer_singleton_iff.mpr (hel.1 t ht z hz))
        (mem_centralizer_singleton_iff.mpr h.symm)
    exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (ht.ge (mem_top _))
  obtain ⟨y,hy,hny⟩ : ∃ y ∈ E, y * x ≠ x * y := by
    by_contra! h
    have hc : x ∈ center P := by
      have ht : centralizer {x} = ⊤ :=
        gen _ (fun t ht => mem_centralizer_singleton_iff.mpr (h t ht))
          (mem_centralizer_singleton_iff.mpr rfl)
      exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (ht.ge (mem_top _))
    exact hn (center_eq_top_iff.mp (gen _ (fun t ht => cent t ht (h t ht)) hc))
  have hc := (mr_class_two hP hZ hΦ).1
  let f : P →* center P :=
    { toFun := fun t => ⟨⁅t,x⁆,hc t x⟩
      map_one' := Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (by simp))
      map_mul' := by
        intro a b
        apply Subtype.ext
        change ⁅a*b,x⁆ = ⁅a,x⁆ * ⁅b,x⁆
        rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc b x) a,
          mul_inv_cancel_right, mem_center_iff.mp (hc a x) _] }
  have mem (t : P) : t ∈ f.ker ↔ t * x = x * t := by
    rw [MonoidHom.mem_ker, ← Subtype.val_inj, ← commutatorElement_eq_one_iff_mul_comm]
    rfl
  have hfy : f y ≠ 1 := fun h => hny ((mem y).mp h)
  have hr : f.range = ⊤ := eq_top_iff.mpr fun t _ =>
    (zpowers_le.mpr (show f y ∈ f.range from ⟨y,rfl⟩)) (mem_zpowers_of_prime_card hZ hfy)
  have hy1 : y ≠ 1 := fun h => hfy (h ▸ map_one f)
  have hk : Nat.card (zpowers y) = p := (Nat.card_zpowers _).trans
    (orderOf_eq_prime (hel.2 y hy) hy1)
  have hd : Disjoint f.ker (zpowers y) := by
    apply Subgroup.disjoint_def.mpr
    intro g hg hgy
    by_contra hg1
    obtain ⟨n,hn'⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hk
      (g := ⟨g,hgy⟩) (g' := ⟨y,mem_zpowers _⟩) (fun h => hg1 (congrArg Subtype.val h)))
    exact hfy (MonoidHom.mem_ker.mp ((show g ^ n = y from congrArg Subtype.val hn') ▸
      f.ker.zpow_mem hg n))
  have hs : f.ker.IsComplement' (zpowers y) := isComplement'_of_card_mul_and_disjoint
    (by rw [hk, ← hZ, ← f.ker.card_mul_index, index_ker, hr, card_top]) hd
  have hxm := (mem x).mpr rfl
  obtain ⟨u,hu⟩ := mr_coatom_hom hP he hZ
  have ux : u x ≠ 1 := fun h => hx ((hu x).mp h)
  have decomp (m : P) (hm : m ∈ f.ker) : ∃ n : ℤ, ∃ z ∈ center P, m = x ^ n * z := by
    obtain ⟨n,h⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hZ ux (g' := u m))
    have hz : (x ^ n)⁻¹ * m ∈ E := (hu _).mp (by rw [map_mul,map_inv,map_zpow,h,inv_mul_cancel])
    refine ⟨n,_,cent _ hz ((mem _).mp (f.ker.mul_mem (f.ker.inv_mem
      (f.ker.zpow_mem hxm n)) hm)),(mul_inv_cancel_left _ _).symm⟩
  refine ⟨_,_,inferInstance,hs,hk,?_,hxm,?_,decomp⟩
  · constructor
    constructor
    intro a b
    apply Subtype.ext
    change a.val * b.val = b.val * a.val
    obtain ⟨n,z,hz,ha⟩ := decomp a a.property
    rw [ha]
    exact (((show Commute b.val x from (mem _).mp b.property).zpow_right n).mul_right
      (show Commute b.val z from mem_center_iff.mp hz _)).symm.eq
  · intro k hkn h
    exact hkn (Subtype.ext (Subgroup.disjoint_def.mp hd
      ((mem _).mpr (commutatorElement_eq_one_iff_mul_comm.mp h)) k.property))

open SemidirectProduct

def flipLeft {H L : Type} [Group H] [Group L] (φ : L →* MulAut H)
    (ha : IsMulCommutative H) : MulAut (H ⋊[φ] L) where
  toFun g := ⟨g.left⁻¹,g.right⟩
  invFun g := ⟨g.left⁻¹,g.right⟩
  left_inv g := SemidirectProduct.ext (inv_inv _) rfl
  right_inv g := SemidirectProduct.ext (inv_inv _) rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change (g.left * φ g.right h.left)⁻¹ = g.left⁻¹ * φ g.right h.left⁻¹
      rw [map_inv, mul_inv_rev, ha.is_comm.comm]
    · rfl

omit [Finite P] in
theorem mr_binary (hA : IsPGroup p (MulAut P)) (hn : ¬ IsMulCommutative P)
    {M K : Subgroup P} [M.Normal] (hc : M.IsComplement' K) (hk : Nat.card K = p)
    (ha : IsMulCommutative M) (hP : IsPGroup p P) : p = 2 := by
  by_contra hne
  have hcop := (Nat.coprime_primes hp.out Nat.prime_two).mpr hne
  let e := mulEquivSubgroup hc
  let φ := M.normalizerMonoidHom.comp (inclusion (show K ≤ normalizer M by
    rw [M.normalizer_eq_top]; exact le_top))
  let a := flipLeft φ ha
  have ht : a ^ 2 = 1 := by
    rw [sq]
    exact MulEquiv.ext fun g => SemidirectProduct.ext (inv_inv g.left) rfl
  have hi : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hA.of_equiv (MulAut.congr e.symm)).orderOf_coprime hcop a) dvd_rfl
    (orderOf_dvd_of_pow_eq_one ht))
  have hb : M = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hm : (⟨x,hx⟩ : M)⁻¹ = ⟨x,hx⟩ :=
      congrArg SemidirectProduct.left (DFunLike.congr_fun hi (inl (φ := φ) (⟨x,hx⟩ : M)))
    have ht' : x ^ 2 = 1 := by rw [sq, mul_eq_one_iff_inv_eq]; exact congrArg Subtype.val hm
    exact mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (hP.orderOf_coprime hcop x) dvd_rfl (orderOf_dvd_of_pow_eq_one ht')))
  have hcard : Nat.card P = p := by rw [← hc.card_mul_card, hb, hk]; simp
  have : IsCyclic P := isCyclic_of_prime_card hcard
  exact hn IsCyclic.isMulCommutative

/- Over an involutory complement, a translation on the nonidentity coset
is a cocycle. Composing with the action on the kernel gives a faithful
copy of the semidirect product inside its own automorphism group. -/
theorem mr_affine {H L : Type} [Group H] [Group L] (φ : L →* MulAut H)
    (hk : Nat.card L = 2) (ha : IsMulCommutative H)
    (hi : ∀ k : L, k ≠ 1 → ∀ m : H, φ k m = m⁻¹)
    (hx : ∃ x : H, x ^ 2 ≠ 1) :
    ∃ F : H ⋊[φ] L →* MulAut (H ⋊[φ] L), Function.Injective F := by
  classical
  let t (a : H) (k : L) := if k = 1 then 1 else a
  have ht (a : H) (i j : L) : t a (i*j) = t a i * φ i (t a j) := by
    by_cases hi' : i = 1
    · simp [t,hi']
    by_cases hj : j = 1
    · simp [t,hj]
    have hij := ((Nat.card_eq_two_iff' (1 : L)).mp hk).unique hi' hj
    have h1 : i*j = 1 := by rw [← hij, ← sq, ← hk]; exact pow_card_eq_one'
    simp [t,h1,hi',hj,hi i hi']
  let act (w g : H ⋊[φ] L) : H ⋊[φ] L :=
    ⟨φ w.right g.left * t w.left g.right,g.right⟩
  have one (g : H ⋊[φ] L) : act 1 g = g := by
    refine SemidirectProduct.ext ?_ rfl
    change φ 1 g.left * t 1 g.right = g.left
    simp [t]
  have comp (w v g : H ⋊[φ] L) : act (w*v) g = act w (act v g) := by
    refine SemidirectProduct.ext ?_ rfl
    change φ (w.right*v.right) g.left * t (w.left * φ w.right v.left) g.right =
      φ w.right (φ v.right g.left * t v.left g.right) * t w.left g.right
    rw [map_mul, MulAut.mul_apply, map_mul, mul_assoc]
    by_cases hg : g.right = 1
    · simp [t,hg]
    simp only [t,if_neg hg]
    rw [ha.is_comm.comm w.left]
  have mult (w g h : H ⋊[φ] L) : act w (g*h) = act w g * act w h := by
    refine SemidirectProduct.ext ?_ rfl
    change φ w.right (g.left * φ g.right h.left) * t w.left (g.right * h.right) =
      φ w.right g.left * t w.left g.right *
        φ g.right (φ w.right h.left * t w.left h.right)
    have : IsCyclic L := isCyclic_of_prime_card hk
    have eq := (IsCyclic.isMulCommutative (α := L)).is_comm.comm w.right g.right
    rw [map_mul, ht, map_mul, ← MulAut.mul_apply, ← map_mul, eq, map_mul, MulAut.mul_apply]
    simp only [mul_assoc]
    rw [← mul_assoc (φ g.right (φ w.right h.left)), ha.is_comm.comm _ (t w.left g.right),
      mul_assoc]
  let F : H ⋊[φ] L →* MulAut (H ⋊[φ] L) :=
    { toFun := fun w =>
        { toFun := act w
          invFun := act w⁻¹
          left_inv := fun g => by rw [← comp,inv_mul_cancel,one]
          right_inv := fun g => by rw [← comp,mul_inv_cancel,one]
          map_mul' := mult w }
      map_one' := MulEquiv.ext one
      map_mul' := fun w v => MulEquiv.ext (comp w v) }
  refine ⟨F,(injective_iff_map_eq_one _).mpr ?_⟩
  intro w hw
  have he (g : H ⋊[φ] L) : φ w.right g.left * t w.left g.right = g.left :=
    congrArg SemidirectProduct.left (DFunLike.congr_fun hw g)
  obtain ⟨k,hk',-⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hk
  apply SemidirectProduct.ext
  · simpa [t,hk'] using he (inr k)
  · change w.right = 1
    by_contra hn
    obtain ⟨x,hx⟩ := hx
    apply hx
    rw [sq,mul_eq_one_iff_inv_eq]
    simpa [t,hi _ hn] using he (inl x)

omit hp in
theorem mr_dihedral {M K : Subgroup P} [M.Normal] (hc : M.IsComplement' K)
    (hk : Nat.card K = 2) (ha : IsMulCommutative M)
    (hi : ∀ k : K, k ≠ 1 → ∀ m : M, k.val * m.val * k.val⁻¹ = m.val⁻¹)
    (hx : ∃ x : M, x ^ 2 ≠ 1) (hcard : Nat.card (MulAut P) = Nat.card P) :
    Nonempty (MulAut P ≃* P) := by
  let φ := M.normalizerMonoidHom.comp (inclusion (show K ≤ normalizer M by
    rw [M.normalizer_eq_top]; exact le_top))
  let e := mulEquivSubgroup hc
  obtain ⟨F,hF⟩ := mr_affine φ hk ha (fun k h m => Subtype.ext (hi k h m)) hx
  let g := (MulAut.congr e).toMonoidHom.comp (F.comp e.symm.toMonoidHom)
  have hg : Function.Injective g := (MulAut.congr e).injective.comp (hF.comp e.symm.injective)
  exact ⟨(MulEquiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨hg,hcard.symm⟩)).symm⟩

theorem extraspecial_aut_pgroup (hP : IsPGroup p P)
    (hA : IsPGroup p (MulAut P)) (hn : ¬ IsMulCommutative P) (hZ : Nat.card (center P) = p)
    (hΦ : frattini P ≤ center P) (hr : eaRank p (MulAut P) = eaRank p P)
    (hcard : Nat.card (MulAut P) = Nat.card P) : Nonempty (MulAut P ≃* P) := by
  obtain ⟨E,he,hel⟩ := mr_elem_coatom hP hA hn hr hZ hΦ
  have hp2 : p = 2 := by
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! hall
      exact he.1 (eq_top_iff.mpr fun t _ => hall t)
    obtain ⟨M,K,hM,hc,hk,ha,-⟩ := mr_split hP hn hZ hΦ he hel hx
    exact mr_binary hA hn hc hk ha hP
  subst hp2
  obtain ⟨x,hx⟩ : ∃ x : P, x ^ 2 ≠ 1 := by
    by_contra! hall
    have inv (g : P) : g⁻¹ = g := mul_eq_one_iff_inv_eq.mp (by rw [← sq,hall])
    refine hn ⟨⟨fun a b => ?_⟩⟩
    exact (inv (a*b)).symm.trans ((mul_inv_rev a b).trans (by rw [inv,inv]))
  obtain ⟨M,K,hM,hc,hk,ha,hxm,hkm,hd⟩ :=
    mr_split hP hn hZ hΦ he hel (show x ∉ E from fun h => hx (hel.2 _ h))
  refine mr_dihedral hc hk ha ?_ ⟨⟨x,hxm⟩,fun h => hx (congrArg Subtype.val h)⟩ hcard
  intro k hkn m
  obtain ⟨hc',ht⟩ := mr_class_two hP hZ hΦ
  have hi : MulAut.conj k.val x = x⁻¹ := by
    have eq : ⁅k.val,x⁆ = (x ^ 2)⁻¹ := congrArg Subtype.val
      (((Nat.card_eq_two_iff' (1 : center P)).mp hZ).unique
        (y₁ := ⟨_,hc' k.val x⟩) (y₂ := ⟨_,(center P).inv_mem (ht x)⟩)
        (fun h => hkm k hkn (congrArg Subtype.val h))
        (fun h => hx (inv_eq_one.mp (congrArg Subtype.val h))))
    rw [conj_eq_commutatorElement_mul,eq,sq,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨n,z,hz,hm⟩ := hd m m.property
  have hz2 : z ^ 2 = 1 := by
    have h := pow_card_eq_one' (x := (⟨z,hz⟩ : center P))
    rw [hZ] at h
    exact congrArg Subtype.val h
  have hz' : z⁻¹ = z := mul_eq_one_iff_inv_eq.mp (by rwa [← sq])
  have hzfix : MulAut.conj k.val z = z := by
    rw [MulAut.conj_apply, mem_center_iff.mp hz, mul_inv_cancel_right]
  change MulAut.conj k.val m.val = m.val⁻¹
  rw [hm,map_mul,map_zpow,hi,hzfix,mul_inv_rev,hz',inv_zpow,mem_center_iff.mp hz]

end Extra
/- Gaschütz descent: adapted from the local proof in gaschutz_order_a2.lean.
Rigidity over P descends through cyclic steps, then forces splitting. -/
def gzSecond (x : P) : Prop := ∀ y : P, ∃ z ∈ center P, MulAut.conj x y = y * z

theorem gz_cpow [Finite P] (hz : Nat.card (center P) = p) {z : P} (h : z ∈ center P) :
    z ^ p = 1 := by
  have e : (⟨z, h⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
  rw [hz] at e
  exact congrArg Subtype.val e

theorem gz_fix {z : P} (h : z ∈ center P) (x : P) : MulAut.conj x z = z := by
  rw [MulAut.conj_apply, mem_center_iff.mp h, mul_inv_cancel_right]

theorem gzSecond.mul {x t : P} (hx : gzSecond x) (ht : gzSecond t) : gzSecond (x*t) := by
  intro a
  obtain ⟨u, hu, eu⟩ := hx a
  obtain ⟨v, hv, ev⟩ := ht a
  refine ⟨u*v, (center P).mul_mem hu hv, ?_⟩
  rw [map_mul, MulAut.mul_apply, ev, map_mul, gz_fix hv, eu, mul_assoc]

theorem gzSecond.one : gzSecond (1 : P) :=
  fun a => ⟨1, (center P).one_mem, by simp⟩

theorem gzSecond.pow {x : P} (hx : gzSecond x) (n : ℕ) : gzSecond (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gzSecond.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem gzSecond.central [Finite P] {x : P} (hx : gzSecond x) (hz : Nat.card (center P) = p) :
    x ^ p ∈ center P := by
  rw [← mr_ker_conj, MonoidHom.mem_ker, map_pow]
  apply MulEquiv.ext
  intro a
  obtain ⟨z, hz', ez⟩ := hx a
  rw [mr_autPow _ ez (gz_fix hz' x), gz_cpow hz hz', mul_one, MulAut.one_apply]

theorem gz_enlarge (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (x : P) (hx : x ∈ centralizer (A : Set P))
    (he : ∀ g : P, g*x*g⁻¹*x⁻¹ ∈ A) :
    ∃ B : Subgroup P, A ≤ B ∧ x ∈ B ∧ B.Normal ∧ IsMulCommutative B := by
  let B := closure (insert x (A : Set P))
  have ha : A ≤ B := fun _ h => subset_closure (Set.mem_insert_of_mem _ h)
  have hb : x ∈ B := subset_closure (Set.mem_insert _ _)
  refine ⟨B, ha, hb, ⟨fun b h g => ?_⟩, ?_⟩
  · suffices B ≤ B.comap (MulAut.conj g).toMonoidHom from this h
    refine (closure_le _).mpr ?_
    intro a hat
    change g * a * g⁻¹ ∈ B
    rcases Set.mem_insert_iff.mp hat with rfl|hm
    · simpa using B.mul_mem (ha (he g)) hb
    · exact ha (na.conj_mem _ hm _)
  · refine Subgroup.isMulCommutative_closure ?_
    intro a ha' b hb'
    rcases Set.mem_insert_iff.mp ha' with rfl|ha'' <;>
      rcases Set.mem_insert_iff.mp hb' with rfl|hb''
    · rfl
    · exact (mem_centralizer_iff.mp hx _ hb'').symm
    · exact mem_centralizer_iff.mp hx _ ha''
    · exact setLike_mul_comm ha'' hb''

theorem gz_central_hit [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] (hn : A ≠ ⊥) : ∃ x ∈ A, x ∈ center P ∧ x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  obtain ⟨k, hk, e⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp ha
  obtain ⟨x,hx,hnx⟩ := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    A (by rw [e]; exact dvd_pow_self p hk.ne') (a := 1) (fun _ => smul_one _)
  refine ⟨x, x.2, mem_center_iff.mpr fun g => ?_, fun hh => hnx (Subtype.ext hh.symm)⟩
  have e' : g * (x : P) * g⁻¹ = (x : P) := congrArg Subtype.val (hx (ConjAct.toConjAct g))
  exact mul_inv_eq_iff_eq_mul.mp e'

theorem gz_maximal [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (x y : P) (hx : gzSecond x) (hy : gzSecond y) (hxy : x*y = y*x) :
    ∃ A : Subgroup P, center P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ A.Normal ∧
      IsMulCommutative A ∧ centralizer (A : Set P) ≤ A := by
  have hstep : ∀ z : P, gzSecond z → ∀ g : P, g*z*g⁻¹*z⁻¹ ∈ center P := by
    intro z hz g
    obtain ⟨v,hv,e⟩ := hz g
    rw [MulAut.conj_apply, mem_center_iff.mp hv] at e
    have e' : z*g*z⁻¹*g⁻¹ = v := by rw [e, mul_inv_cancel_right]
    rw [show g*z*g⁻¹*z⁻¹ = (z*g*z⁻¹*g⁻¹)⁻¹ by group, e']
    exact (center P).inv_mem hv
  obtain ⟨D,hD,hd,nd,cd⟩ := gz_enlarge (center P) x (by rw [centralizer_center]; trivial)
    (hstep x hx)
  let E := D ⊓ centralizer ({y} : Set P)
  have he : center P ≤ E := le_inf hD (center_le_centralizer _)
  have hxe : x ∈ E := ⟨hd, mem_centralizer_iff.mpr (by
    intro g hg
    obtain rfl : g = y := hg
    exact hxy.symm)⟩
  have ne : E.Normal := by
    refine ⟨fun a ha g => ⟨nd.conj_mem _ ha.1 _, ?_⟩⟩
    have hem : g⁻¹*y*g ∈ centralizer ({a} : Set P) := by
      have hya : y ∈ centralizer ({a} : Set P) := by
        rw [mem_centralizer_iff]
        rintro _ (rfl : _ = a)
        exact (mem_centralizer_iff.mp ha.2 y rfl).symm
      have hj := (center_le_centralizer ({a} : Set P)) (hstep y hy g⁻¹)
      simpa using (centralizer ({a} : Set P)).mul_mem hj hya
    have hcomm := mem_centralizer_iff.mp hem a rfl
    change g * a * g⁻¹ ∈ centralizer ({y} : Set P)
    rw [mem_centralizer_iff]
    intro b hb
    have eb : b = y := hb
    subst b
    calc y * (g * a * g⁻¹) = g * (g⁻¹*y*g * a) * g⁻¹ := by group
      _ = _ := by rw [← hcomm]; group
  have ce : IsMulCommutative E := le_centralizer_iff_isMulCommutative.mp
    ((show E ≤ D from inf_le_left).trans
      ((le_centralizer D).trans (centralizer_le (show (E : Set P) ⊆ D from inf_le_left))))
  obtain ⟨F,hf,hyf,nf,cf⟩ := gz_enlarge E y
    (mem_centralizer_iff.mpr fun a ha => (mem_centralizer_iff.mp ha.2 y rfl).symm)
    (fun g => he (hstep y hy g))
  let s := {A : Subgroup P | F ≤ A ∧ A.Normal ∧ IsMulCommutative A}
  obtain ⟨A,⟨hfa,na,ca⟩,hm⟩ := s.toFinite.exists_maximal
    (show s.Nonempty from ⟨F, le_rfl, nf, cf⟩)
  refine ⟨A, (he.trans hf).trans hfa, hfa (hf hxe), hfa hyf, na, ca, ?_⟩
  let q := QuotientGroup.mk' A
  let C := centralizer (A : Set P)
  have nc : (C.map q).Normal := Normal.map (by infer_instance : C.Normal) q
    (QuotientGroup.mk'_surjective _)
  by_contra hn
  have hne : C.map q ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, show q.ker = A from QuotientGroup.ker_mk' _]
    exact hn
  obtain ⟨_,⟨g,hg,rfl⟩,hc,hg'⟩ := gz_central_hit hp (hP.to_quotient A) (C.map q) hne
  have hstep' : ∀ u : P, u*g*u⁻¹*g⁻¹ ∈ A := by
    intro u
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mem_center_iff.mp hc]
    group
  obtain ⟨B,hab,hgb,nb,cb⟩ := gz_enlarge A g hg hstep'
  exact hg' ((QuotientGroup.eq_one_iff _).mpr ((hm
    (show B ∈ s from ⟨hfa.trans hab, nb, cb⟩) hab) hgb))

def gzGood (A N : Subgroup P) : Prop :=
  ∀ f : P → P, (∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x * f y) →
    (∀ x ∈ N, f x * x⁻¹ ∈ A) → (∀ a ∈ A, f a = a) →
    ∃ a ∈ A, ∀ x ∈ N, f x = a*x*a⁻¹

structure GzStep (M N : Subgroup P) (x : P) (p : ℕ) : Prop where
  le : M ≤ N
  mem : x ∈ N
  gen : ∀ n ∈ N, ∃ a ∈ M, ∃ k : ℕ, a * x^k = n
  norm : ∀ m ∈ M, x*m*x⁻¹ ∈ M
  period : ∀ k : ℕ, x^k ∈ M ↔ p ∣ k

theorem GzStep.extend {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (f : P → P) (y : P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hc : ∀ a ∈ M, f (x*a*x⁻¹) = y * f a * y⁻¹) (hp : f (x^p) = y^p) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ M, ∀ k : ℕ, F (a*x^k) = f a * y^k) ∧ (∀ a ∈ M, F a = f a) ∧ F x = y := by
  classical
  have hone : f 1 = 1 := by
    have he := hm _ M.one_mem _ M.one_mem
    simpa using he
  have hpow : ∀ k : ℕ, x^k ∈ M → f (x^k) = y^k := by
    intro k hk
    obtain ⟨n,rfl⟩ := (s.period k).mp hk
    rw [pow_mul, pow_mul, ← hp]
    clear hk
    have hxp := (s.period p).mpr dvd_rfl
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hm _ (M.pow_mem hxp n) _ hxp, ih, pow_succ]
  have hle : ∀ a ∈ M, ∀ b ∈ M, ∀ k l : ℕ, l ≤ k → a*x^k = b*x^l →
      f a*y^k = f b*y^l := by
    intro a ha b hb k l hl he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm, pow_add, ← mul_assoc] at he
    have hd := mul_right_cancel he
    have hm' : x^d ∈ M := (M.mul_mem_cancel_left ha).mp (hd.symm ▸ hb)
    rw [Nat.add_comm, pow_add, ← mul_assoc, ← hpow _ hm', ← hm _ ha _ hm', hd]
  choose a ha k hk using s.gen
  let F : P → P := fun u => if h : u ∈ N then f (a u h) * y ^ (k u h) else 1
  have hF : ∀ b ∈ M, ∀ l : ℕ, F (b*x^l) = f b*y^l := by
    intro b hb l
    have hu := N.mul_mem (s.le hb) (N.pow_mem s.mem l)
    simp only [F, dif_pos hu]
    rcases le_total l (k _ hu) with h|h
    · exact hle _ (ha _ hu) _ hb _ _ h (hk _ hu)
    · exact (hle _ hb _ (ha _ hu) _ _ h (hk _ hu).symm).symm
  refine ⟨F, ?_, hF, fun b hb => by simpa using hF _ hb 0,
    by simpa [hone] using hF _ M.one_mem 1⟩
  intro u hu v hv
  obtain ⟨b,hb,l,rfl⟩ := s.gen _ hu
  obtain ⟨c,hc',j,rfl⟩ := s.gen _ hv
  have hcon : x^l*c*(x^l)⁻¹ ∈ M ∧
      f (x^l*c*(x^l)⁻¹) = y^l*f c*(y^l)⁻¹ := by
    clear hu
    induction l with
    | zero => simpa using hc'
    | succ l ih =>
      rw [pow_succ', pow_succ', show x*x^l*c*(x*x^l)⁻¹ = x*(x^l*c*(x^l)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  rw [show b*x^l*(c*x^j) = b*(x^l*c*(x^l)⁻¹)*x^(l+j) by rw [pow_add]; group,
    hF _ (M.mul_mem hb hcon.1), hm _ hb _ hcon.1, hcon.2, hF _ hb, hF _ hc', pow_add]
  group

theorem gz_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hm : M ≠ ⊤) :
    ∃ (N : Subgroup P) (x : P), GzStep M N x p ∧ M < N := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  let W := normalizer (M : Set P)
  have hl : M ≤ W := le_normalizer
  let D := M.subgroupOf W
  let q := QuotientGroup.mk' D
  have hq : ∀ x : W, q x = 1 ↔ (x : P) ∈ M := fun x => QuotientGroup.eq_one_iff _
  have hnt : Nontrivial (W ⧸ D) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have hw : W ≤ M := fun x hx => (hq ⟨x,hx⟩).mp (Subsingleton.elim _ _)
    exact hm ((normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) M (le_antisymm hw hl))
  obtain ⟨k,hk,he⟩ := ((hP.to_subgroup W).to_quotient D).nontrivial_iff_card.mp hnt
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := W ⧸ D) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  obtain ⟨x,rfl⟩ := (QuotientGroup.mk'_surjective D) g
  let N := ((zpowers (q x)).comap q).map W.subtype
  have hmN : M ≤ N := fun a ha => ⟨⟨a,hl ha⟩, show q ⟨a,hl ha⟩ ∈ zpowers (q x) by
    rw [(hq ⟨a,hl ha⟩).mpr ha]; exact one_mem _, rfl⟩
  have hxN : (x : P) ∈ N := ⟨x, mem_zpowers _, rfl⟩
  change orderOf (q x) = p at hg
  refine ⟨N,x,⟨hmN,hxN,?_,fun m h => (mem_normalizer_iff.mp x.2 m).mp h, ?_⟩,
    lt_of_le_not_ge hmN ?_⟩
  · rintro _ ⟨a,(ha : q a ∈ zpowers (q x)),rfl⟩
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr ha
    change q x ^ n = q a at hn
    refine ⟨(↑(a*(x^n)⁻¹) : P), (hq _).mp ?_, n, ?_⟩
    · rw [map_mul, map_inv, map_pow, hn, mul_inv_cancel]
    · change (a : P) * ((x : P)^n)⁻¹ * (x : P)^n = a
      group
  · intro n
    change (↑(x^n) : P) ∈ M ↔ p ∣ n
    rw [← hq, map_pow, ← orderOf_dvd_iff_pow_eq_one, hg]
  · intro h
    rw [(hq x).mpr (h hxN), orderOf_one] at hg
    exact hp.ne_one hg.symm

theorem GzStep.back [Finite P] {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (m : P) (hm : m ∈ M) : x⁻¹*m*x ∈ M := by
  let c : M → M := fun a => ⟨x*a*x⁻¹,s.norm _ a.2⟩
  have hi : Function.Injective c := fun a b h => Subtype.ext
    (mul_left_cancel (mul_right_cancel (show x*(a:P)*x⁻¹ = x*(b:P)*x⁻¹ from
      congrArg Subtype.val h)))
  obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp hi ⟨m,hm⟩
  have he : x*(a:P)*x⁻¹ = m := congrArg Subtype.val ha
  rw [← he, show x⁻¹*(x*(a:P)*x⁻¹)*x = (a:P) by group]
  exact a.2

theorem gz_swap_count {D : Type} [Group D] [Finite D] (f g : D →* D)
    (h1 : f.ker ≤ g.range) (h2 : f.range ≤ g.ker) : g.ker ≤ f.range := by
  have he := f.ker.index_mul_card
  have he' := g.ker.card_mul_index
  rw [index_ker] at he he'
  have hpos : 0 < Nat.card g.range := Nat.card_pos
  refine (eq_of_le_of_card_ge h2 ?_).ge
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [he', ← he]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le h1)

theorem gz_displace {A : Subgroup P} [A.Normal] {u v : P} (h : u*v⁻¹ ∈ A) :
    QuotientGroup.mk' A u = QuotientGroup.mk' A v := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr h

theorem gz_cross {A : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (x y z : P) (hy : y*x⁻¹ ∈ A) (hz : z ∈ A) (n : ℕ) :
    (z*y)^n * (y^n)⁻¹ = (z*x)^n * (x^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : (z*x)^n * (x^n)⁻¹ ∈ A := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' A _ = 1
      rw [map_mul, map_inv, map_pow, map_mul, map_pow,
        show QuotientGroup.mk' A z = 1 from (QuotientGroup.eq_one_iff _).mpr hz,
        one_mul, mul_inv_cancel]
    have hcomm := setLike_mul_comm hy (na.conj_mem _ hk x)
    calc
      _ = z * (y * ((z*y)^n * (y^n)⁻¹) * y⁻¹) := by rw [pow_succ', pow_succ' y]; group
      _ = z * ((y*x⁻¹) * (x * ((z*x)^n * (x^n)⁻¹) * x⁻¹) * (y*x⁻¹)⁻¹) := by
        rw [ih]; group
      _ = _ := by rw [hcomm, pow_succ' (z*x), pow_succ' x]; group

theorem gz_norm [Finite P] {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (z : P) (hz : z ∈ A ⊓ centralizer (M : Set P)) (hzx : z*x = x*z) :
    ∃ a ∈ A ⊓ centralizer (M : Set P), (a*x)^p * (x^p)⁻¹ = z := by
  let D := A ⊓ centralizer (M : Set P)
  have hxp := (s.period p).mpr dvd_rfl
  have conj : ∀ u ∈ D, x*u*x⁻¹ ∈ D := by
    intro u hu
    refine ⟨na.conj_mem _ hu.1 _, mem_centralizer_iff.mpr fun m hm => ?_⟩
    have h := mem_centralizer_iff.mp hu.2 _ (s.back _ hm)
    calc m * (x*u*x⁻¹) = x * (x⁻¹*m*x * u) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  have norm : ∀ u ∈ D, ∀ k : ℕ, (u*x)^k * (x^k)⁻¹ ∈ D := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (u*x)^(k+1)*(x^(k+1))⁻¹ =
        u * (x * ((u*x)^k * (x^k)⁻¹) * x⁻¹) by rw [pow_succ', pow_succ' x]; group]
      exact D.mul_mem hu (conj _ ih)
  let f : D →* D := MonoidHom.mk' (fun u => ⟨_,norm _ u.2 p⟩) (by
    intro u v
    apply Subtype.ext
    change ((u:P)*v*x)^p*(x^p)⁻¹ = ((u:P)*x)^p*(x^p)⁻¹ * (((v:P)*x)^p*(x^p)⁻¹)
    have he := gz_cross (A := A) x ((v:P)*x) u (by simpa using v.2.1) u.2.1 p
    rw [mul_assoc (u:P), ← he]; group)
  let g : D →* D := MonoidHom.mk' (fun u =>
    ⟨(u:P)*(x*(u:P)⁻¹*x⁻¹), D.mul_mem u.2 (conj _ (D.inv_mem u.2))⟩) (by
    intro u v
    apply Subtype.ext
    change (u:P)*v*(x*((u:P)*v)⁻¹*x⁻¹) = ((u:P)*(x*(u:P)⁻¹*x⁻¹))*((v:P)*(x*(v:P)⁻¹*x⁻¹))
    have hc := setLike_mul_comm (conj _ (D.inv_mem u.2)).1 (D.mul_mem v.2
      (conj _ (D.inv_mem v.2))).1
    rw [mul_assoc (u:P) (x*(u:P)⁻¹*x⁻¹), hc]
    group)
  have ker : ∀ a : D, a ∈ g.ker ↔ (a:P)*x = x*a := by
    intro a
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (a:P)*(x*(a:P)⁻¹*x⁻¹) = 1 ↔ _
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have h1 : f.ker ≤ g.range := by
    intro u hu
    have he : ((u:P)*x)^p = x^p := mul_inv_eq_one.mp
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
    have hc : ∀ a ∈ M, id (x*a*x⁻¹) = ((u:P)*x)*id a*((u:P)*x)⁻¹ := by
      intro a ha
      change x*a*x⁻¹ = ((u:P)*x)*a*((u:P)*x)⁻¹
      have h := mem_centralizer_iff.mp u.2.2 _ (s.norm _ ha)
      calc
        _ = (u:P)*(x*a*x⁻¹)*(u:P)⁻¹ := by rw [← h, mul_inv_cancel_right]
        _ = _ := by group
    obtain ⟨F,hF,form,fix,hx⟩ := s.extend id _ (fun _ _ _ _ => rfl) hc he.symm
    have hd : ∀ a ∈ N, F a * a⁻¹ ∈ A := by
      intro a ha
      obtain ⟨m,hm,k,rfl⟩ := s.gen _ ha
      rw [form _ hm, id_eq, show m*((u:P)*x)^k*(m*x^k)⁻¹ =
        m*(((u:P)*x)^k*(x^k)⁻¹)*m⁻¹ by group]
      exact na.conj_mem _ (norm _ u.2 k).1 _
    obtain ⟨a,ha,e⟩ := hg F hF hd (fun _ h => fix _ (ham h))
    have hda : a ∈ D := ⟨ha,mem_centralizer_iff.mpr fun m hm =>
      (mul_inv_eq_iff_eq_mul.mp ((e m (s.le hm)).symm.trans (fix _ hm))).symm⟩
    refine ⟨⟨a,hda⟩, Subtype.ext ?_⟩
    change a * (x*a⁻¹*x⁻¹) = (u:P)
    rw [← mul_assoc, ← mul_assoc, ← e x s.mem, hx, mul_inv_cancel_right]
  have h2 : f.range ≤ g.ker := by
    rintro _ ⟨u,rfl⟩
    rw [ker]
    let v := ((u:P)*x)^p*(x^p)⁻¹
    have hv := norm _ u.2 p
    have e : Commute ((u:P)*x) (x^p) :=
      (show Commute (u:P) (x^p) from (mem_centralizer_iff.mp u.2.2 _ hxp).symm).mul_left
        ((Commute.refl x).pow_right _)
    have hvc : Commute ((u:P)*x) v := ((Commute.refl _).pow_right _).mul_right e.inv_right
    have he : Commute (u:P) v := setLike_mul_comm u.2.1 hv.1
    change v*x = x*v
    exact mul_left_cancel (show (u:P)*(v*x) = (u:P)*(x*v) by
      rw [← mul_assoc, he.eq, mul_assoc, ← hvc.eq, mul_assoc])
  obtain ⟨a,ea⟩ := gz_swap_count f g h1 h2 ((ker ⟨z,hz⟩).mpr hzx)
  exact ⟨a,a.2,congrArg Subtype.val ea⟩

theorem gz_lift [Finite P] (_hp : p.Prime) (_hP : IsPGroup p P)
    {A M N : Subgroup P} [A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A)
    (hi : ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ N, F a * a⁻¹ ∈ A) ∧ (∀ a ∈ M, F a = f a) := by
  obtain ⟨y,hy,hc⟩ := hi
  let q := QuotientGroup.mk' A
  have eq : ∀ a : P, q a = 1 ↔ a ∈ A := fun a => QuotientGroup.eq_one_iff a
  have ey : q y = q x := gz_displace hy
  have ef : ∀ a ∈ M, q (f a) = q a := fun a ha => gz_displace (hd a ha)
  have hf : ∀ a ∈ M, f a ∈ M := fun a ha => by
    simpa using M.mul_mem (ham (hd a ha)) ha
  have hxp := (s.period p).mpr dvd_rfl
  let z := f (x^p) * (y^p)⁻¹
  have hza : z ∈ A := by
    rw [← eq]
    unfold z
    rw [map_mul, map_inv, ef _ hxp, map_pow, map_pow, ey, mul_inv_cancel]
  have hcx := hc _ hxp
  rw [show x * x^p * x⁻¹ = x^p by group] at hcx
  have ec : Commute y (f (x^p)) := mul_inv_eq_iff_eq_mul.mp hcx.symm
  have eyz : Commute y z := ec.mul_right ((Commute.refl y).pow_right p).inv_right
  have hzx : z*x = x*z := by
    have e : Commute (y*x⁻¹) z := setLike_mul_comm hy hza
    simpa using (e.inv_left.mul_left eyz).symm.eq
  have hc' : ∀ m ∈ M, ∀ n : ℕ, x^n*m*(x^n)⁻¹ ∈ M ∧
      f (x^n*m*(x^n)⁻¹) = y^n*f m*(y^n)⁻¹ := by
    intro m h n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', pow_succ', show x*x^n*m*(x*x^n)⁻¹ = x*(x^n*m*(x^n)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  have hzc : z ∈ centralizer (M : Set P) := by
    rw [mem_centralizer_iff]
    intro m hm'
    have hh := (hc' m hm' p).2
    have eh : f ((x^p)⁻¹) = (f (x^p))⁻¹ := by
      have hone : f 1 = 1 := by simpa using hm _ M.one_mem _ M.one_mem
      apply eq_inv_of_mul_eq_one_left
      rw [← hm _ (M.inv_mem hxp) _ hxp, inv_mul_cancel, hone]
    rw [hm _ (M.mul_mem hxp hm') _ (M.inv_mem hxp), hm _ hxp _ hm', eh] at hh
    have hcom : Commute (f m) z := by
      have hcon : Commute ((f (x^p))⁻¹ * y^p) (f m) := by
        change (f (x^p))⁻¹*y^p*f m = f m*((f (x^p))⁻¹*y^p)
        calc
          _ = (f (x^p))⁻¹*(y^p*f m*(y^p)⁻¹)*y^p := by group
          _ = _ := by rw [← hh]; group
      have ez : (f (x^p))⁻¹ * y^p = z⁻¹ := by
        unfold z
        rw [(ec.pow_left p).inv_right.eq.symm, mul_inv_rev, inv_inv]
      rw [ez] at hcon
      simpa using hcon.inv_left.symm
    have hv : Commute (f m*m⁻¹) z := setLike_mul_comm (hd m hm') hza
    have h' := hv.inv_left.mul_left hcom
    simpa using h'.eq
  obtain ⟨a,ha,ea⟩ := gz_norm ham hg s z ⟨hza,hzc⟩ hzx
  have eap : f (x^p) = (a*y)^p := by
    have h := (gz_cross x y a hy ha.1 p).trans ea
    exact (mul_right_cancel h).symm
  have ea' : ∀ m ∈ M, f (x*m*x⁻¹) = a*y*f m*(a*y)⁻¹ := by
    intro m h
    have hcomm := mem_centralizer_iff.mp ha.2 _ (hf _ (s.norm _ h))
    calc
      _ = a * f (x*m*x⁻¹) * a⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
      _ = _ := by rw [hc _ h]; group
  obtain ⟨F,hF,form,fix,_⟩ := s.extend f (a*y) hm ea' eap
  refine ⟨F,hF,?_,fix⟩
  intro m h
  obtain ⟨b,hb,k,rfl⟩ := s.gen _ h
  rw [form _ hb, ← eq, map_mul, map_inv, map_mul, map_pow, map_mul, (eq _).mpr ha.1,
    one_mul, map_mul, map_pow, ef _ hb, ey, mul_inv_cancel]

section Descent

variable (A M : Subgroup P) [na : A.Normal] [IsMulCommutative A]

/-- Values outside `M` are immaterial; keeping the ambient domain avoids any transport. -/
def gzDer : Subgroup (P → P) where
  carrier := {d | (∀ m ∈ M, d m ∈ A) ∧ (∀ a ∈ A, d a = 1) ∧
    ∀ m ∈ M, ∀ n ∈ M, d (m*n) = d m * (m * d n * m⁻¹)}
  one_mem' := ⟨fun _ _ => A.one_mem,fun _ _ => rfl,by simp⟩
  mul_mem' := by
    intro d e hd he
    refine ⟨fun m hm => A.mul_mem (hd.1 m hm) (he.1 m hm),
      fun a ha => by simp [hd.2.1 a ha, he.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.mul_apply,hd.2.2 _ hm _ hn,he.2.2 _ hm _ hn]
    rw [mul_assoc (d m), ← mul_assoc _ (e m), setLike_mul_comm
      (na.conj_mem _ (hd.1 _ hn) m) (he.1 _ hm)]
    group
  inv_mem' := by
    intro d hd
    refine ⟨fun m hm => A.inv_mem (hd.1 m hm),fun a ha => by simp [hd.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.inv_apply,hd.2.2 _ hm _ hn]
    rw [setLike_mul_comm (hd.1 _ hm) (na.conj_mem _ (hd.1 _ hn) m)]
    group

def gzB : Subgroup (gzDer A M) where
  carrier := {d | ∃ a ∈ A, ∀ m ∈ M, (d : P → P) m = a*m*a⁻¹*m⁻¹}
  one_mem' := ⟨1,A.one_mem,fun _ _ => by simp⟩
  mul_mem' := by
    rintro d e ⟨a,ha,hd⟩ ⟨b,hb,he⟩
    refine ⟨a*b,A.mul_mem ha hb,fun m hm => ?_⟩
    change (d : P → P) m * (e : P → P) m = _
    rw [hd m hm, he m hm]
    have hcomm := setLike_mul_comm (na.conj_mem _ (A.inv_mem ha) m)
      (A.mul_mem hb (na.conj_mem _ (A.inv_mem hb) m))
    calc
      _ = a * ((m*a⁻¹*m⁻¹) * (b*(m*b⁻¹*m⁻¹))) := by group
      _ = _ := by rw [hcomm]; group
  inv_mem' := by
    rintro d ⟨a,ha,hd⟩
    refine ⟨a⁻¹,A.inv_mem ha,fun m hm => ?_⟩
    change ((d : P → P) m)⁻¹ = _
    rw [hd m hm, show a*m*a⁻¹*m⁻¹ = a*(m*a⁻¹*m⁻¹) by group,
      setLike_mul_comm ha (na.conj_mem _ (A.inv_mem ha) m)]
    group

theorem gzB_normal : (gzB A M).Normal := by
  refine ⟨fun d hd e => ?_⟩
  obtain ⟨a,ha,h⟩ := hd
  refine ⟨a,ha,fun m hm => ?_⟩
  change (e : P → P) m * (d : P → P) m * ((e : P → P) m)⁻¹ = _
  rw [setLike_mul_comm (e.2.1 _ hm) (d.2.1 _ hm), mul_inv_cancel_right, h _ hm]

def gzTurn (g : normalizer (M : Set P)) : gzDer A M →* gzDer A M :=
  MonoidHom.mk' (fun d =>
    ⟨fun m => MulAut.conj (g:P) ((d : P → P) (MulAut.conj (g:P)⁻¹ m)), by
      have hb : ∀ m ∈ M, MulAut.conj (g:P)⁻¹ m ∈ M := fun m hm =>
        (mem_normalizer_iff.mp ((normalizer (M : Set P)).inv_mem g.2) _).mp hm
      refine ⟨fun m hm => na.conj_mem _ (d.2.1 _ (hb m hm)) _, ?_, ?_⟩
      · intro a ha
        dsimp only
        rw [d.2.2.1 (MulAut.conj (g:P)⁻¹ a) (na.conj_mem _ ha (g:P)⁻¹), map_one]
      · intro m hm n hn
        dsimp only
        rw [map_mul, d.2.2.2 _ (hb _ hm) _ (hb _ hn)]
        simp only [MulAut.conj_apply]
        group⟩) (by
      intro d e
      apply Subtype.ext
      funext m
      exact map_mul (MulAut.conj (g:P)) _ _)

theorem gzTurn_pres (g : normalizer (M : Set P)) :
    gzB A M ≤ (gzB A M).comap (gzTurn A M g) := by
  rintro d ⟨a,ha,h⟩
  refine ⟨(g:P)*a*(g:P)⁻¹,na.conj_mem _ ha _, fun m hm => ?_⟩
  change (g:P) * (d : P → P) ((g:P)⁻¹*m*(g:P)⁻¹⁻¹) * (g:P)⁻¹ = _
  rw [inv_inv,h _ ((mem_normalizer_iff''.mp g.2 _).mp hm)]
  group

theorem gz_fixed [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hb : gzB A M ≠ ⊤) (x : normalizer (M : Set P)) :
    ∃ d : gzDer A M, d ∉ gzB A M ∧
      gzTurn A M x d / d ∈ gzB A M := by
  have : Fact p.Prime := ⟨hp⟩
  have := gzB_normal A M
  let D := gzDer A M
  let B := gzB A M
  let W := normalizer (M : Set P)
  let T : W → (D ⧸ B →* D ⧸ B) :=
    fun g => QuotientGroup.map B B (gzTurn A M g) (gzTurn_pres A M g)
  let _ : MulAction W (D ⧸ B) :=
    { smul := fun g q => T g q
      one_smul := by
        intro q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        change T 1 _ = _
        have he : gzTurn A M 1 d = d := by
          apply Subtype.ext
          funext m
          change (1:P) * (d : P → P) ((1:P)⁻¹*m*(1:P)⁻¹⁻¹) * 1⁻¹ = (d : P → P) m
          simp
        exact congrArg (QuotientGroup.mk' B) he
      mul_smul := by
        intro g h q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        suffices gzTurn A M (g*h) d = gzTurn A M g (gzTurn A M h d) from
          congrArg (QuotientGroup.mk' B) this
        apply Subtype.ext
        funext m
        change ((g:P)*h) * (d : P → P) (((g:P)*h)⁻¹*m*((g:P)*h)⁻¹⁻¹) * ((g:P)*h)⁻¹ =
          (g:P)*((h:P)*(d : P → P) ((h:P)⁻¹*((g:P)⁻¹*m*(g:P)⁻¹⁻¹)*(h:P)⁻¹⁻¹)*(h:P)⁻¹)*(g:P)⁻¹
        simp only [mul_inv_rev,inv_inv,mul_assoc] }
  have hpi : IsPGroup p (P → P) := by
    obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
    exact fun f => ⟨k,funext fun a => by rw [Pi.pow_apply, hk, Pi.one_apply]⟩
  have ht : Nontrivial (D ⧸ B) := by
    rw [← not_subsingleton_iff_nontrivial]
    exact fun h => hb (QuotientGroup.subgroup_eq_top_of_subsingleton B h)
  obtain ⟨n,hn,he⟩ := ((hpi.to_subgroup D).to_quotient B).nontrivial_iff_card.mp ht
  obtain ⟨q,hq,hne⟩ := (hP.to_subgroup W).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (D ⧸ B) (by rw [he]; exact dvd_pow_self p hn.ne') (a := 1) (fun g => map_one (T g))
  obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨d,fun h => hne ((QuotientGroup.eq_one_iff d).mpr h).symm,?_⟩
  exact QuotientGroup.eq_iff_div_mem.mp (show (↑(gzTurn A M x d) : D ⧸ B) = ↑d from hq x)

end Descent

theorem gz_down [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p) :
    gzGood A M := by
  have hb : gzB A M = ⊤ := by
    by_contra h
    have hxi : x⁻¹ ∈ normalizer (M : Set P) := by
      apply (normalizer (M : Set P)).inv_mem
      rw [mem_normalizer_iff]
      intro m
      exact ⟨s.norm m,fun hm => by simpa [mul_assoc] using s.back _ hm⟩
    obtain ⟨d,hnd,a,ha,e⟩ := gz_fixed A M hp hP h ⟨x⁻¹,hxi⟩
    let f := fun m => (d : P → P) m * m
    have hm : ∀ m ∈ M, ∀ n ∈ M, f (m*n) = f m*f n := by
      intro m hm n hn
      unfold f
      rw [d.2.2.2 _ hm _ hn]; group
    have hd : ∀ m ∈ M, f m*m⁻¹ ∈ A := fun m hm => by simpa [f] using d.2.1 _ hm
    have hi : ∀ m ∈ M, f (x*m*x⁻¹) = x*a*f m*(x*a)⁻¹ := by
      intro m hmem
      have he := e m hmem
      change (x⁻¹*(d : P → P) (x⁻¹⁻¹*m*x⁻¹⁻¹⁻¹)*x⁻¹⁻¹) / (d : P → P) m = _ at he
      simp only [inv_inv,div_eq_mul_inv] at he
      have hh := mul_inv_eq_iff_eq_mul.mp he
      have hc := setLike_mul_comm (A.mul_mem ha (na.conj_mem _ (A.inv_mem ha) m))
        (d.2.1 _ hmem)
      unfold f
      calc
        _ = x * (x⁻¹*(d : P → P) (x*m*x⁻¹)*x) * m*x⁻¹ := by group
        _ = x * ((a*(m*a⁻¹*m⁻¹)) * (d : P → P) m) * m*x⁻¹ := by rw [hh]; group
        _ = _ := by rw [hc, ← mul_assoc ((d : P → P) m) a,
          setLike_mul_comm (d.2.1 _ hmem) ha]; group
    obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham hg s f hm hd ⟨x*a,na.conj_mem _ ha _,hi⟩
    obtain ⟨b,hb,hbe⟩ := hg F hF dF (fun c hc => by rw [eF _ (ham hc)]; simp [f,d.2.2.1 c hc])
    apply hnd
    refine ⟨b,hb,fun m hm' => ?_⟩
    have hh := (eF m hm').symm.trans (hbe m (s.le hm'))
    change (d : P → P) m * m = b*m*b⁻¹ at hh
    rw [← hh, mul_inv_cancel_right]
  intro f hm hd he
  let d : gzDer A M := ⟨fun m => f m*m⁻¹,hd,fun a ha => by simp [he _ ha],
    fun m hm' n hn => by dsimp only; rw [hm _ hm' _ hn]; group⟩
  have h : d ∈ gzB A M := by rw [hb]; trivial
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,fun m hm' => mul_right_cancel (show f m*m⁻¹ = a*m*a⁻¹*m⁻¹ from e _ hm')⟩

theorem gz_descent [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A] (hg : gzGood A ⊤)
    (N : Subgroup P) (hn : A ≤ N) : gzGood A N := by
  by_contra h
  let S := {M : Subgroup P | A ≤ M ∧ ¬ gzGood A M}
  obtain ⟨M,⟨ham,hbad⟩,hmax⟩ := S.toFinite.exists_maximal ⟨N,hn,h⟩
  have hm : M ≠ ⊤ := fun he => hbad (he.symm ▸ hg)
  obtain ⟨K,x,s,hlt⟩ := gz_step hp hP hm
  apply hbad
  refine gz_down hp hP ham ?_ s
  by_contra hk
  exact hlt.not_ge (hmax (show K ∈ S from ⟨ham.trans s.le,hk⟩) s.le)

theorem gz_compare {A M : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (_ham : A ≤ M) (hg : gzGood A M) {x : P} (hx : ∀ a ∈ M, x*a*x⁻¹ ∈ M)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A) (he : ∀ a ∈ A, f a = 1) :
    ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹ := by
  let g : P → P := fun a => x⁻¹ * f (x*a*x⁻¹) * x
  have gm : ∀ a ∈ M, ∀ b ∈ M, g (a*b) = g a * g b := by
    intro a ha b hb
    unfold g
    rw [show x*(a*b)*x⁻¹ = x*a*x⁻¹*(x*b*x⁻¹) by group, hm _ (hx a ha) _ (hx b hb)]
    group
  have gd : ∀ a ∈ M, g a * a⁻¹ ∈ A := by
    intro a ha
    convert na.conj_mem' _ (hd _ (hx a ha)) x using 1
    unfold g
    group
  have hf : ∀ a ∈ M, a * (f a)⁻¹ ∈ A := by
    intro a ha
    simpa using A.inv_mem (hd a ha)
  let d := fun a => g a * (f a)⁻¹ * a
  have hd' : ∀ a ∈ M, d a*a⁻¹ ∈ A := by
    intro a ha
    simpa [d, mul_assoc] using A.mul_mem (gd a ha) (hf a ha)
  have dm : ∀ a ∈ M, ∀ b ∈ M, d (a*b) = d a * d b := by
    intro a ha b hb
    have hh : (f a)⁻¹ * a ∈ A := by
      simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
    have hk : g b * (f b)⁻¹ ∈ A := by simpa [d] using hd' b hb
    have e := setLike_mul_comm hh hk
    unfold d
    rw [gm _ ha _ hb, hm _ ha _ hb]
    calc
      _ = g a * ((g b*(f b)⁻¹) * ((f a)⁻¹*a)) * b := by group
      _ = _ := by rw [← e]; group
  have de : ∀ a ∈ A, d a = a := by
    intro a ha
    simp [d, g, he _ (na.conj_mem _ ha _), he a ha]
  obtain ⟨c,hc,hc'⟩ := hg d dm hd' de
  refine ⟨x*c, na.conj_mem _ hc _, fun a ha => ?_⟩
  have hh : (f a)⁻¹*a ∈ A := by simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
  have e := hc' a ha
  change x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a = c*a*c⁻¹ at e
  have hcomm := setLike_mul_comm (A.inv_mem hc) hh
  calc
    f (x*a*x⁻¹) = x * (x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by group
    _ = x * (c*f a * (c⁻¹ * ((f a)⁻¹*a))) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by
      rw [e, hcomm]; group
    _ = _ := by group

theorem gz_complement [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N) :
    ∃ f : P →* P, (∀ a ∈ A, f a = 1) ∧ ∀ a, f a * a⁻¹ ∈ A := by
  let S := {M : Subgroup P | A ≤ M ∧ ∃ f : P → P,
    (∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b) ∧
    (∀ a ∈ M, f a * a⁻¹ ∈ A) ∧ (∀ a ∈ A, f a = 1)}
  have hs : S.Nonempty := ⟨A,le_rfl,fun _ => 1,by simp,fun a ha => by simpa using ha,
    fun _ _ => rfl⟩
  obtain ⟨M,⟨ham,f,hm,hd,he⟩,hmax⟩ := S.toFinite.exists_maximal hs
  by_cases ht : M = ⊤
  · subst M
    exact ⟨MonoidHom.mk' f (fun a b => hm a trivial b trivial),he,fun a => hd a trivial⟩
  obtain ⟨N,x,s,hlt⟩ := gz_step hp hP ht
  have han := ham.trans s.le
  obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham (hg N han) s f hm hd
    (gz_compare ham (hg _ ham) s.norm f hm hd he)
  exact (hlt.not_ge (hmax (show N ∈ S from ⟨han,F,hF,dF,fun a ha =>
    (eF a (ham ha)).trans (he a ha)⟩) s.le)).elim

theorem gz_cyclic [Finite P] (hp : p.Prime) (_hP : IsPGroup p P)
    (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N)
    (t : P) (ht : t ∉ A) (htp : t^p ∈ A)
    (u : P) (hu : u ∈ A) (h : (u*t)^p = t^p) :
    ∃ a ∈ A, u*t = a*t*a⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let N := A ⊔ zpowers t
  let q := QuotientGroup.mk' A
  have he : ∀ x : P, q x = 1 ↔ x ∈ A := fun x => QuotientGroup.eq_one_iff x
  have ht' : orderOf (q t) = p := orderOf_eq_prime (by rw [← map_pow, he]; exact htp)
    (fun e => ht ((he _).mp e))
  have s : GzStep A N t p := by
    refine ⟨le_sup_left, (show zpowers t ≤ N from le_sup_right) (mem_zpowers t), ?_,
      fun a ha => na.conj_mem _ ha _, ?_⟩
    · intro n hn
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hn
      obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hb
      exact ⟨a,ha,k,rfl⟩
    · intro k
      rw [← he, map_pow, ← orderOf_dvd_iff_pow_eq_one, ht']
  have hc : ∀ a ∈ A, id (t*a*t⁻¹) = (u*t) * id a * (u*t)⁻¹ := by
    intro a ha
    change t*a*t⁻¹ = u*t*a*(u*t)⁻¹
    calc t*a*t⁻¹ = u*(t*a*t⁻¹)*u⁻¹ := by
            rw [setLike_mul_comm hu (na.conj_mem _ ha t), mul_inv_cancel_right]
      _ = _ := by group
  obtain ⟨f,hf,hform,hfix,hft⟩ := s.extend id (u*t) (fun _ _ _ _ => rfl) hc h.symm
  have hd : ∀ x ∈ N, f x * x⁻¹ ∈ A := by
    intro x hx
    obtain ⟨a,ha,k,rfl⟩ := s.gen _ hx
    rw [hform _ ha, ← he, map_mul, map_inv, map_mul, map_pow, map_mul, (he _).mpr hu,
      one_mul, map_mul, map_pow, id_eq, mul_inv_cancel]
  obtain ⟨a,ha,heq⟩ := hg N s.le f hf hd hfix
  exact ⟨a,ha,hft.symm.trans (heq _ s.mem)⟩

/- End of descent. -/

def Realized (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsCoatom M → ∃ x : P, gzSecond x ∧ centralizer {x} = M

def Pair (x y : P) : Prop :=
  gzSecond x ∧ gzSecond y ∧ x*y = y*x ∧ x ∉ center P ∧ ∀ n : ℕ, y*x^n ∉ center P

theorem mr_realized [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hA : IsPGroup p (MulAut P)) (hn : ¬ IsCyclic P) (hz : Nat.card (center P) = p)
    (hZF : center P ≤ frattini P) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hs : Nat.card (center (MulAut P)) ≤ p) : Realized P := by
  intro M hM
  obtain ⟨f,hf⟩ := mr_coatom_hom hP hM hz
  let F : P →* P := (center P).subtype.comp f
  have hc (x) : F x ∈ center P := (f x).property
  have hk (x) : F x = 1 ↔ x ∈ M := by rw [← hf x]; simp [F]
  obtain ⟨α,hα⟩ := mr_shift F hc (fun x =>
    (hk _).mpr (frattini_le_coatom hM (hZF (hc _))))
  have hi : α ∈ (MulAut.conj : P →* MulAut P).range := by
    by_contra hout
    refine hs.not_gt (mr_key hP hA hn hz hZF α ?_ ?_)
    · intro x
      rw [hα,inv_mul_cancel_left]
      exact hZF (hc x)
    · intro K hK hαK
      exact mr_top_of_index (MulAut P) hp.out hK (by rw [mr_inn_index hcard,hz])
        (fun h => hout (h hαK))
  obtain ⟨x,rfl⟩ := hi
  refine ⟨x,fun y => ⟨F y,hc y,hα y⟩,?_⟩
  ext g
  have h := hα g
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h
  rw [mem_centralizer_singleton_iff, ← hk, h, mul_right_cancel_iff, left_eq_mul]

theorem mr_pair [Finite P] (hn : ¬ IsCyclic P) (hr : Realized P)
    (hΦ : ¬ frattini P ≤ center P) : ∃ x y : P, Pair x y := by
  have hct : centralizer (frattini P : Set P) ≠ ⊤ :=
    fun h => hΦ (centralizer_eq_top_iff_subset.mp h)
  obtain ⟨M,hM,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hct
  obtain ⟨b,hb⟩ : ∃ b, b ∉ M := by
    by_contra! h
    exact hM.1 (eq_top_iff.mpr fun a _ => h a)
  have hproper : zpowers b ≠ ⊤ := fun h => hn
    (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b,h⟩)
  obtain ⟨N,hN,hbN⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  obtain ⟨x,hx,hcx⟩ := hr N hN
  obtain ⟨y,hy,hcy⟩ := hr M hM
  have hxc : x ∈ centralizer (frattini P : Set P) := by
    apply mem_centralizer_iff.mpr
    intro u hu
    exact mem_centralizer_singleton_iff.mp (hcx.ge (frattini_le_coatom hN hu))
  refine ⟨x,y,hx,hy,mem_centralizer_singleton_iff.mp (hcy.ge (hle hxc)),?_,?_⟩
  · intro h
    exact hN.1 (hcx.symm.trans (eq_top_iff.mpr fun g _ =>
      mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h g)))
  · intro n h
    have hbx : Commute b x := mem_centralizer_singleton_iff.mp (hcx.ge (hbN (mem_zpowers b)))
    apply hb
    rw [← hcy,mem_centralizer_singleton_iff]
    apply mul_right_cancel (b := x ^ n)
    rw [mul_assoc,mem_center_iff.mp h, mul_assoc, ← (hbx.pow_right n).eq, mul_assoc]

theorem mr_rigid [Finite P] [hp : Fact p.Prime]
    (hz : Nat.card (center P) = p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hs : Nat.card (center (MulAut P)) ≤ p) {x y : P} (hxy : Pair x y)
    {A : Subgroup P} (hx : x ∈ A) (hy : y ∈ A) (ha : centralizer (A : Set P) ≤ A) :
    gzGood A ⊤ := by
  intro f hf hd hfix
  let F : P →* P := MonoidHom.mk' f (fun a b => hf a trivial b trivial)
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro g hg
    have he : f g = 1 := hg
    have h := hd g trivial
    rw [he,one_mul,inv_mem_iff] at h
    exact (hfix g h).symm.trans he
  let α : MulAut P := MulEquiv.ofBijective F ⟨hinj,Finite.surjective_of_injective hinj⟩
  by_cases hi : α ∈ (MulAut.conj : P →* MulAut P).range
  · obtain ⟨a,he⟩ := hi
    have e (g : P) : a*g*a⁻¹ = f g := DFunLike.congr_fun he g
    exact ⟨a,ha (mem_centralizer_iff.mpr fun g hg =>
      (mul_inv_eq_iff_eq_mul.mp ((e g).trans (hfix _ hg))).symm),fun g _ => (e g).symm⟩
  have cent (u : P) (hu : u ∈ A) (hc : gzSecond u) : MulAut.conj u ∈ center (MulAut P) := by
    have htop : centralizer {MulAut.conj u} = ⊤ := by
      refine mr_top_of_index _ hp.out (H := (MulAut.conj : P →* MulAut P).range) ?_
        ((mr_inn_index hcard).trans hz) (fun h => hi (h ?_))
      · rintro _ ⟨g,rfl⟩
        obtain ⟨z,hz',he⟩ := hc g
        have hz1 : MulAut.conj z = 1 := MonoidHom.mem_ker.mp (mr_ker_conj.ge hz')
        have e := congrArg MulAut.conj he
        rw [MulAut.conj_apply,map_mul,map_mul,map_inv,map_mul,hz1,mul_one,
          mul_inv_eq_iff_eq_mul] at e
        exact mem_centralizer_singleton_iff.mpr e.symm
      · rw [mem_centralizer_singleton_iff]
        apply MulEquiv.ext
        intro g
        have hu' : α u = u := hfix u hu
        rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,
          map_mul,map_mul,map_inv,hu']
    exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (htop.ge (mem_top _))
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have ho : orderOf (MulAut.conj x) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact MonoidHom.mem_ker.mp (mr_ker_conj.ge (hxx.central hz)))
    (fun h => hxz (mr_ker_conj.le (MonoidHom.mem_ker.mpr h)))
  have he : zpowers (MulAut.conj x) = center (MulAut P) :=
    eq_of_le_of_card_ge (zpowers_le.mpr (cent x hx hxx)) (by rw [Nat.card_zpowers,ho]; exact hs)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (he.ge ((center (MulAut P)).inv_mem (cent y hy hyy)))
  have hn' : MulAut.conj x ^ n = (MulAut.conj y)⁻¹ := hn
  apply (hind n).elim
  rw [← mr_ker_conj,MonoidHom.mem_ker,map_mul,map_pow,hn',mul_inv_cancel]

theorem mr_norm_contra [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hz : Nat.card (center P) = p) (hr : Realized P) {x y : P} (hxy : Pair x y)
    {A : Subgroup P} [A.Normal] [IsMulCommutative A] (hza : center P ≤ A)
    (hx : x ∈ A) (hy : y ∈ A) (hg : gzGood A ⊤) : False := by
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have good := gz_descent hp.out hP A hg
  obtain ⟨f,hf,hd⟩ := gz_complement hp.out hP A good
  have hproper : f.range ≠ ⊤ := by
    intro he
    have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp he)
    exact hxz ((hi ((hf x hx).trans (map_one f).symm)) ▸ (center P).one_mem)
  obtain ⟨M,hm,hmf⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left hproper
  obtain ⟨t,ht,htM⟩ := hr M hm
  have hta : t ∉ A := by
    intro ha
    have ham : A ≤ M := fun u hu => htM.le (mem_centralizer_singleton_iff.mpr
      (setLike_mul_comm hu ha))
    apply hm.1
    refine eq_top_iff.mpr fun g _ => ?_
    exact M.inv_mem_iff.mp ((M.mul_mem_cancel_left (hmf ⟨g,rfl⟩)).mp (ham (hd g)))
  -- Cyclic rigidity implies that the norm kernel consists of commutators
  -- with t. Since t belongs to the second centre, these are central.
  let N : A →* P := MonoidHom.mk' (fun u => (u.val*t)^p * (t^p)⁻¹) (by
    intro u v
    change ((u:P)*v*t)^p*(t^p)⁻¹ = ((u:P)*t)^p*(t^p)⁻¹ * (((v:P)*t)^p*(t^p)⁻¹)
    have he := gz_cross (A := A) t ((v:P)*t) u (by simp) u.2 p
    rw [mul_assoc (u:P), ← he]; group)
  have ker (u : A) (hu : N u = 1) : u.val ∈ center P := by
    have e : (u.val*t)^p = t^p := mul_inv_eq_one.mp hu
    obtain ⟨b,_,hb⟩ := gz_cyclic hp.out hP A good t hta (hza (ht.central hz)) u u.property e
    obtain ⟨v,hv,ev⟩ := ht b
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at ev
    have hv' : u.val = v⁻¹ := by
      apply mul_right_cancel (b := t)
      rw [hb]
      calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [mem_center_iff.mp hv b]; group
        _ = v⁻¹*t := by rw [← ev]; group
    rw [hv']
    exact (center P).inv_mem hv
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have nx : N a ∈ center P := (center P).mul_mem ((hxx.mul ht).central hz)
    ((center P).inv_mem (ht.central hz))
  have ny : N b ∈ center P := (center P).mul_mem ((hyy.mul ht).central hz)
    ((center P).inv_mem (ht.central hz))
  have hne : (⟨N a,nx⟩ : center P) ≠ 1 :=
    fun h => hxz (ker a (congrArg Subtype.val h))
  obtain ⟨n,hn⟩ := mem_powers_of_prime_card
    (g' := (⟨(N b)⁻¹,(center P).inv_mem ny⟩ : center P)) hz hne
  have hn' : N a ^ n = (N b)⁻¹ := congrArg Subtype.val hn
  exact hind n (ker (b*a^n) (by rw [map_mul,map_pow,hn',mul_inv_cancel]))

end MullerR1

theorem muller_r1 [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hz : Nat.card (center P) ≤ p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hfix : IsEmpty (MulAut P ≃* P)) : p < Nat.card (center (MulAut P)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP, hA, hn, hr⟩ := hE
  have hncyc : ¬ IsCyclic P := fun h => hn IsCyclic.isMulCommutative
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hncyc isCyclic_of_subsingleton
  have hZnt : Nontrivial (center P) := hP.center_nontrivial
  have hZ : Nat.card (center P) = p := by
    obtain ⟨k, hk⟩ := (hP.to_subgroup (center P)).exists_card_eq
    have h1 : 1 < Nat.card (center P) := Finite.one_lt_card
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [hk, pow_zero] at h1
        exact absurd h1 (lt_irrefl 1)
      · rw [hk, pow_one]
    · exfalso
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos h
      have : p < p ^ 2 := by
        rw [sq]; exact lt_mul_left hp.pos hp.one_lt
      omega
  have hZF : center P ≤ frattini P := by
    intro z hzc
    apply hS z hzc
    have := pow_card_eq_one' (x := (⟨z, hzc⟩ : center P))
    rw [hZ] at this
    exact congrArg Subtype.val this
  by_contra! hs
  by_cases hΦ : frattini P ≤ center P
  · exact hfix.false (MullerR1.extraspecial_aut_pgroup hP hA hn hZ hΦ hr hcard).some
  have hreal := MullerR1.mr_realized hP hA hncyc hZ hZF hcard hs
  obtain ⟨x,y,hxy⟩ := MullerR1.mr_pair hncyc hreal hΦ
  obtain ⟨A,hza,hx,hy,na,ca,ha⟩ :=
    MullerR1.gz_maximal hp hP x y hxy.1 hxy.2.1 hxy.2.2.1
  have hg := MullerR1.mr_rigid hZ hcard hs hxy hx hy ha
  exact MullerR1.mr_norm_contra hP hZ hreal hxy hza hx hy hg

end MullerR1

end PG

end MO27861Skel
