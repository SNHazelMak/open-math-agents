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

/-! ## `muller_r1` (attempt 1)

The target `muller_r1` is proved below from exactly two sorried helper lemmas, each a classical
statement about one finite `p`-group:

* `MullerR1.muller_nonextraspecial` (Müller 1979; direct proof: Singh–Garg, Arch. Math. 119
  (2022) 563–567): a nonabelian finite `p`-group `P` with `Φ(P) ≰ Z(P)` (so `P` is neither
  elementary abelian nor extraspecial) has a non-inner automorphism acting trivially on
  `P/Φ(P)`, i.e. `Aut^Φ(P) ≠ Inn(P)`.
  Informal proof: Singh–Garg / Müller show `Aut^Φ(P)/Inn(P)` is a nontrivial normal
  `p`-subgroup of `Out(P)` unless `P` is elementary abelian or extraspecial; extraspecial groups
  satisfy `Φ(P) = Z(P)`, so `Φ(P) ≰ Z(P)` rules them out, and nonabelian rules out elementary
  abelian.
* `MullerR1.extraspecial_aut_pgroup`: a nonabelian finite `p`-group with `|Z(P)| = p`,
  `Φ(P) ≤ Z(P)` and `Aut P` a `p`-group satisfies `Aut P ≅ P`.
  Informal proof: `Φ(P) ≤ Z(P)` of order `p` and `Φ(P) ≠ 1` (else `P` elementary abelian), so
  `Φ(P) = Z(P) = P'` has order `p`: `P` is extraspecial of order `p^{1+2n}`. By Winter (1972),
  `Out(P)` maps onto `Aut(Z(P)) ≅ C_{p-1}` and contains `Sp(2n,p)`-type sections for `p` odd,
  and equals `O^±(2n,2)` for `p = 2`; it is a `p`-group only for `P ≅ D₈` (`O⁺(2,2) ≅ C₂`;
  `Q₈` has `Out ≅ S₃`). And `Aut(D₈) ≅ D₈`.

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

/-- **[sorried helper, Müller's theorem]** see the comment at the top of the section. -/
theorem muller_nonextraspecial [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hΦ : ¬ frattini P ≤ center P) :
    ∃ α : MulAut P, α ∉ (MulAut.conj : P →* MulAut P).range ∧
      ∀ x, x⁻¹ * α x ∈ frattini P := by
  sorry

/-- **[sorried helper, extraspecial case]** see the comment at the top of the section. -/
theorem extraspecial_aut_pgroup [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hA : IsPGroup p (MulAut P)) (hn : ¬ IsMulCommutative P) (hz : Nat.card (center P) = p)
    (hΦ : frattini P ≤ center P) : Nonempty (MulAut P ≃* P) := by
  sorry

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

end MullerR1

theorem muller_r1 [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hz : Nat.card (center P) ≤ p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hfix : IsEmpty (MulAut P ≃* P)) : p < Nat.card (center (MulAut P)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP, hA, hn, -⟩ := hE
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
  have hmain : ∃ α : MulAut P, α ∉ (MulAut.conj : P →* MulAut P).range ∧
      ∀ x, x⁻¹ * α x ∈ frattini P := by
    by_cases hΦ : frattini P ≤ center P
    · exact (hfix.false (MullerR1.extraspecial_aut_pgroup hp hP hA hn hZ hΦ).some).elim
    · exact MullerR1.muller_nonextraspecial hp hP hn hΦ
  obtain ⟨α, hαinn, hα⟩ := hmain
  refine MullerR1.mr_key hP hA hncyc hZ hZF α hα fun K hK hαK => ?_
  exact MullerR1.mr_top_of_index (MulAut P) hp hK (by rw [MullerR1.mr_inn_index hcard, hZ])
    (fun h => hαinn (h hαK))

end MullerR1

end PG

end MO27861Skel
