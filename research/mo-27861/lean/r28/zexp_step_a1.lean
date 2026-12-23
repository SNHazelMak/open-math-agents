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

namespace ZExpStep

variable {G H : Type} [Group G] [Group H]
variable {p : ℕ} [hp : Fact p.Prime] [Finite G]

theorem primeQuotient [Nontrivial G] (hg : IsPGroup p G) (hh : Nat.card H = p) :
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

omit [Finite G] in
theorem autPow (a : MulAut G) {x z : G} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']

omit hp [Finite G] in
theorem shear (f : G →* G) (h : ∀ x, f x ∈ center G) (hk : ∀ x, f (f x) = 1)
    (ht : ∀ x, f x ^ p = 1) :
    ∃ a : MulAut G, a ^ p = 1 ∧ ∀ x, a x = x * f x := by
  let a : MulAut G :=
    { toFun := fun x => x * f x
      invFun := fun x => x / f x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y,
          mul_assoc] }
  refine ⟨a, MulEquiv.ext fun x => ?_, fun _ => rfl⟩
  have hz : a (f x) = f x := by change f x * f (f x) = _; rw [hk, mul_one]
  rw [autPow a (x := x) rfl hz, ht, mul_one, MulAut.one_apply]

lemma fixesLine (hA : IsPGroup p (MulAut G)) (a : MulAut G) (D : Subgroup G)
    (hd : Nat.card D = p) (hs : D.map a.toMonoidHom = D) (z : D) : a z = z := by
  let b : MulAut D := (a.subgroupMap D).trans (MulEquiv.subgroupCongr hs)
  have act (n : ℕ) (x : D) : ((b ^ n) x : G) = (a ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ih]
      rfl
  obtain ⟨k, hk⟩ := hA a
  have hb : b ^ p ^ k = 1 := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rw [act, hk]
    rfl
  have : IsCyclic D := isCyclic_of_prime_card hd
  have cop : p.Coprime (Nat.card (MulAut D)) := by
    rw [IsCyclic.card_mulAut, hd, Nat.totient_prime hp.out,
      Nat.coprime_self_sub_right hp.out.one_lt.le]
    exact Nat.coprime_one_right p
  have he : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (cop.pow_left k) (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_natCard b))
  exact congrArg Subtype.val (DFunLike.congr_fun he z)

/-- Commuting with a shift from a surjection `G / ⟨z⟩ → ⟨z⟩` forces `a` to preserve `⟨z⟩`. -/
lemma fixesTorsion (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G))
    (hn : ¬ IsCyclic G) (a : MulAut G) (ha : a ∈ center (MulAut G))
    {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) : a z = z := by
  by_cases hz1 : z = 1
  · rw [hz1, map_one]
  let D := zpowers z
  have hd : Nat.card D = p := (Nat.card_zpowers z).trans (orderOf_eq_prime hz hz1)
  have hdc : D ≤ center G := zpowers_le.mpr hc
  have : D.Normal := by
    constructor
    intro y hy w
    rw [mem_center_iff.mp (hdc hy) w, mul_assoc, mul_inv_cancel, mul_one]
    exact hy
  have : Nontrivial (G ⧸ D) := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨z, QuotientGroup.subgroup_eq_top_of_subsingleton D h⟩)
  obtain ⟨u, hu⟩ := primeQuotient (hG.to_quotient D) hd
  let v := u.comp (QuotientGroup.mk' D)
  let f := D.subtype.comp v
  have fmem (x : G) : f x ∈ D := (v x).property
  have fk (x : G) : f (f x) = 1 := by
    have hx : QuotientGroup.mk' D (f x) = 1 := (QuotientGroup.eq_one_iff _).mpr (fmem x)
    change D.subtype (u (QuotientGroup.mk' D (f x))) = 1
    rw [hx, map_one, map_one]
  obtain ⟨b, _, hbx⟩ := shear f (fun x => hdc (fmem x)) fk
    (p := p) (fun x => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (fmem x)).trans (orderOf_dvd_of_pow_eq_one hz)))
  have hs : D.map a.toMonoidHom ≤ D := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := (hu.comp (QuotientGroup.mk'_surjective D)) ⟨y, hy⟩
    have hx' : f x = y := congrArg Subtype.val hx
    have eq := DFunLike.congr_fun (mem_center_iff.mp ha b).symm x
    simp only [MulAut.mul_apply, hbx, map_mul, mul_right_inj, hx'] at eq
    change a y ∈ D
    rw [eq]
    exact fmem _
  exact fixesLine hA a D hd
    (eq_of_le_of_card_ge hs (Nat.card_congr (a.subgroupMap D).toEquiv).le) ⟨z, mem_zpowers _⟩

omit hp [Finite G] in
lemma displacement (a : MulAut G) (ha : a ∈ center (MulAut G)) (x : G) :
    x⁻¹ * a x ∈ center G := by
  have ce : MulAut.conj (a x) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    obtain ⟨w, rfl⟩ := a.surjective y
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun (mem_center_iff.mp ha (MulAut.conj x)).symm w
  have one : MulAut.conj (x⁻¹ * a x) = 1 := by rw [map_mul, map_inv, ce, inv_mul_cancel]
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show (x⁻¹ * a x) * y * (x⁻¹ * a x)⁻¹ = y from
      DFunLike.congr_fun one y)).symm

omit hp [Finite G] in
lemma displacementPow (a : MulAut G) (ha : a ∈ center (MulAut G)) (x : G) (k : ℕ) :
    a (x ^ k) = x ^ k * (x⁻¹ * a x) ^ k := by
  have h : Commute x (x⁻¹ * a x) := mem_center_iff.mp (displacement a ha x) x
  rw [map_pow, ← h.mul_pow, mul_inv_cancel_left]

omit hp [Finite G] in
/-- Raising `a` to the `p`th power lowers the displacement exponent by one
step: on `x ^ (p ^ n)` the displacement already has order dividing `p`. -/
lemma fixesPow (n : ℕ) (a : MulAut G) (ha : a ∈ center (MulAut G))
    (hf : ∀ z ∈ center G, z ^ p = 1 → a z = z) (x : G)
    (hx : (x⁻¹ * a x) ^ p ^ n = 1) : (a ^ p ^ n) x = x := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, pow_one, inv_mul_eq_one] at hx
    rw [pow_zero, pow_one, ← hx]
  | succ n ih =>
    rw [pow_succ, pow_mul] at hx
    have hd := hf _ ((center G).pow_mem (displacement a ha x) (p ^ n)) hx
    have he := autPow a (displacementPow a ha x (p ^ n)) hd p
    rw [hx, mul_one] at he
    have hap := (center (MulAut G)).pow_mem ha p
    rw [pow_succ', pow_mul]
    apply ih (a ^ p) hap
    · intro z hz hzp
      have hz' : a z = z * 1 := by rw [hf z hz hzp, mul_one]
      simpa using autPow a hz' (map_one a) p
    · rw [displacementPow _ hap x (p ^ n), mul_eq_left] at he
      exact he

lemma bound (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G)) (hn : ¬ IsCyclic G)
    (n : ℕ) (h : ∀ a ∈ center (MulAut G), ∀ x : G, (x⁻¹ * a x) ^ p ^ n = 1) :
    zExp (MulAut G) ≤ p ^ n := by
  apply Nat.le_of_dvd (pow_pos hp.out.pos n)
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro a
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  exact fixesPow n a.val a.property
    (fun _ => fixesTorsion hG hA hn a.val a.property) x (h a.val a.property x)

end ZExpStep

variable {p : ℕ} {P : Type} [Group P]

theorem zexp_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) :
    zExp (MulAut P) ≤ zExp P ∧ (IsMulCommutative P → zExp (MulAut P) < zExp P) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, he⟩ := isPGroup_iff_exponent_eq_pow.mp (hP.to_subgroup (center P))
  have kill (x : P) (hx : x ∈ center P) : x ^ p ^ n = 1 := by
    rw [← he]
    exact Subgroup.pow_exponent_eq_one hx
  change zExp P = p ^ n at he
  rw [he]
  constructor
  · exact ZExpStep.bound hP hA hn n fun a ha x => kill _ (ZExpStep.displacement a ha x)
  intro hc
  have : Nontrivial P := Nontrivial.of_not_isCyclic hn
  have : Nontrivial (center P) := hP.center_nontrivial
  have hne : n ≠ 0 := by
    intro h
    have hlt : 1 < zExp P := Monoid.one_lt_exponent
    rw [he, h, pow_zero] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine lt_of_le_of_lt (ZExpStep.bound hP hA hn m ?_) (Nat.pow_lt_pow_succ hp.one_lt)
  intro a ha x
  -- In the abelian case every `x ^ (p ^ m)` is central and killed by `p`.
  have hx : x ∈ center P := (center_eq_top_iff.mpr hc).symm ▸ mem_top x
  have hpw := kill x hx
  rw [pow_succ, pow_mul] at hpw
  have hf := ZExpStep.fixesTorsion hP hA hn a ha ((center P).pow_mem hx (p ^ m)) hpw
  rw [ZExpStep.displacementPow a ha x (p ^ m), mul_eq_left] at hf
  exact hf

end PG
end MO27861Skel
