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

/- Gaschütz for prime centre. A maximal normal abelian subgroup A is self-centralizing.
If all p-automorphisms are inner, every automorphism acting trivially on A and P/A
is induced by A (`gzGood`). The cyclic norm count and a fixed-point argument descend
this property to all intermediate subgroups. Lifting the trivial map on A back up gives
a complement. A central character nontrivial on A is then conjugation by some t outside A.
Applying rigidity over ⟨A,t⟩ contradicts the power map on the second centre. -/
section GaschutzOrder
variable {p : ℕ} {P : Type} [Group P]

theorem conj_range_normal : (MulAut.conj : P →* MulAut P).range.Normal := by
  refine ⟨fun n hn φ => ?_⟩
  obtain ⟨g, rfl⟩ := hn
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem conj_ker_eq_center : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := congrArg (fun φ : MulAut P => φ x) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h x]; group

theorem card_inn_mul_center [Finite P] :
    Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) = Nat.card P := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MonoidHom.ker (MulAut.conj : P →* MulAut P))
  have h2 : Nat.card (P ⧸ MonoidHom.ker (MulAut.conj : P →* MulAut P)) =
      Nat.card (MulAut.conj : P →* MulAut P).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have h3 : Nat.card (MonoidHom.ker (MulAut.conj : P →* MulAut P)) = Nat.card (center P) := by
    rw [conj_ker_eq_center]
  rw [h1, h2, h3]

/-- Any `p`-subgroup of `Aut P` not contained in `Inn P` forces `p * |Inn P| ≤ |Aut P|`. -/
theorem p_mul_inn_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H : Subgroup (MulAut P))
    (hH : IsPGroup p H) (hn : ¬ H ≤ (MulAut.conj : P →* MulAut P).range) :
    p * Nat.card (MulAut.conj : P →* MulAut P).range ≤ Nat.card (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (MulAut.conj : P →* MulAut P).range
  have : I.Normal := conj_range_normal
  have hI : IsPGroup p I :=
    hP.of_surjective (MulAut.conj : P →* MulAut P).rangeRestrict
      (MulAut.conj : P →* MulAut P).rangeRestrict_surjective
  have hS : IsPGroup p (I ⊔ H : Subgroup (MulAut P)) := hI.to_sup_of_normal_left hH
  obtain ⟨n, hn'⟩ := hI.exists_card_eq
  obtain ⟨m, hm⟩ := hS.exists_card_eq
  have hle : I ≤ I ⊔ H := le_sup_left
  have hdvd : Nat.card I ∣ Nat.card (I ⊔ H : Subgroup (MulAut P)) := Subgroup.card_dvd_of_le hle
  have hne : Nat.card I ≠ Nat.card (I ⊔ H : Subgroup (MulAut P)) := by
    intro he
    apply hn
    have := Subgroup.eq_of_le_of_card_ge hle he.ge
    rw [this]; exact le_sup_right
  rw [hn', hm] at hdvd hne
  have hnm : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hnm' : n < m := lt_of_le_of_ne hnm (fun h => hne (h ▸ rfl))
  calc p * Nat.card I = p ^ (n + 1) := by rw [hn', pow_succ, mul_comm]
    _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hnm'
    _ = Nat.card (I ⊔ H : Subgroup (MulAut P)) := hm.symm
    _ ≤ Nat.card (MulAut P) := Subgroup.card_le_card_group _

theorem gz_center_card [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card (center P) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hn ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  have hc : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨k, hk⟩ := (hP.to_subgroup (center P)).exists_card_eq
  have h1 : 1 < Nat.card (center P) := Finite.one_lt_card_iff_nontrivial.mpr hc
  rw [hk] at h1 hz ⊢
  have hk0 : k ≠ 0 := by rintro rfl; simp at h1
  apply le_antisymm hz
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)

/-- A central endomorphism of `P` kills the centre (else `P = Z(P) × ker f` would have a larger
centre, or be abelian). -/
theorem gz_central_sq [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P) :
    ∀ x, f (f x) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ := gz_center_card hp hP hn hz
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hZK : center P ⊓ f.ker = ⊥ := by
    have hle : center P ⊓ f.ker ≤ center P := inf_le_left
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hZ, Nat.dvd_prime hp] at hdvd
    rcases hdvd with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · exfalso
      have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [h, hZ])
      have hm : f x0 ∈ center P ⊓ f.ker := by rw [heq]; exact hf x0
      exact hx0 hm.2
  have hinj : ∀ a ∈ center P, f a = 1 → a = 1 := fun a ha h1 => by
    have hm : a ∈ center P ⊓ f.ker := ⟨ha, h1⟩
    rw [hZK] at hm
    exact hm
  let g : center P → center P := fun a => ⟨f a, hf a⟩
  have ginj : Function.Injective g := by
    intro a b hab
    have hab' : f a = f b := congrArg Subtype.val hab
    apply Subtype.ext
    have hm : (a : P) * (b : P)⁻¹ ∈ center P := (center P).mul_mem a.2 ((center P).inv_mem b.2)
    have := hinj _ hm (by rw [map_mul, map_inv, hab', mul_inv_cancel])
    exact mul_inv_eq_one.mp this
  have gsurj := Finite.injective_iff_surjective.mp ginj
  have hKc : ∀ k ∈ f.ker, (∀ k' ∈ f.ker, k * k' = k' * k) → k = 1 := by
    intro k hk hcomm
    have hkZ : k ∈ center P := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨⟨z, hz⟩, hgz⟩ := gsurj ⟨f x, hf x⟩
      have hfz : f z = f x := congrArg Subtype.val hgz
      have hk' : x * z⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hfz, mul_inv_cancel]
      have h1 := hcomm _ hk'
      have h2 : k * z = z * k := (Subgroup.mem_center_iff.mp hz k)
      calc x * k = (x * z⁻¹) * (z * k) := by group
        _ = (x * z⁻¹) * (k * z) := by rw [h2]
        _ = (k * (x * z⁻¹)) * z := by rw [← mul_assoc, ← h1]
        _ = k * x := by group
    exact hinj k hkZ hk
  have hKbot : f.ker = ⊥ := by
    by_contra hK
    have : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot _).mpr hK
    have hpk : IsPGroup p f.ker := hP.to_subgroup f.ker
    have : Nontrivial (center f.ker) := hpk.center_nontrivial
    obtain ⟨⟨k, hk⟩, hk1⟩ := exists_ne (1 : center f.ker)
    apply hk1
    have hk2 := hKc k k.2 (fun k' hk' =>
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨k', hk'⟩)).symm)
    exact Subtype.ext (Subtype.ext hk2)
  apply hn
  have finj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hKbot
  refine ⟨⟨fun a b => finj ?_⟩⟩
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hf b) (f a)

/-- The central automorphism `x ↦ x * f x` (copied from `NilReduction.autPow`/`shear`). -/
theorem gz_autPow (a : MulAut P) {x z : P} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']

theorem gz_shear (f : P →* P) (h : ∀ x, f x ∈ center P) (hk : ∀ x, f (f x) = 1)
    (ht : ∀ x, f x ^ p = 1) :
    ∃ a : MulAut P, a ^ p = 1 ∧ ∀ x, a x = x * f x := by
  let a : MulAut P :=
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
  rw [gz_autPow a (x := x) rfl hz, ht, mul_one, MulAut.one_apply]

/-- Central case: a central endomorphism that is not a commutator map yields a noninner
automorphism of order dividing `p`. -/
theorem gz_central_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P)
    (hnc : ¬ ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  have hZ := gz_center_card hp hP hn hz
  have ht : ∀ x, f x ^ p = 1 := by
    intro x
    have h1 : (⟨f x, hf x⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
    rw [hZ] at h1
    exact congrArg Subtype.val h1
  obtain ⟨a, hap, ha⟩ := gz_shear f hf (gz_central_sq hp hP hn hz f hf) ht
  refine ⟨Subgroup.zpowers a, IsPGroup.of_card_dvd_pow (n := 1) ?_, ?_⟩
  · rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hap
  · intro hle
    obtain ⟨c, hc⟩ := hle (Subgroup.mem_zpowers a)
    apply hnc
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun φ : MulAut P => φ x) hc
    simp only [MulAut.conj_apply] at this
    rw [this, ha x]; group

/-- A central conjugation, written with the central displacement on the right. -/
def gzSecond (x : P) : Prop := ∀ y : P, ∃ z ∈ center P, MulAut.conj x y = y * z

/-- For a commuting pair in the second centre, find an overgroup and a central
conjugation outside it on whose coset the power map detects noncentral elements. -/
def gzProbe (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ x y : P, gzSecond x → gzSecond y → x * y = y * x →
    ∃ (A : Subgroup P) (t : P), center P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ gzSecond t ∧ t ∉ A ∧
      ∀ u ∈ A, (u * t) ^ p = t ^ p → u ∈ center P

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
  rw [← conj_ker_eq_center, MonoidHom.mem_ker, map_pow]
  apply MulEquiv.ext
  intro a
  obtain ⟨z, hz', ez⟩ := hx a
  rw [gz_autPow _ ez (gz_fix hz' x), gz_cpow hz hz', mul_one, MulAut.one_apply]

theorem gz_collect {t : P} (ht : gzSecond t) (x : P) :
    ∃ z ∈ center P, MulAut.conj t x = x*z ∧
      ∀ n : ℕ, (x*t)^n = x^n * z^(n.choose 2) * t^n := by
  obtain ⟨z, hz, e⟩ := ht x
  refine ⟨z, hz, e, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hconj := gz_autPow _ e (gz_fix hz t) n
    rw [← map_pow, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hconj
    have hc : Commute x z := mem_center_iff.mp hz x
    have hchoose : (n+1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]
    rw [pow_succ, ih, ← mul_assoc, mul_assoc _ (t^n) x, hconj, ← mul_assoc,
      ← mul_assoc, mul_assoc (x^n) _ x, ← (hc.pow_right (n.choose 2)).eq,
      hchoose, pow_add, pow_succ x, pow_succ t]
    group

/-- For odd primes the power map on the second centre is a homomorphism with
kernel the centre. Two successive probes give too many independent elements. -/
theorem gz_odd [Finite P] (hp : p.Prime) (h2 : p ≠ 2) (hz : Nat.card (center P) = p)
    (h : gzProbe p P) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have he : ∀ (x t : P), gzSecond t → (x*t)^p = x^p * t^p := by
    intro x t ht
    obtain ⟨z, hz', _, e⟩ := gz_collect ht x
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) (by have := hp.two_le; omega)
    rw [e, hk, pow_mul, gz_cpow hz hz', one_pow, mul_one]
  have hall : ∀ x : P, gzSecond x → x ^ p = 1 → x ∈ center P := by
    intro x hx hxp
    obtain ⟨A, t, _, ha, _, ht, _, H⟩ := h x x hx hx rfl
    exact H x ha (by rw [he _ _ ht, hxp, one_mul])
  obtain ⟨B, x, hb, _, _, hx, hxB, _⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨A, t, ha, hxA, _, ht, htA, _⟩ := h x x hx hx rfl
  have hn : (⟨x^p, hx.central hz⟩ : center P) ≠ 1 :=
    fun e => hxB (hb (hall x hx (congrArg Subtype.val e)))
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card (g' :=
    (⟨(t^p)⁻¹, (center P).inv_mem (ht.central hz)⟩ : center P)) hz hn
  have hk' : (x^p)^k = (t^p)⁻¹ := congrArg Subtype.val hk
  have hc := hall _ ((hx.pow k).mul ht) (by rw [he _ _ ht, pow_right_comm, hk', inv_mul_cancel])
  exact htA ((A.mul_mem_cancel_left (A.pow_mem hxA k)).mp (ha hc))

/-- A probe must commute with every element of order four in its subgroup's
second-centre part. Probing such a commuting pair rules out order four altogether. -/
theorem gz_two [Finite P] (hz : Nat.card (center P) = 2) (h : gzProbe 2 P) : False := by
  have hu : ∀ a ∈ center P, ∀ b ∈ center P, a ≠ 1 → b ≠ 1 → a = b := by
    intro a ha b hb ha' hb'
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card (g' := (⟨b,hb⟩ : center P)) hz
      (show (⟨a,ha⟩ : center P) ≠ 1 from fun e => ha' (congrArg Subtype.val e))
    have e : a ^ n = b := congrArg Subtype.val hn
    rw [← Nat.mod_add_div n 2, pow_add, pow_mul, gz_cpow hz ha, one_pow, mul_one] at e
    have hn2 := Nat.mod_lt n (by decide : 0 < 2)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0|h1
    · rw [h0, pow_zero] at e; exact (hb' e.symm).elim
    · rwa [h1, pow_one] at e
  have hc : ∀ x t : P, gzSecond x → gzSecond t → x ^ 2 ≠ 1 →
      ((x*t)^2 = t^2 → x ∈ center P) → Commute x t := by
    intro x t hx ht hn hs
    obtain ⟨z, he, ez, e⟩ := gz_collect ht x
    by_cases hh : z = 1
    · rw [hh, mul_one, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ez
      exact ez.symm
    · have eq := hu _ (hx.central hz) _ he hn hh
      have hxz := hs (by rw [e, show Nat.choose 2 2 = 1 by decide, pow_one, eq, ← sq,
        gz_cpow hz he, one_mul])
      exact (mem_center_iff.mp hxz t).symm
  have hall : ∀ x : P, gzSecond x → x^2 = 1 := by
    intro x hx
    by_contra hn
    obtain ⟨A,t,hza,ha,_,ht,htA,hs⟩ := h x x hx hx rfl
    have ht' := hc x t hx ht hn (hs x ha)
    obtain ⟨B,u,hb,hxB,htB,hu',_,hs'⟩ := h x t hx ht ht'.eq
    have hxu := hc x u hx hu' hn (hs' x hxB)
    have hxt := B.mul_mem hxB htB
    by_cases he : t^2 = 1
    · have hne : (x*t)^2 ≠ 1 := by rwa [ht'.mul_pow, he, mul_one]
      have heq := hc _ _ (hx.mul ht) hu' hne (hs' _ hxt)
      have htu : Commute t u := mul_left_cancel (a := x) (by
        rw [← mul_assoc, heq.eq, ← mul_assoc, ← hxu.eq, mul_assoc])
      have htz := hs' t htB (by rw [htu.mul_pow, he, one_mul])
      exact htA (hza htz)
    · have htu := hc _ _ ht hu' he (hs' _ htB)
      have hxtp : (x*t)^2 = 1 := by
        rw [ht'.mul_pow, hu _ (hx.central hz) _ (ht.central hz) hn he, ← sq,
          gz_cpow hz (ht.central hz)]
      have hzt := hs' _ hxt (by rw [(hxu.mul_left htu).mul_pow, hxtp, one_mul])
      exact htA ((A.mul_mem_cancel_left ha).mp (hza hzt))
  obtain ⟨A,x,ha,_,_,hx,hxa,_⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨B,t,_,hb,_,ht,_,hs⟩ := h x x hx hx rfl
  exact hxa (ha (hs x hb (by rw [hall _ (hx.mul ht), hall _ ht])))

theorem gz_finish [Finite P] (hp : p.Prime) (hz : Nat.card (center P) = p)
    (h : gzProbe p P) : False := by
  by_cases h2 : p = 2
  · subst h2; exact gz_two hz h
  · exact gz_odd hp h2 hz h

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

/-- Vanishing of `H¹(N/A,A)` in terms of maps of `N` fixing `A` and `N/A`. -/
def gzGood (A N : Subgroup P) : Prop :=
  ∀ f : P → P, (∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x * f y) →
    (∀ x ∈ N, f x * x⁻¹ ∈ A) → (∀ a ∈ A, f a = a) →
    ∃ a ∈ A, ∀ x ∈ N, f x = a*x*a⁻¹

theorem gz_good [Finite P] (hP : IsPGroup p P) (A : Subgroup P) (ha : centralizer (A : Set P) ≤ A)
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (MulAut.conj : P →* MulAut P).range) :
    gzGood A ⊤ := by
  intro f hf hdisp hfix
  let F : P →* P := MonoidHom.mk' f (fun a b => hf a trivial b trivial)
  have hker : F.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have he : f x = 1 := hx
    have h := hdisp x trivial
    rw [he, one_mul, inv_mem_iff] at h
    exact (hfix _ h).symm.trans he
  have hinj := (MonoidHom.ker_eq_bot_iff F).mp hker
  let e : MulAut P := MulEquiv.ofBijective F ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
  have he : e ^ (p ^ k) = 1 := by
    apply MulEquiv.ext
    intro x
    let u := f x * x⁻¹
    have hu : e u = u := hfix _ (hdisp _ trivial)
    have hx : e x = u*x := by change f x = f x * x⁻¹ * x; group
    have he' : ∀ n : ℕ, (e^n) x = u^n * x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hu, hx, ← mul_assoc, pow_succ]
    rw [he', hk, one_mul, MulAut.one_apply]
  have hp' : IsPGroup p (zpowers e) :=
    IsPGroup.of_card_dvd_pow (n := k) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one he)
  obtain ⟨a,ha'⟩ := hall _ hp' (mem_zpowers e)
  have heq : ∀ x, a*x*a⁻¹ = f x := fun x => DFunLike.congr_fun ha' x
  exact ⟨a, ha (mem_centralizer_iff.mpr fun x hx =>
    (mul_inv_eq_iff_eq_mul.mp ((heq x).trans (hfix x hx))).symm), fun x _ => (heq x).symm⟩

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

/-- Cyclic norm surjectivity on `C_A(M)`. Rigidity on `N` shows that the kernel
of the norm consists of coboundaries. Counting kernels and images gives the reverse
exactness, so every invariant is a norm. -/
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

/-- Correct an intertwiner by a norm preimage to preserve the power relation. -/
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

/-- If the smaller group has a nonzero cocycle class, it has one fixed by the
normalizer. Its representative extends by `gz_lift`, contradicting rigidity. -/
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

/-- Extend the trivial map on `A` through successive cyclic factors to obtain a
projection onto a complement. The same norm correction works for non-injective maps. -/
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

theorem gz_split [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N) (ha : A ≠ ⊥)
    (hz : Nat.card (center P) = p) :
    ∃ f : P →* P, (∀ x, f x ∈ center P) ∧ ∃ a ∈ A, f a ≠ 1 := by
  obtain ⟨f,he,hd⟩ := gz_complement hp hP A hg
  obtain ⟨z,hzA,hz',hne⟩ := gz_central_hit hp hP A ha
  have hproper : f.range ≠ ⊤ := by
    intro e
    have hs : Function.Surjective f := MonoidHom.range_eq_top.mp e
    exact hne (Finite.injective_iff_surjective.mpr hs ((he z hzA).trans (map_one f).symm))
  obtain ⟨M,hm,hle⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left hproper
  obtain ⟨N,x,s,hs⟩ := gz_step hp hP hm.1
  have hN := hm.2 N hs
  subst N
  obtain ⟨F,hF,hform,hfix,hx⟩ := s.extend (fun _ => 1) z (by simp) (by simp)
    (gz_cpow hz hz').symm
  let g := MonoidHom.mk' F (fun a b => hF a trivial b trivial)
  refine ⟨g, fun a => ?_, f x * x⁻¹, hd x, ?_⟩
  · obtain ⟨b,hb,k,rfl⟩ := s.gen a trivial
    change F _ ∈ center P
    rw [hform b hb k, one_mul]
    exact (center P).pow_mem hz' k
  · have eh : g (f x) = 1 := hfix _ (hle ⟨x,rfl⟩)
    have ex : g x = z := hx
    rw [map_mul, map_inv, eh, ex, one_mul, inv_ne_one]
    exact hne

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

theorem gz_probe [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (_hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) = p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹))
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (MulAut.conj : P →* MulAut P).range) :
    gzProbe p P := by
  intro x y hx hy hxy
  obtain ⟨A,hza,hxA,hyA,na,ca,ha⟩ := gz_maximal hp hP x y hx hy hxy
  have hg := gz_descent hp hP A (gz_good hP A ha hall)
  have hab : A ≠ ⊥ := by
    intro he
    have hzb : center P = ⊥ := eq_bot_iff.mpr (he ▸ hza)
    rw [hzb, card_bot] at hz
    exact hp.ne_one hz.symm
  obtain ⟨f,hf,a,ha',hne⟩ := gz_split hp hP A hg hab hz
  obtain ⟨t,ht⟩ := hc f hf
  have hs : gzSecond t := fun x => ⟨f x, hf x, by rw [ht, MulAut.conj_apply]; group⟩
  have hnt : t ∉ A := by
    intro htA
    apply hne
    rw [ht, setLike_mul_comm htA ha']
    group
  refine ⟨A,t,hza,hxA,hyA,hs,hnt,fun u hu e => ?_⟩
  obtain ⟨b,_,hb⟩ := gz_cyclic hp hP A hg t hnt (hza (hs.central hz)) u hu e
  obtain ⟨v,hv,ev⟩ := hs b
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ev
  have hv' : u = v⁻¹ := by
    apply mul_right_cancel (b := t)
    rw [hb]
    calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [mem_center_iff.mp hv b]; group
      _ = v⁻¹*t := by rw [← ev]; group
  rw [hv']
  exact (center P).inv_mem hv

/-- **Gaschütz 1966, case `|Z(P)| = p`, all central automorphisms inner.**
A finite nonabelian `p`-group with `|Z(P)| ≤ p` in which every central endomorphism is a
commutator map `x ↦ x⁻¹ c x c⁻¹` has a `p`-subgroup of `Aut P` not contained in `Inn P`. -/
theorem gaschutz_core [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  by_contra h
  push Not at h
  have hZ := gz_center_card hp hP hn hz
  exact gz_finish hp hZ (gz_probe hp hP hn hZ hc h)

theorem gaschutz_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  by_cases hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)
  · exact gaschutz_core hp hP hn hz hc
  · push Not at hc
    obtain ⟨f, hf, hnc⟩ := hc
    exact gz_central_outer hp hP hn hz f hf (by push Not; exact hnc)

theorem gaschutz_order [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card P ≤ Nat.card (MulAut P) := by
  obtain ⟨H, hH, hn'⟩ := gaschutz_outer hp hP hn hz
  have h1 := card_inn_mul_center (P := P)
  have h2 := p_mul_inn_le hp hP H hH hn'
  calc Nat.card P = Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) := h1.symm
    _ ≤ Nat.card (MulAut.conj : P →* MulAut P).range * p := Nat.mul_le_mul_left _ hz
    _ = p * Nat.card (MulAut.conj : P →* MulAut P).range := mul_comm _ _
    _ ≤ Nat.card (MulAut P) := h2

end GaschutzOrder
end PG
end MO27861Skel




