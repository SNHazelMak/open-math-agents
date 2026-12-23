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

/-! # Sub-sketch s29Co — cluster C (`uniq_above`, `big_contra`; Lp5b §5)

Notation: `D_M = DM M` = automorphisms fixing `M` pointwise and inducing the identity on `W = P/M`
(Lp5b §4); `FixM M` = automorphisms fixing `M` pointwise. "`M` free over `x`" is phrased as
`|C_M(x)|^p = |M|` (for an elementary abelian `M` with `x^p` acting trivially this is freeness
over `k⟨x⟩`, since `dim V^{C_p} ≥ dim V / p` with equality iff `V` is free).

Sorried sub-leaves (all other lemmas, and both targets, are proved from them):
* `realize`            — two distinct normal maxima `M ≠ B` on an edge: some `y ∈ B` moves `M`, with
                         `[y, M] ≤ Z(P)` (realization rule of §2 in `N₀ = MB`, as used in §4).
                         Source Lp5b §2/§4. hard (cohomology).
* `card_DM`            — (4): `C_P(M) > M` ⇒ `|D_M| = p^a`. Source Lp5b §4 (4) via (3). hard (cohomology).
* `exists_central_above` — `M ⊲ P`, `C_P(M) > M` ⇒ some `N`, `M ≤ N ≤ C_P(M)`, `|N : M| = p`,
                         `[N, P] ≤ M` (a nontrivial normal subgroup of the p-group `P/M` meets
                         its centre). Classical. easy.
* `free_of_ne`         — §4 freeness: with `T = N/M` as above, every `y` with `y^p ∈ M`, `y ∉ N`
                         acts freely on `M` (splitting lemma §1 applied to (4)). Lp5b §1+§4. hard.
* `eval_free`          — §5: for `x^p = 1` acting freely on `M`, every `d ∈ D_M` has
                         `d(x)x⁻¹ ∈ (x-1)M` (kernel of the norm = augmentation image on free
                         `kC_p`-modules). Lp5b §4/§5. easy-medium.
* `lift_order_p`       — §5 lift: `y^p ∈ M`, `M` free over `y` ⇒ some `y m` (`m ∈ M`) has order
                         dividing `p` (`M^y` = image of the norm). Lp5b §5. medium.
* `max_absorb`         — an element of order `p` centralizing a maximum lies in it. Classical
                         (maximality, used in §4/§5). easy.
* `fixed_count`        — §5 count: for `x^p = 1` acting freely on a normal maximum `M`,
                         `D_M` is NOT free over `c_x` (fixed space has dim `dim D_M − (a − a/p) + r`,
                         `dim D_M ≥ dim I_M = a − r`). Lp5b §5. medium.
* `card_join`          — `D ⊲ G`, `g ∉ D`, `g^p ∈ D` ⇒ `|D⟨g⟩| = p|D|`. Classical. easy.
* `cyclic_W`           — §5 "This forces W cyclic": `W = P/M` and `W_* = A/D_M` each have a unique
                         subgroup of order `p` and `C_P(M) > M` ⇒ `W` cyclic (`W/J ↪ W_*`, minimal
                         noncyclic subgroup argument). Lp5b §5. medium.
* `exists_aut`         — §5: `W = ⟨xM⟩` cyclic, `x ∉ C_P(M)` ⇒ the automorphism fixing `M`
                         pointwise with `x ↦ x^{1+p^{k-1}}` exists: `α ∈ FixM M`, `α ∉ D_M`,
                         `α^p ∈ D_M`. Lp5b §5. medium.

Proved here: `DM`/`FixM` are subgroups, `D_M` is elementary abelian, uniqueness of a normal maximum
with `C > M` (Lp5b §4, from `realize`, `free_of_ne`, `eval_free`, `max_absorb`, `card_DM`),
characteristicity, `D_M` is a normal maximum of `A` with `C_A(D_M) > D_M`, and the two targets.
-/

section ClusterC
variable {p : ℕ} {P : Type} [Group P]

/-- `D_M ≤ Aut P`: automorphisms fixing `M` pointwise and inducing the identity on `P/M`. -/
def DM (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {φ | (∀ m ∈ M, φ m = m) ∧ ∀ g, φ g * g⁻¹ ∈ M}
  one_mem' := ⟨fun _ _ => rfl, fun g => by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨hφ1, hφ2⟩ ⟨hψ1, hψ2⟩
    refine ⟨fun m hm => ?_, fun g => ?_⟩
    · rw [MulAut.mul_apply, hψ1 m hm, hφ1 m hm]
    · rw [MulAut.mul_apply]
      have := mul_mem (hφ2 (ψ g)) (hψ2 g)
      simpa [mul_assoc] using this
  inv_mem' := by
    rintro φ ⟨hφ1, hφ2⟩
    refine ⟨fun m hm => ?_, fun g => ?_⟩
    · calc φ⁻¹ m = φ⁻¹ (φ m) := by rw [hφ1 m hm]
        _ = m := MulAut.inv_apply_self _ _ _
    · have := inv_mem (hφ2 (φ⁻¹ g))
      rw [MulAut.apply_inv_self] at this
      simpa using this

/-- Automorphisms fixing `M` pointwise. -/
def FixM (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {φ | ∀ m ∈ M, φ m = m}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro φ ψ hφ hψ m hm
    rw [MulAut.mul_apply, hψ m hm, hφ m hm]
  inv_mem' := by
    intro φ hφ m hm
    calc φ⁻¹ m = φ⁻¹ (φ m) := by rw [hφ m hm]
      _ = m := MulAut.inv_apply_self _ _ _

theorem DM_le_FixM (M : Subgroup P) : DM M ≤ FixM M := fun _ h => h.1

/-! ### Sorried sub-leaves -/

/-- **[C1] Lp5b §2 realization rule in `N₀ = MB` (as used in §4).** On a nonabelian equality edge
with `S ≤ Φ(P)`, if `M ≠ B` are normal maxima, some `y ∈ B` does not centralize `M` while all its
commutators with `M` are central (displacement `λ(m̄)s`, `s ∈ S`). Difficulty: hard. -/
theorem realize [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B) (hne : B ≠ M) :
    ∃ y ∈ B, y ∉ centralizer (M : Set P) ∧ ∀ m ∈ M, y * m * y⁻¹ * m⁻¹ ∈ center P := by
  sorry

/-- **[C2] Lp5b §4 (4).** On a nonabelian equality edge with `S ≤ Φ(P)`, a normal maximum `M`
with `C_P(M) > M` has `dim D_M = a`. Difficulty: hard. -/
theorem card_DM [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M : Subgroup P} (hM : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    Nat.card (DM M) = p ^ eaRank p P := by
  sorry

/-- **[C3] Classical.** If `M ⊲ P` (a finite `p`-group) and `C_P(M) > M`, there is `N` with
`M ≤ N ≤ C_P(M)`, `|N : M| = p` and `N/M` central in `P/M`. Difficulty: easy. -/
theorem exists_central_above [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P}
    (hM : M.Normal) (hc : M < centralizer (M : Set P)) :
    ∃ N : Subgroup P, M ≤ N ∧ N ≤ centralizer (M : Set P) ∧ Nat.card N = p * Nat.card M ∧
      ∀ n ∈ N, ∀ g : P, g * n * g⁻¹ * n⁻¹ ∈ M := by
  sorry

/-- **[C4] Lp5b §4 freeness (splitting lemma §1 applied to (4)).** On a nonabelian equality edge
with `S ≤ Φ(P)`, let `M` be a normal maximum and `T = N/M` a central subgroup of order `p` of
`W = P/M` inside `C_P(M)/M`. Every `y` with `y^p ∈ M`, `y ∉ N` (i.e. `⟨yM⟩ ≠ T` of order `p`)
acts freely on `M`: `|C_M(y)|^p = |M|`. Difficulty: hard. -/
theorem free_of_ne [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M N : Subgroup P} (hM : IsNormalMax p M) (hMN : M ≤ N) (hNC : N ≤ centralizer (M : Set P))
    (hNcard : Nat.card N = p * Nat.card M) (hNc : ∀ n ∈ N, ∀ g : P, g * n * g⁻¹ * n⁻¹ ∈ M)
    {y : P} (hy : y ^ p ∈ M) (hyN : y ∉ N) :
    Nat.card ↥(M ⊓ centralizer ({y} : Set P)) ^ p = Nat.card M := by
  sorry

/-- **[C5] Lp5b §4–§5 (evaluation of `D_M`).** If `M ⊲ P` is elementary abelian and `x^p = 1`
acts freely on `M`, then for `d ∈ D_M` the displacement `d(x)x⁻¹` lies in `(x-1)M`
(it is killed by the norm since `d(x^p) = 1`). Difficulty: easy-medium. -/
theorem eval_free [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : M.Normal) (hMe : IsElemAb p M)
    {x : P} (hx : x ^ p = 1) (hfree : Nat.card ↥(M ⊓ centralizer ({x} : Set P)) ^ p = Nat.card M)
    {d : MulAut P} (hd : d ∈ DM M) : ∃ m ∈ M, d x * x⁻¹ = x * m * x⁻¹ * m⁻¹ := by
  sorry

/-- **[C6] Lp5b §5 (lift of order `p`).** If `M ⊲ P` is elementary abelian, `y^p ∈ M` and `y`
acts freely on `M`, then `y` has a lift `y m` (`m ∈ M`) of order dividing `p`
(`M^y` is the image of the norm). Difficulty: medium. -/
theorem lift_order_p [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : M.Normal)
    (hMe : IsElemAb p M) {y : P} (hy : y ^ p ∈ M)
    (hfree : Nat.card ↥(M ⊓ centralizer ({y} : Set P)) ^ p = Nat.card M) :
    ∃ m ∈ M, (y * m) ^ p = 1 := by
  sorry

/-- **[C7] Maximality.** In a finite group an element of order dividing `p` centralizing a
maximum lies in it. Difficulty: easy. -/
theorem max_absorb {G : Type} [Group G] [Finite G] (hp : p.Prime) {D : Subgroup G}
    (hD : IsMaximum p D) {g : G} (hg : g ^ p = 1) (hc : g ∈ centralizer (D : Set G)) : g ∈ D := by
  sorry

/-- **[C8] Lp5b §5 (fixed-space count `a/p + r`).** Let `M` be a normal maximum of a nontrivial
finite `p`-group and `x^p = 1` act freely on `M`. Then `D_M` is not free over `⟨c_x⟩`:
`|D_M| < |C_{D_M}(c_x)|^p` (the fixed points are the `d` with `d(x)x⁻¹ ∈ S`, of codimension
`a − a/p − r`, and `|D_M| ≥ |I_M| = p^{a-r}`). Difficulty: medium. -/
theorem fixed_count [Finite P] [Nontrivial P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hM : IsNormalMax p M) {x : P} (hx : x ^ p = 1)
    (hfree : Nat.card ↥(M ⊓ centralizer ({x} : Set P)) ^ p = Nat.card M) :
    Nat.card (DM M) <
      Nat.card ↥(DM M ⊓ centralizer ({MulAut.conj x} : Set (MulAut P))) ^ p := by
  sorry

/-- **[C9] Classical.** `D ⊲ G`, `g ∉ D`, `g^p ∈ D` (`p` prime) ⇒ `|D⟨g⟩| = p|D|`.
Difficulty: easy. -/
theorem card_join {G : Type} [Group G] [Finite G] (hp : p.Prime) {D : Subgroup G} (hD : D.Normal)
    {g : G} (hg : g ∉ D) (hgp : g ^ p ∈ D) : Nat.card ↥(D ⊔ zpowers g) = p * Nat.card D := by
  sorry

/-- **[C10] Lp5b §5 ("This forces `W` cyclic").** Let `M ⊲ P` be elementary abelian in a finite
`p`-group with `C_P(M) > M` and `D_M ⊲ Aut P`. If `W = P/M` and `W_* = Aut P / D_M` each have a
unique subgroup of order `p`, then `W` is cyclic. (`T ≤ J = Z(W) ∩ C/M`, `W/J ↪ W_*`, and a
minimal noncyclic subgroup `B` of `W` has `B' ≤ T`.) Difficulty: medium. -/
theorem cyclic_W [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P} (hM : M.Normal)
    (hMe : IsElemAb p M) (hc : M < centralizer (M : Set P)) (hD : (DM M).Normal)
    (hU : ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M)
    (hUA : ∃! H : Subgroup (MulAut P), DM M ≤ H ∧ Nat.card H = p * Nat.card (DM M)) :
    ∃ x : P, M ⊔ zpowers x = ⊤ := by
  sorry

/-- **[C11] Lp5b §5 (the automorphism `x ↦ x^{1+p^{k-1}}`).** Let `M ⊲ P` be elementary abelian
in a finite `p`-group, `C_P(M) > M`, `P/M = ⟨xM⟩` cyclic (of order `p^k`) and `x ∉ C_P(M)`
(so `k ≥ 2`). Then the automorphism fixing `M` pointwise with `x ↦ x^{1+p^{k-1}}` lies outside
`D_M` and its `p`-th power lies in `D_M`. Difficulty: medium. -/
theorem exists_aut [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P} (hM : M.Normal)
    (hMe : IsElemAb p M) (hc : M < centralizer (M : Set P)) {x : P} (hx : M ⊔ zpowers x = ⊤)
    (hxc : x ∉ centralizer (M : Set P)) :
    ∃ α : MulAut P, α ∈ FixM M ∧ α ∉ DM M ∧ α ^ p ∈ DM M := by
  sorry

/-! ### Proved glue -/

theorem elemAb_map' {p : ℕ} {P Q : Type} [Group P] [Group Q] (e : P ≃* Q) {H : Subgroup P}
    (h : IsElemAb p H) : IsElemAb p (H.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]



theorem rankSet_bddAbove' [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)

theorem nontrivial_of_edge (hE : Edge p P) : Nontrivial P := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hE.2.2.1 ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩

/-- A maximum of a nontrivial finite `p`-group is nontrivial. -/
theorem one_lt_card_max [Finite P] [Nontrivial P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hM : IsMaximum p M) : 1 < Nat.card M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn, hcard⟩ := hP.nontrivial_iff_card.mp inferInstance
  have hdvd : p ∣ Nat.card P := by
    rw [hcard]; exact dvd_pow_self p (by omega)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hea : IsElemAb p (zpowers g) := by
    refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
      exact zpow_mul_comm g i j
    · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hg, pow_orderOf_eq_one,
        one_zpow]
  have h1 : 1 ≤ eaRank p P :=
    le_csSup (rankSet_bddAbove' hp) ⟨zpowers g, hea, by rw [Nat.card_zpowers, hg, pow_one]⟩
  rw [hM.2]
  calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
    _ ≤ p ^ eaRank p P := Nat.pow_le_pow_right hp.pos h1

/-- `D_M` is elementary abelian when `M` is. -/
theorem DM_elemAb {M : Subgroup P} (hMe : IsElemAb p M) : IsElemAb p (DM M) := by
  refine ⟨fun φ hφ ψ hψ => ?_, fun φ hφ => ?_⟩
  · ext g
    obtain ⟨c, hc, hψg⟩ : ∃ c ∈ M, ψ g = c * g := ⟨ψ g * g⁻¹, hψ.2 g, by group⟩
    obtain ⟨e, he, hφg⟩ : ∃ e ∈ M, φ g = e * g := ⟨φ g * g⁻¹, hφ.2 g, by group⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, hψg, hφg, map_mul, map_mul, hφ.1 _ hc, hψ.1 _ he,
      hφg, hψg, ← mul_assoc, ← mul_assoc, hMe.1 _ hc _ he]
  · have key : ∀ n : ℕ, ∀ g, (φ ^ n) g = (φ g * g⁻¹) ^ n * g := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, hφ.1 _ (pow_mem (hφ.2 g) n), pow_succ,
          mul_assoc]
        congr 1
        group
    ext g
    rw [key, hMe.2 _ (hφ.2 g), one_mul]
    rfl

/-- If `d(x)x⁻¹` is central then `d` commutes with `c_x`. -/
theorem conj_comm_of (d : MulAut P) (x : P) (h : d x * x⁻¹ ∈ center P) :
    d * MulAut.conj x = MulAut.conj x * d := by
  ext g
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul,
    map_inv]
  have hz := mem_center_iff.mp h (x * d g * x⁻¹)
  calc d x * d g * (d x)⁻¹
      = (d x * x⁻¹) * (x * d g * x⁻¹) * (d x * x⁻¹)⁻¹ := by group
    _ = (x * d g * x⁻¹) * (d x * x⁻¹) * (d x * x⁻¹)⁻¹ := by rw [← hz]
    _ = x * d g * x⁻¹ := by group

theorem mem_centralizer_of_conj_mem {M : Subgroup P} {x : P} (h : MulAut.conj x ∈ FixM M) :
    x ∈ centralizer (M : Set P) := by
  rw [mem_centralizer_iff]
  intro m hm
  have := h m hm
  rw [MulAut.conj_apply] at this
  calc m * x = x * m * x⁻¹ * x := by rw [this]
    _ = x * m := by group

/-- Lp5b §4: on a nonabelian equality edge with `S ≤ Φ`, a normal maximum `M` with `C_P(M) > M`
is the unique normal maximum (case `C > M` of L09). -/
theorem unique_of_big [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (hc : M < centralizer (M : Set P)) : B = M := by
  by_contra hne
  obtain ⟨y, hyB, hyc, hyz⟩ := realize hp hE hS hM hB hne
  have hyp : y ^ p = 1 := hB.1.1.2 y hyB
  obtain ⟨N, hMN, hNC, hNcard, hNc⟩ := exists_central_above hp hE.1 hM.2 hc
  have hfree := free_of_ne hp hE hS hM hMN hNC hNcard hNc (by rw [hyp]; exact one_mem _)
    (fun h => hyc (hNC h))
  have hDmax : IsMaximum p (DM M) :=
    ⟨DM_elemAb hM.1.1, by rw [card_DM hp hE hS hM hc, hE.2.2.2]⟩
  have hcomm : MulAut.conj y ∈ centralizer (DM M : Set (MulAut P)) := by
    rw [mem_centralizer_iff]
    intro d hd
    obtain ⟨m, hm, hdm⟩ := eval_free hp hM.2 hM.1.1 hyp hfree hd
    exact conj_comm_of d y (hdm ▸ hyz m hm)
  have hmem := max_absorb hp hDmax (by rw [← map_pow, hyp, map_one]) hcomm
  exact hyc (mem_centralizer_of_conj_mem (DM_le_FixM M hmem))

/-- `M` is characteristic. -/
theorem char_of_big [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M : Subgroup P} (hM : IsNormalMax p M) (hc : M < centralizer (M : Set P))
    (φ : MulAut P) : M.map φ.toMonoidHom = M := by
  refine unique_of_big hp hE hS hM ⟨⟨elemAb_map' φ hM.1.1, ?_⟩, hM.2.map _ φ.surjective⟩ hc
  rw [Subgroup.card_map_of_injective φ.injective, hM.1.2]

end ClusterC

section ClusterC2
variable {p : ℕ} {P : Type} [Group P]

/-- `D_M ⊲ Aut P` when `M` is characteristic. -/
theorem DM_normal {M : Subgroup P} (hchar : ∀ φ : MulAut P, M.map φ.toMonoidHom = M) :
    (DM M).Normal := by
  have hmem : ∀ (φ : MulAut P) {m : P}, m ∈ M → φ m ∈ M := by
    intro φ m hm
    rw [← hchar φ]
    exact ⟨m, hm, rfl⟩
  refine ⟨fun ψ hψ φ => ⟨fun m hm => ?_, fun g => ?_⟩⟩
  · rw [MulAut.mul_apply, MulAut.mul_apply, hψ.1 _ (hmem φ⁻¹ hm), MulAut.apply_inv_self]
  · rw [MulAut.mul_apply, MulAut.mul_apply]
    have h := hmem φ (hψ.2 (φ⁻¹ g))
    rw [map_mul, map_inv, MulAut.apply_inv_self] at h
    exact h

/-- On two consecutive edges with `BigCent (Aut P)`, `D_M` is a normal maximum of `Aut P` with
large centralizer (Lp5b §5, first sentences). -/
theorem DM_big [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P))
    {M : Subgroup P} (hM : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    IsNormalMax p (DM M) ∧ DM M < centralizer (DM M : Set (MulAut P)) := by
  have hDnm : IsNormalMax p (DM M) :=
    ⟨⟨DM_elemAb hM.1.1, by rw [card_DM hp hE hS hM hc, hE.2.2.2]⟩,
      DM_normal (char_of_big hp hE hS hM hc)⟩
  obtain ⟨Q, hQ, hQc⟩ := hBA
  have h := unique_of_big hp hEA hSA hQ hDnm hQc
  rw [h]
  exact ⟨hQ, hQc⟩

theorem pow_mem_of_le [Finite P] (hp : p.Prime) {M H : Subgroup P} (hM : M.Normal) (hMH : M ≤ H)
    (hcard : Nat.card H = p * Nat.card M) {y : P} (hy : y ∈ H) : y ^ p ∈ M := by
  have hidx : (M.subgroupOf H).index = p := by
    have h1 := (M.subgroupOf H).card_mul_index
    have h2 : Nat.card (M.subgroupOf H) = Nat.card M :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMH).toEquiv
    rw [h2, hcard, mul_comm p] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have := Subgroup.pow_index_mem (M.subgroupOf H) (⟨y, hy⟩ : H)
  rw [hidx, Subgroup.mem_subgroupOf] at this
  simpa using this

theorem inf_centralizer_mul {M : Subgroup P} (hMe : IsElemAb p M) {y m : P} (hm : m ∈ M) :
    M ⊓ centralizer ({y * m} : Set P) = M ⊓ centralizer ({y} : Set P) := by
  ext z
  simp only [Subgroup.mem_inf, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    have hmz := hMe.1 m hm z hz
    apply mul_right_cancel (b := m)
    calc y * z * m = y * m * z := by rw [mul_assoc, ← hmz, mul_assoc]
      _ = z * (y * m) := h
      _ = z * y * m := by rw [mul_assoc]
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    have hmz := hMe.1 m hm z hz
    calc y * m * z = y * z * m := by rw [mul_assoc, hmz, mul_assoc]
      _ = z * y * m := by rw [h]
      _ = z * (y * m) := by rw [mul_assoc]

/-- **Target L10.** -/
theorem uniq_above [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P)) :
    UniqAbove p P := by
  intro M hM hc
  have : Nontrivial P := nontrivial_of_edge hE
  obtain ⟨N, hMN, hNC, hNcard, hNc⟩ := exists_central_above hp hE.1 hM.2 hc
  refine ⟨N, ⟨hMN, hNcard⟩, ?_⟩
  rintro H ⟨hMH, hHcard⟩
  by_contra hHN
  have hnle : ¬ H ≤ N := fun hle =>
    hHN (Subgroup.eq_of_le_of_card_ge hle (by rw [hHcard, hNcard]))
  obtain ⟨y, hyH, hyN⟩ := Set.not_subset.mp hnle
  have hyp : y ^ p ∈ M := pow_mem_of_le hp hM.2 hMH hHcard hyH
  have hfree := free_of_ne hp hE hS hM hMN hNC hNcard hNc hyp hyN
  by_cases hyc : y ∈ centralizer (M : Set P)
  · have heq : M ⊓ centralizer ({y} : Set P) = M := by
      refine inf_eq_left.mpr fun z hz => ?_
      rw [mem_centralizer_iff]
      rintro w rfl
      exact ((mem_centralizer_iff.mp hyc) z hz).symm
    rw [heq] at hfree
    have h1 := one_lt_card_max hp hE.1 hM.1
    have h2 := Nat.pow_lt_pow_right h1 hp.one_lt
    rw [pow_one, hfree] at h2
    exact lt_irrefl _ h2
  · obtain ⟨m, hm, hmp⟩ := lift_order_p hp hM.2 hM.1.1 hyp hfree
    have hfree' : Nat.card ↥(M ⊓ centralizer ({y * m} : Set P)) ^ p = Nat.card M := by
      rw [inf_centralizer_mul hM.1.1 hm]; exact hfree
    have hxc : y * m ∉ centralizer (M : Set P) := fun h =>
      hyc (by simpa using mul_mem h (inv_mem (mem_centralizer_iff.mpr fun w hw => hM.1.1.1 w hw m hm)))
    obtain ⟨hDnm, hDc⟩ := DM_big hp hE hEA hS hSA hBA hM hc
    have hcp : (MulAut.conj (y * m)) ^ p = 1 := by rw [← map_pow, hmp, map_one]
    have hcx : MulAut.conj (y * m) ∉ centralizer (DM M : Set (MulAut P)) := fun h =>
      hxc (mem_centralizer_of_conj_mem (DM_le_FixM M (max_absorb hp hDnm.1 hcp h)))
    obtain ⟨NA, hDNA, hNAC, hNAcard, hNAc⟩ := exists_central_above hp hEA.1 hDnm.2 hDc
    have hfA := free_of_ne hp hEA hSA hDnm hDNA hNAC hNAcard hNAc (y := MulAut.conj (y * m))
      (by rw [hcp]; exact one_mem _) (fun h => hcx (hNAC h))
    have hlt := fixed_count hp hE.1 hM hmp hfree'
    rw [hfA] at hlt
    exact lt_irrefl _ hlt

/-- An element of `D_M ⊔ ⟨α⟩` with `α ∈ FixM M` fixes `M`. -/
theorem sup_le_FixM {M : Subgroup P} {α : MulAut P} (hα : α ∈ FixM M) :
    DM M ⊔ zpowers α ≤ FixM M :=
  sup_le (DM_le_FixM M) (zpowers_le.mpr hα)

/-- Descent in a `p`-group: an element outside `D` has a power outside `D` whose `p`-th power
is in `D`. -/
theorem exists_pow_step {G : Type} [Group G] (hG : IsPGroup p G) {D : Subgroup G} {g : G}
    (hg : g ∉ D) : ∃ n : ℕ, g ^ n ∉ D ∧ (g ^ n) ^ p ∈ D := by
  obtain ⟨e, he⟩ := hG g
  have hex : ∃ j, g ^ (p ^ j) ∈ D := ⟨e, by rw [he]; exact one_mem _⟩
  classical
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, pow_one] at this
    exact hg this
  refine ⟨p ^ (Nat.find hex - 1), Nat.find_min hex (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec hex

/-- If `P = M⟨x⟩` and `y` is a power of `x`, then `[y, P] ≤ M`. -/
theorem comm_mem_of_cyclic {M : Subgroup P} (hM : M.Normal) {x : P} (hx : M ⊔ zpowers x = ⊤)
    (n : ℕ) (g : P) : x ^ n * g * (x ^ n)⁻¹ * g⁻¹ ∈ M := by
  let π := QuotientGroup.mk' M
  let K : Subgroup P := (centralizer ({π (x ^ n)} : Set (P ⧸ M))).comap π
  have hMK : M ≤ K := by
    intro m hm
    show π m ∈ centralizer _
    have h1 : π m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    rw [h1]
    exact one_mem _
  have hxK : x ∈ K := by
    show π x ∈ centralizer _
    rw [mem_centralizer_iff]
    rintro w rfl
    rw [map_pow]
    exact ((Commute.refl (π x)).pow_left n).eq
  have hgK : g ∈ K := (sup_le hMK (zpowers_le.mpr hxK)) (hx ▸ Subgroup.mem_top g)
  have hgK' := mem_centralizer_iff.mp hgK (π (x ^ n)) rfl
  rw [← QuotientGroup.eq_one_iff]
  show π (x ^ n * g * (x ^ n)⁻¹ * g⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hgK']
  group

/-- A nonabelian group is not `M⟨x⟩` with `x` centralizing the abelian `M`. -/
theorem not_centralizer_gen {M : Subgroup P} (hMe : IsElemAb p M) (hn : ¬ IsMulCommutative P)
    {x : P} (hx : M ⊔ zpowers x = ⊤) : x ∉ centralizer (M : Set P) := by
  intro hxc
  have hxm : ∀ m ∈ M, m * x = x * m := fun m hm => (mem_centralizer_iff.mp hxc) m hm
  have hcen : ⊤ ≤ center P := by
    rw [← hx]
    have hxcen : x ∈ center P := by
      rw [mem_center_iff]
      intro g
      have hle : M ⊔ zpowers x ≤ centralizer ({x} : Set P) := by
        refine sup_le (fun m hm => ?_) (zpowers_le.mpr ?_)
        · rw [mem_centralizer_iff]; rintro w rfl; exact (hxm m hm).symm
        · rw [mem_centralizer_iff]; rintro w rfl; rfl
      have := mem_centralizer_iff.mp (hle (hx ▸ Subgroup.mem_top g)) x rfl
      exact this.symm
    refine sup_le (fun m hm => ?_) (zpowers_le.mpr hxcen)
    rw [mem_center_iff]
    intro g
    have hle : M ⊔ zpowers x ≤ centralizer ({m} : Set P) := by
      refine sup_le (fun m' hm' => ?_) (zpowers_le.mpr ?_)
      · rw [mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hMe.1 m hm m' hm'
      · rw [mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hxm m hm
    have := mem_centralizer_iff.mp (hle (hx ▸ Subgroup.mem_top g)) m rfl
    exact this.symm
  exact hn ⟨⟨fun a b => (mem_center_iff.mp (hcen (Subgroup.mem_top b)) a)⟩⟩

/-- **Target L11.** -/
theorem big_contra [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hB : BigCent p P) (hBA : BigCent p (MulAut P))
    (hU : UniqAbove p P) (hUA : UniqAbove p (MulAut P)) : False := by
  obtain ⟨M, hM, hc⟩ := hB
  obtain ⟨hDnm, hDc⟩ := DM_big hp hE hEA hS hSA hBA hM hc
  obtain ⟨x, hx⟩ := cyclic_W hp hE.1 hM.2 hM.1.1 hc hDnm.2 (hU M hM hc) (hUA _ hDnm hDc)
  have hxc := not_centralizer_gen hM.1.1 hE.2.2.1 hx
  obtain ⟨α, hαF, hαD, hαp⟩ := exists_aut hp hE.1 hM.2 hM.1.1 hc hx hxc
  have hcD : MulAut.conj x ∉ DM M := fun h => hxc (mem_centralizer_of_conj_mem (DM_le_FixM M h))
  obtain ⟨n, hnD, hnp⟩ := exists_pow_step hEA.1 hcD
  have h1 := card_join hp hDnm.2 hαD hαp
  have h2 := card_join hp hDnm.2 hnD hnp
  have heq : DM M ⊔ zpowers α = DM M ⊔ zpowers (MulAut.conj x ^ n) :=
    (hUA _ hDnm hDc).unique ⟨le_sup_left, h1⟩ ⟨le_sup_left, h2⟩
  have hfix : MulAut.conj x ^ n ∈ FixM M := by
    apply sup_le_FixM hαF
    rw [heq]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  apply hnD
  rw [← map_pow] at hfix ⊢
  refine ⟨hfix, fun g => ?_⟩
  rw [MulAut.conj_apply]
  exact comm_mem_of_cyclic hM.2 hx n g

end ClusterC2

end PG

end MO27861Skel
