import Mathlib

/-!
# Cluster B sub-sketch (s29Bo): `PG.q_mono`, `PG.normal_max_unique` (Lp5b §2–§4)

All glue is proved; the following sub-leaves are sorried (informal statement / source / difficulty).
`shiftGrp L N ≤ Aut P` = automorphisms `σ` with `g⁻¹σ(g) ∈ L`, `σ|_L = id`, `n⁻¹σ(n) ∈ Z(P)` (n ∈ N).

* `b29_central_shifts` — nonabelian `p`-group with `S ≤ Φ`: central automorphisms `Hom(P/Φ,S)` give
  an elementary abelian `E ≤ Aut P` with `|E| > |S|` / Lp5b §1 (2) / medium.
* `b29_invariant_hyperplane` — `Aut P` (a `p`-group) fixes a hyperplane `L₀ ⊇ M ∩ Z(P)` of a
  characteristic non-central elementary abelian `M` / L2p4 §3 fixed point / medium.
* `b29_normalMax_count` — `|shiftGrp L₀ M| ≥ p^a` for a normal maximum `M` and normal hyperplane
  `L₀ ⊇ M ∩ Z(P)` / Lp5b §2 normal-maximum construction (rev1 `h₀ ≤ 1`), L2p4 (4)–(6) / hard.
* `b29_shiftGrp_elemAb` — `L` elementary abelian ⇒ `shiftGrp L N` elementary abelian / Lp5b §2,§4 / easy.
* `b29_shiftGrp_normal` — `L, N` characteristic ⇒ `shiftGrp L N ⊴ Aut P` / Lp5b §2 / easy.
* `b29_mOne_count` — `m = 1` case: `|Inn_M · shiftGrp L N| ≥ p^a` for some char. elem. ab. `L`
  (`= Z(N)[p]`) / Lp5b §3 + §2 realisation rule (3), L2p4 (6) / hard.
* `b29_mOne_commutator` — `(Inn_N · shiftGrp L N)' ≤ Inn_{N'}` / Lp5b §3 inequality (1) / easy-medium.
* `b29_mTwo_step` — `m ≥ 2` case: `Inn_N` is elementary abelian of order `≥ p^a` / Lp5b §3 / hard.
* `b29_conj_card_lt` — `1 ≠ K ⊴ P` ⇒ `|Inn_K| < |K|` / Lp5b §3 / easy.
* `b29_char_of_abelian` — maxima inside an abelian characteristic `N` are characteristic / Lp5b §3 / easy.
* `b29_two_normalMax_rank` — two normal maxima and `r ≥ 2` give elem. ab. `E ≤ Aut P` with
  `p^a·|S| ≤ p·|E|` / Lp5b §4 (`r ≥ 2` paragraph) / hard.
* `b29_realizer_in_B` — `B ≠ M` normal maxima: some `y ∈ B \ C_P(M)` with `[M,y] ≤ Z(P)` /
  Lp5b §2 realisation rule for `N₀ = MB` / medium-hard.
* `b29_free_norm_kernel` — every `σ ∈ D_M = shiftGrp M M` acts on such `y` as conjugation by some
  `m ∈ M` / Lp5b §4 freeness (4) + §1 splitting lemma / hard.
* `b29_DM_count` — `|D_M| ≥ p^a` when `C_P(M) > M` / Lp5b §4 (4) / hard.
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

section ClusterB
variable {p : ℕ} {P : Type} [Group P]

/-! ### Proved helpers (copied from `Proved_normal_max_of_q_zero`, renamed) -/

lemma b29_rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)

lemma b29_qInv_attained [Finite P] (hp : p.Prime) :
    ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P := by
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨H, hH⟩ := Nat.sSup_mem hs (b29_rankSet_bddAbove hp)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c})
    ⟨maxCost p H, H, hH, rfl⟩

/-! ### The shift groups `𝒟(L, N)` of Lp5b §2 / §4 -/

/-- `shiftGrp L N = {σ ∈ Aut P | g⁻¹σ(g) ∈ L ∀ g, σ|_L = id, n⁻¹σ(n) ∈ Z(P) ∀ n ∈ N}`.
`shiftGrp M M` is the group `D_M` of Lp5b §4; `shiftGrp L N` with `L = Z(N)[p]` is the group `𝒟`
of Lp5b §2; `shiftGrp L₀ M` is the normal-maximum construction of Lp5b §2 (rev1). -/
def shiftGrp (L N : Subgroup P) : Subgroup (MulAut P) where
  carrier := {σ | (∀ g, g⁻¹ * σ g ∈ L) ∧ (∀ l ∈ L, σ l = l) ∧ ∀ n ∈ N, n⁻¹ * σ n ∈ center P}
  one_mem' := by
    refine ⟨fun g => ?_, fun l _ => rfl, fun n _ => ?_⟩
    · simp [MulAut.one_apply]
    · simp [MulAut.one_apply, one_mem]
  mul_mem' := by
    rintro σ τ ⟨hσ1, hσ2, hσ3⟩ ⟨hτ1, hτ2, hτ3⟩
    have key : ∀ g, (σ * τ) g = σ g * (g⁻¹ * τ g) := by
      intro g
      rw [MulAut.mul_apply, show σ (τ g) = σ (g * (g⁻¹ * τ g)) by rw [mul_inv_cancel_left],
        map_mul, hσ2 _ (hτ1 g)]
    refine ⟨fun g => ?_, fun l hl => ?_, fun n hn => ?_⟩
    · rw [key, ← mul_assoc]; exact mul_mem (hσ1 g) (hτ1 g)
    · rw [MulAut.mul_apply, hτ2 l hl, hσ2 l hl]
    · rw [key, ← mul_assoc]; exact mul_mem (hσ3 n hn) (hτ3 n hn)
  inv_mem' := by
    rintro (σ : MulAut P) ⟨hσ1, hσ2, hσ3⟩
    have hfix : ∀ l ∈ L, σ⁻¹ l = l := by
      intro l hl
      rw [MulAut.inv_apply, MulEquiv.symm_apply_eq]
      exact (hσ2 l hl).symm
    refine ⟨fun g => ?_, hfix, fun n hn => ?_⟩
    · have h := hσ1 (σ⁻¹ g)
      rw [MulAut.apply_inv_self] at h
      have : g⁻¹ * σ⁻¹ g = ((σ⁻¹ g)⁻¹ * g)⁻¹ := by group
      rw [this]; exact inv_mem h
    · set c := n⁻¹ * σ n with hc
      have hcL : c ∈ L := hσ1 n
      have hσn : σ n = n * c := by rw [hc, mul_inv_cancel_left]
      have : σ⁻¹ n = n * c⁻¹ := by
        rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, map_mul, hσn, map_inv, hσ2 c hcL]
        group
      rw [this, inv_mul_cancel_left]
      exact inv_mem (hσ3 n hn)

/-! ### Sorried sub-leaves -/

/-- **Lp5b §1 (2)** (central automorphisms `Hom(P/Φ, S)`): for a nonabelian `p`-group with
`S = Z(P)[p] ≤ Φ(P)` the central automorphisms `x ↦ x·f(x)`, `f ∈ Hom(P/Φ(P), S)`, form an
elementary abelian subgroup of `Aut P` of order `|S|^d > |S|` (`d = d(P) ≥ 2`). -/
lemma b29_central_shifts [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hnc : ¬ IsMulCommutative P) (hS : SLeFrat p P) :
    ∃ E : Subgroup (MulAut P), IsElemAb p E ∧ sCard p P < Nat.card E := by
  sorry

/-- **L2p4 §3 (fixed point)**: a `p`-group of automorphisms acting on the elementary abelian
characteristic `M`, with `M ∩ Z(P) < M`, fixes a hyperplane of `M` containing `M ∩ Z(P)`. -/
lemma b29_invariant_hyperplane [Finite P] (hp : p.Prime) (hA : IsPGroup p (MulAut P))
    {M : Subgroup P} (hM : IsElemAb p M) (hMc : M.Characteristic) (hMz : ¬ M ≤ center P) :
    ∃ L0 : Subgroup P, L0.Characteristic ∧ L0 ≤ M ∧ M ⊓ center P ≤ L0 ∧
      Nat.card M = p * Nat.card L0 := by
  sorry

/-- **Lp5b §2 normal-maximum construction (rev1 patch `h₀ ≤ 1`) / L2p4 (4)–(6), `e = 1`**:
for a normal maximum `M` and a normal hyperplane `L₀ ⊇ M ∩ Z(P)` of `M`, the automorphisms
`g ↦ g·f(g)` (`f : P → L₀`, trivial on `L₀`, central on `M`) number at least `p^{a(P)}`. -/
lemma b29_normalMax_count [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M L0 : Subgroup P} (hM : IsMaximum p M) (hMn : M.Normal) (hL : L0 ≤ M) (hLn : L0.Normal)
    (hZ : M ⊓ center P ≤ L0) (hcard : Nat.card M = p * Nat.card L0) :
    p ^ eaRank p P ≤ Nat.card (shiftGrp L0 M) := by
  sorry

/-- **Lp5b §2 / §4** (shift groups are elementary abelian): if `L` is elementary abelian then
`σ(g) = g·a(g)` with `a(g) ∈ L` fixed by every element, so `στ(g) = g·a(g)·b(g)` and
`σ^k(g) = g·a(g)^k`. -/
lemma b29_shiftGrp_elemAb {L N : Subgroup P} (hL : IsElemAb p L) :
    IsElemAb p (shiftGrp L N) := by
  sorry

/-- **Lp5b §2** (normality): conjugating by `φ ∈ Aut P` preserves the three defining conditions
when `L`, `N` are characteristic. -/
lemma b29_shiftGrp_normal {L N : Subgroup P} (hL : L.Characteristic) (hN : N.Characteristic) :
    (shiftGrp L N).Normal := by
  sorry

/-- **Lp5b §3, case `m = 1`** (L2p4 (6) with `N ≠ M`; Lp5b §2 realisation rule (3)): for a cost-`q`
maximum `M` with `⟨M^P⟩ = N` characteristic and nonabelian there is a characteristic elementary
abelian `L` (namely `Z(N)[p]`) with `|Inn_M · 𝒟(L,N)| ≥ p^{a(P)}`. -/
lemma b29_mOne_count [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {N M : Subgroup P} (hNc : N.Characteristic) (hab : ⁅N, N⁆ ≠ ⊥) (hM : IsMaximum p M)
    (hq : maxCost p M = qInv p P) (hcl : normalClosure (M : Set P) = N) :
    ∃ L : Subgroup P, L.Characteristic ∧ IsElemAb p L ∧
      p ^ eaRank p P ≤ Nat.card ↥(M.map MulAut.conj ⊔ shiftGrp L N) := by
  sorry

/-- **Lp5b §3 inequality (1)** (commutator of `Inn_N · 𝒟`): `𝒟(L,N)` is abelian and centralises
`Inn_N`, so `(Inn_N 𝒟)' = (Inn_N)' = Inn_{N'}`. -/
lemma b29_mOne_commutator {L N : Subgroup P} (hL : IsElemAb p L) :
    ⁅N.map MulAut.conj ⊔ shiftGrp L N, N.map MulAut.conj ⊔ shiftGrp L N⁆ ≤
      (⁅N, N⁆).map MulAut.conj := by
  sorry

/-- **Lp5b §3, case `m ≥ 2`**: if the minimal characteristic `N` carrying a cost-`q` maximum `M`
is not `⟨M^P⟩`, then `Inn_N` is an elementary abelian subgroup of `Aut P` of order `≥ p^{a(P)}`
(hence a normal maximum of `Aut P`). -/
lemma b29_mTwo_step [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {N M : Subgroup P} (hNc : N.Characteristic)
    (hmin : ∀ N' : Subgroup P, N'.Characteristic → N' ≤ N →
      (∃ M' : Subgroup P, IsMaximum p M' ∧ maxCost p M' = qInv p P ∧ M' ≤ N') → N' = N)
    (hM : IsMaximum p M) (hq : maxCost p M = qInv p P) (hMN : M ≤ N) (hab : ⁅N, N⁆ ≠ ⊥)
    (hcl : normalClosure (M : Set P) ≠ N) :
    IsElemAb p (N.map MulAut.conj) ∧ p ^ eaRank p P ≤ Nat.card (N.map MulAut.conj) := by
  sorry

/-- **Lp5b §3** (inner automorphisms lose the centre): a nontrivial normal subgroup `K` of a
finite `p`-group meets `Z(P)` nontrivially, so `|Inn_K| = |K : K ∩ Z(P)| < |K|`. -/
lemma b29_conj_card_lt [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {K : Subgroup P}
    [K.Normal] (hK : K ≠ ⊥) : Nat.card (K.map MulAut.conj) < Nat.card K := by
  sorry

/-- **Lp5b §3** (`N` abelian ⇒ its maxima are characteristic): for `σ ∈ Aut P`, `M·σ(M) ≤ N` is
elementary abelian, so by maximality `σ(M) = M`. -/
lemma b29_char_of_abelian [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {N M : Subgroup P}
    (hNc : N.Characteristic) (hab : ⁅N, N⁆ = ⊥) (hM : IsMaximum p M) (hMN : M ≤ N) :
    M.Characteristic := by
  sorry

/-- **Lp5b §4, `r ≥ 2` paragraph**: two distinct normal maxima give (via the central shifts of §1
and `D_M`) an elementary abelian subgroup of `Aut P` of order `≥ p^{a+r-1}`. -/
lemma b29_two_normalMax_rank [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B) (hne : B ≠ M)
    (hr : p < sCard p P) :
    ∃ E : Subgroup (MulAut P), IsElemAb p E ∧ p ^ eaRank p P * sCard p P ≤ p * Nat.card E := by
  sorry

/-- **Lp5b §2 realisation rule for `N₀ = MB`**: a second normal maximum `B ≠ M` contains an
element `y` not centralising `M` with `[M, y] ≤ Z(P)`. -/
lemma b29_realizer_in_B [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B) (hne : B ≠ M)
    (hC : M < centralizer (M : Set P)) :
    ∃ y ∈ B, y ∉ centralizer (M : Set P) ∧ ∀ m ∈ M, m * y * m⁻¹ * y⁻¹ ∈ center P := by
  sorry

/-- **Lp5b §4 freeness (4) + §1 splitting lemma**: every `σ ∈ D_M` moves such a `y` by an inner
automorphism from `M`: `σ(y) = y^m` for some `m ∈ M`. -/
lemma b29_free_norm_kernel [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B) (hne : B ≠ M)
    (hC : M < centralizer (M : Set P)) {y : P} (hyB : y ∈ B)
    (hy : y ∉ centralizer (M : Set P)) (hyc : ∀ m ∈ M, m * y * m⁻¹ * y⁻¹ ∈ center P)
    {σ : MulAut P} (hσ : σ ∈ shiftGrp M M) : ∃ m ∈ M, σ y = m * y * m⁻¹ := by
  sorry

/-- **Lp5b §4 (4)** (`dim D_M = a`): for a normal maximum `M` with `C_P(M) > M`,
`|D_M| ≥ p^{a(P)}`. -/
lemma b29_DM_count [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M : Subgroup P} (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    p ^ eaRank p P ≤ Nat.card (shiftGrp M M) := by
  sorry

/-! ### Proved glue -/

lemma b29_card_le_rank [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {H : Subgroup P}
    (hH : IsElemAb p H) : Nat.card H ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup H).exists_card_eq
  have hle : k ≤ eaRank p P := le_csSup (b29_rankSet_bddAbove (P := P) hp) ⟨H, hH, hk⟩
  rw [hk]; exact pow_le_pow_right₀ hp.one_lt.le hle

lemma b29_elemAb_mono {H K : Subgroup P} (hHK : H ≤ K) (hK : IsElemAb p K) : IsElemAb p H :=
  ⟨fun x hx y hy => hK.1 x (hHK hx) y (hHK hy), fun x hx => hK.2 x (hHK hx)⟩

lemma b29_elemAb_sup {H K : Subgroup P} (hH : IsElemAb p H) (hK : IsElemAb p K)
    (hc : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) : IsElemAb p (H ⊔ K) := by
  have h1 : H ⊔ K ≤ centralizer (H : Set P) := sup_le
    (fun x hx => mem_centralizer_iff.mpr fun h hh => hH.1 h hh x hx)
    (fun x hx => mem_centralizer_iff.mpr fun h hh => hc h hh x hx)
  have h2 : H ⊔ K ≤ centralizer (K : Set P) := sup_le
    (fun x hx => mem_centralizer_iff.mpr fun h hh => (hc x hx h hh).symm)
    (fun x hx => mem_centralizer_iff.mpr fun h hh => hK.1 h hh x hx)
  have h3 : H ⊔ K ≤ centralizer ((H ⊔ K : Subgroup P) : Set P) :=
    sup_le (le_centralizer_iff.mp h1) (le_centralizer_iff.mp h2)
  have comm : ∀ x ∈ H ⊔ K, ∀ y ∈ H ⊔ K, x * y = y * x :=
    fun x hx y hy => (mem_centralizer_iff.mp (h3 hy) x hx)
  refine ⟨comm, ?_⟩
  have hcl : closure ((H : Set P) ∪ K) = H ⊔ K := by
    rw [Subgroup.closure_union, closure_eq, closure_eq]
  intro x hx
  rw [← hcl] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => rcases hx with hx | hx; exacts [hH.2 x hx, hK.2 x hx]
  | one => exact one_pow _
  | mul x y hx hy ix iy =>
    rw [(Commute.mul_pow (comm x (hcl ▸ hx) y (hcl ▸ hy))), ix, iy, one_mul]
  | inv x _ ix => rw [inv_pow, ix, inv_one]

lemma b29_zpowers_elemAb {Q : Type} [Group Q] {t : Q} (ht : t ^ p = 1) :
    IsElemAb p (zpowers t) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨b, rfl⟩ := mem_zpowers_iff.mp hy
    exact (Commute.zpow_zpow_self t a b).eq
  · obtain ⟨a, rfl⟩ := mem_zpowers_iff.mp hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]

lemma b29_elemAb_map {Q : Type} [Group Q] (f : P →* Q) {H : Subgroup P} (hH : IsElemAb p H) :
    IsElemAb p (H.map f) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    rw [← map_mul, ← map_mul, hH.1 a ha b hb]
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    rw [← map_pow, hH.2 a ha, map_one]

lemma b29_qInv_eq_zero {Q : Type} [Group Q] {M : Subgroup Q} (hM : IsNormalMax p M) :
    qInv p Q = 0 := by
  have : M.Normal := hM.2
  have hc : maxCost p M = 0 := by
    have hb : ⁅M, M⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
      (fun x hx => mem_centralizer_iff.mpr fun h hh => hM.1.1.1 h hh x hx)
    unfold maxCost
    rw [normalClosure_eq_self, hb, card_bot, Nat.log_one_right]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨M, hM.1, hc⟩)

lemma b29_conj_conj (σ : MulAut P) (x : P) :
    σ * MulAut.conj x * σ⁻¹ = MulAut.conj (σ x) := by
  ext g
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

lemma b29_conj_comm_of_central (σ : MulAut P) {x : P} (hx : x⁻¹ * σ x ∈ center P) :
    MulAut.conj x * σ = σ * MulAut.conj x := by
  have hc := mem_center_iff.mp hx
  have hσx : σ x = x * (x⁻¹ * σ x) := by rw [mul_inv_cancel_left]
  ext g
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul,
    map_inv, hσx, mul_assoc x _ (σ g), ← hc (σ g)]
  group

lemma b29_mem_of_char {N : Subgroup P} (hN : N.Characteristic) (σ : MulAut P) {n : P}
    (hn : n ∈ N) : σ n ∈ N :=
  (characteristic_iff_map_le.mp hN σ) (mem_map_of_mem σ.toMonoidHom hn)

lemma b29_conjMap_normal {N : Subgroup P} (hN : N.Characteristic) :
    (N.map MulAut.conj).Normal := by
  refine ⟨fun a ha σ => ?_⟩
  obtain ⟨n, hn, rfl⟩ := mem_map.mp ha
  rw [b29_conj_conj]
  exact mem_map_of_mem _ (b29_mem_of_char hN σ hn)

lemma b29_log_lt {Q R : Type} [Group Q] [Group R] [Finite Q] [Finite R] (hp : p.Prime)
    (hQ : IsPGroup p Q) (hR : IsPGroup p R) {H : Subgroup Q} {K : Subgroup R}
    (h : Nat.card H < Nat.card K) : Nat.log p (Nat.card H) < Nat.log p (Nat.card K) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hQ.to_subgroup H).exists_card_eq
  obtain ⟨j, hj⟩ := (hR.to_subgroup K).exists_card_eq
  rw [hk, hj] at h ⊢
  rw [Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt]
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h

lemma b29_exists_minChar [Finite P] (hp : p.Prime) :
    ∃ N : Subgroup P, N.Characteristic ∧
      (∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P ∧ M ≤ N) ∧
      ∀ N' : Subgroup P, N'.Characteristic → N' ≤ N →
        (∃ M' : Subgroup P, IsMaximum p M' ∧ maxCost p M' = qInv p P ∧ M' ≤ N') → N' = N := by
  classical
  have hex : ∃ n, ∃ N : Subgroup P, (N.Characteristic ∧
      ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P ∧ M ≤ N) ∧ Nat.card N = n := by
    obtain ⟨M, hM, hc⟩ := b29_qInv_attained (P := P) hp
    exact ⟨_, ⊤, ⟨inferInstance, M, hM, hc, le_top⟩, rfl⟩
  obtain ⟨N, hN, hNc⟩ := Nat.find_spec hex
  refine ⟨N, hN.1, hN.2, fun N' h1 h2 h3 => ?_⟩
  apply eq_of_le_of_card_ge h2
  rw [hNc]
  exact Nat.find_min' hex ⟨N', ⟨h1, h3⟩, rfl⟩

/-- A characteristic maximum yields a normal maximum of `Aut P` (Lp5b §2, normal-maximum
construction, assembled from leaves 1–5). -/
lemma b29_normalMax_of_char [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M : Subgroup P} (hM : IsMaximum p M) (hMc : M.Characteristic) :
    ∃ X : Subgroup (MulAut P), IsNormalMax p X := by
  have hP := hE.1
  have hA := hE.2.1
  have hrk := hE.2.2.2
  have hMz : ¬ M ≤ center P := by
    intro hMz
    obtain ⟨E, hEe, hEc⟩ := b29_central_shifts hp hP hE.2.2.1 hS
    have h1 : Nat.card E ≤ p ^ eaRank p P := hrk ▸ b29_card_le_rank hp hA hEe
    have h2 : Nat.card M ≤ sCard p P := by
      unfold sCard
      exact Nat.card_le_card_of_injective
        (fun x : M => (⟨x.1, hMz x.2, hM.1.2 x.1 x.2⟩ : {z : P // z ∈ center P ∧ z ^ p = 1}))
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    rw [hM.2] at h2
    omega
  obtain ⟨L0, hL0c, hL0M, hZ, hcard⟩ := b29_invariant_hyperplane hp hA hM.1 hMc hMz
  have := hMc
  have := hL0c
  have hcnt := b29_normalMax_count hp hE hS hM inferInstance hL0M inferInstance hZ hcard
  have hX : IsElemAb p (shiftGrp L0 M) := b29_shiftGrp_elemAb (b29_elemAb_mono hL0M hM.1)
  refine ⟨shiftGrp L0 M, ⟨hX, ?_⟩, b29_shiftGrp_normal hL0c hMc⟩
  rw [hrk]
  exact le_antisymm (hrk ▸ b29_card_le_rank hp hA hX) hcnt

end ClusterB

section Leaves
variable {p : ℕ} {P : Type} [Group P]

theorem q_mono [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  have hP := hE.1
  have hA := hE.2.1
  have hrk := hE.2.2.2
  obtain ⟨N, hNc, ⟨M, hM, hMq, hMN⟩, hmin⟩ := b29_exists_minChar (P := P) hp
  have := hNc
  by_cases hab : ⁅N, N⁆ = ⊥
  · obtain ⟨X, hX⟩ := b29_normalMax_of_char hp hE hS hM
      (b29_char_of_abelian hp hP hNc hab hM hMN)
    rw [b29_qInv_eq_zero hX]; exact Nat.zero_le _
  by_cases hcl : normalClosure (M : Set P) = N
  · obtain ⟨L, hLc, hLe, hcnt⟩ := b29_mOne_count hp hE hS hNc hab hM hMq hcl
    have := hLc
    set X := M.map MulAut.conj ⊔ shiftGrp L N with hXdef
    set Y := N.map MulAut.conj ⊔ shiftGrp L N with hYdef
    have hXe : IsElemAb p X := by
      refine b29_elemAb_sup (b29_elemAb_map _ hM.1) (b29_shiftGrp_elemAb hLe) ?_
      intro x hx σ hσ
      obtain ⟨m, hm, rfl⟩ := mem_map.mp hx
      exact b29_conj_comm_of_central σ (hσ.2.2 m (hMN hm))
    have hXm : IsMaximum p X := ⟨hXe, by
      rw [hrk]; exact le_antisymm (hrk ▸ b29_card_le_rank hp hA hXe) hcnt⟩
    have hYn : Y.Normal := by
      have := b29_conjMap_normal hNc
      have := b29_shiftGrp_normal hLc hNc
      exact Subgroup.sup_normal _ _
    have hXY : normalClosure (X : Set (MulAut P)) ≤ Y :=
      normalClosure_le_normal (sup_le_sup_right (map_mono hMN) _)
    have hcomm : ⁅normalClosure (X : Set (MulAut P)), normalClosure (X : Set (MulAut P))⁆ ≤
        (⁅N, N⁆).map MulAut.conj :=
      (commutator_mono hXY hXY).trans (b29_mOne_commutator hLe)
    have h1 : qInv p (MulAut P) ≤ maxCost p X := Nat.sInf_le ⟨X, hXm, rfl⟩
    have h2 : maxCost p X ≤ Nat.log p (Nat.card ((⁅N, N⁆).map MulAut.conj)) :=
      Nat.log_mono_right (card_le_of_le hcomm)
    have h3 : Nat.log p (Nat.card ((⁅N, N⁆).map MulAut.conj)) < Nat.log p (Nat.card ↥⁅N, N⁆) :=
      b29_log_lt hp hA hP (b29_conj_card_lt hp hP hab)
    have h4 : qInv p P = Nat.log p (Nat.card ↥⁅N, N⁆) := by
      rw [← hMq]; unfold maxCost; rw [hcl]
    omega
  · obtain ⟨hXe, hcnt⟩ := b29_mTwo_step hp hE hS hNc hmin hM hMq hMN hab hcl
    have hX : IsNormalMax p (N.map MulAut.conj) :=
      ⟨⟨hXe, by rw [hrk]; exact le_antisymm (hrk ▸ b29_card_le_rank hp hA hXe) hcnt⟩,
        b29_conjMap_normal hNc⟩
    rw [b29_qInv_eq_zero hX]; exact Nat.zero_le _

theorem normal_max_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (h : p < sCard p P ∨ M < centralizer (M : Set P)) : B = M := by
  have hA := hE.2.1
  have hrk := hE.2.2.2
  by_contra hne
  rcases h with hr | hC
  · obtain ⟨E, hEe, hEc⟩ := b29_two_normalMax_rank hp hE hS hM hB hne hr
    have h1 : Nat.card E ≤ p ^ eaRank p P := hrk ▸ b29_card_le_rank hp hA hEe
    have hpos : 0 < p ^ eaRank p P := pow_pos hp.pos _
    have h2 : p ^ eaRank p P * sCard p P ≤ p ^ eaRank p P * p := by
      calc p ^ eaRank p P * sCard p P ≤ p * Nat.card E := hEc
        _ ≤ p * p ^ eaRank p P := Nat.mul_le_mul_left _ h1
        _ = p ^ eaRank p P * p := mul_comm _ _
    have := Nat.le_of_mul_le_mul_left h2 hpos
    omega
  · obtain ⟨y, hyB, hyC, hyc⟩ := b29_realizer_in_B hp hE hS hM hB hne hC
    have hyp : y ^ p = 1 := hB.1.1.2 y hyB
    set D := shiftGrp M M with hD
    have hDe : IsElemAb p D := b29_shiftGrp_elemAb hM.1.1
    have hcomm : ∀ σ ∈ D, MulAut.conj y * σ = σ * MulAut.conj y := by
      intro σ hσ
      obtain ⟨m, hm, hσy⟩ := b29_free_norm_kernel hp hE hS hM hB hne hC hyB hyC hyc hσ
      apply b29_conj_comm_of_central
      have hc := mem_center_iff.mp (hyc m hm)
      have : m * y * m⁻¹ = (m * y * m⁻¹ * y⁻¹) * y := by group
      rw [hσy, this, ← hc y, inv_mul_cancel_left]
      exact hyc m hm
    have htp : MulAut.conj y ^ p = 1 := by rw [← map_pow, hyp, map_one]
    have hHe : IsElemAb p (D ⊔ zpowers (MulAut.conj y)) := by
      refine b29_elemAb_sup hDe (b29_zpowers_elemAb htp) ?_
      intro x hx z hz
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
      have hxc : Commute x (MulAut.conj y) := (hcomm x hx).symm
      exact (hxc.zpow_right k).eq
    have hDH : D = D ⊔ zpowers (MulAut.conj y) := by
      apply eq_of_le_of_card_ge le_sup_left
      exact (hrk ▸ b29_card_le_rank hp hA hHe).trans (b29_DM_count hp hE hS hM hC)
    have hyD : MulAut.conj y ∈ D := by
      rw [hDH]; exact mem_sup_right (mem_zpowers _)
    apply hyC
    refine mem_centralizer_iff.mpr fun l hl => ?_
    have h1 : MulAut.conj y l = l := hyD.2.1 l hl
    rw [MulAut.conj_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm

end Leaves

end PG

end MO27861Skel
