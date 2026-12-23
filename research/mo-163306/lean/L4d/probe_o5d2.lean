import Mathlib

/-!
Minimum-witness tree for MathOverflow 163306. The labels and sources are those of
`CASETREE.md`, with paths relative to `research/mo-163306` except that `L2/` and
`L3/` refer to `lean/L2/` and `lean/L3/`. OPEN leaves are mathematical gaps;
the remaining placeholders require formalisation.
-/

namespace OMA.Sk163306

def MainStmt : Prop := ∃ (P : Type) (_ : Group P) (_ : Finite P) (M N : Subgroup P)
    (_ : M.Normal) (_ : N.Normal),
    IsPGroup 2 P ∧
    Nonempty (M ≃* N) ∧
    Nonempty (P ⧸ M ≃* Multiplicative (ZMod 4)) ∧
    Nonempty (P ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)

abbrev Four := Multiplicative (ZMod 4)
abbrev Klein := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

structure Witness (P : Type) [Group P] [Finite P] where
  M : Subgroup P
  N : Subgroup P
  normalM : M.Normal
  normalN : N.Normal
  two : IsPGroup 2 P
  iso : Nonempty (M ≃* N)
  cyclic : Nonempty (P ⧸ M ≃* Four)
  klein : Nonempty (P ⧸ N ≃* Klein)
  overIso : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)

attribute [instance] Witness.normalM Witness.normalN

variable {P : Type} [Group P] [Finite P]

def IsMinWitness (_w : Witness P) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q < Nat.card P → Witness Q → False


def Witness.Intermediate (w : Witness P) (G : Subgroup P) : Prop :=
  w.N < G ∧ G < ⊤

omit [Finite P] in
private theorem quotient_map {A : Type} [Group A] (X : Subgroup P) [X.Normal]
    (e : P ⧸ X ≃* A) :
    ∃ f : P →* A, Function.Surjective f ∧ ∀ x, f x = 1 ↔ x ∈ X :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' X),
    e.surjective.comp (QuotientGroup.mk'_surjective X),
    fun x => e.map_eq_one_iff.trans (QuotientGroup.eq_one_iff x)⟩


noncomputable section

/-- An isomorphism-invariant subgroup rule, evaluated on the abstract group first. -/
structure Rule where
  obj : (G : Type) → [Group G] → [Finite G] → Subgroup G
  transport : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H),
    (obj G).map e.toMonoidHom = obj H

namespace Rule

def inside (A : Rule) (X : Subgroup P) : Subgroup P := (A.obj X).map X.subtype

theorem inside_le (A : Rule) (X : Subgroup P) : A.inside X ≤ X :=
  Subgroup.map_subtype_le _

theorem card_inside (A : Rule) {X Y : Subgroup P} (e : X ≃* Y) :
    Nat.card (A.inside X) = Nat.card (A.inside Y) := by
  unfold inside
  rw [Subgroup.card_map_of_injective X.subtype_injective,
    Subgroup.card_map_of_injective Y.subtype_injective, ← A.transport e,
    Subgroup.card_map_of_injective e.injective]

theorem inside_normal (A : Rule) (X : Subgroup P) [X.Normal] : (A.inside X).Normal := by
  constructor
  intro y hy g
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  let e : X ≃* X := MulAut.conjNormal g
  have he : e x ∈ A.obj X := by
    rw [← A.transport e]
    exact ⟨x, hx, rfl⟩
  exact Subgroup.mem_map.mpr ⟨e x, he, MulAut.conjNormal_apply g x⟩

private theorem inside_subgroupOf (A : Rule) (X : Subgroup P) :
    (A.inside X).subgroupOf X = A.obj X := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact X.subtype_injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private def quotientImage (J X : Subgroup P) [J.Normal] :
    X ⧸ J.subgroupOf X ≃* X.map (QuotientGroup.mk' J) := by
  let f := QuotientGroup.mk' J
  have ker : (f.subgroupMap X).ker = J.subgroupOf X := by
    ext x
    change f.subgroupMap X x = 1 ↔ (x : P) ∈ J
    rw [← Subtype.coe_inj]
    exact QuotientGroup.eq_one_iff (x : P)
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (f.subgroupMap_surjective X))

theorem image_iso (A : Rule) {J X Y : Subgroup P} [J.Normal]
    (hX : A.inside X = J) (hY : A.inside Y = J) (e : X ≃* Y) :
    Nonempty (X.map (QuotientGroup.mk' J) ≃* Y.map (QuotientGroup.mk' J)) := by
  have he : (J.subgroupOf X).map e.toMonoidHom = J.subgroupOf Y := by
    rw [show J.subgroupOf X = A.obj X from hX ▸ A.inside_subgroupOf X,
      show J.subgroupOf Y = A.obj Y from hY ▸ A.inside_subgroupOf Y]
    exact A.transport e
  exact ⟨(quotientImage J X).symm.trans
    ((QuotientGroup.congr _ _ e he).trans (quotientImage J Y))⟩

end Rule

def elementaryCenter (G : Type) [Group G] : Subgroup G where
  carrier := {x | x ∈ Subgroup.center G ∧ x ^ 2 = 1}
  one_mem' := ⟨(Subgroup.center G).one_mem, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx, px⟩ ⟨hy, py⟩
    have h : Commute x y := Subgroup.mem_center_iff.mp hy x
    exact ⟨(Subgroup.center G).mul_mem hx hy, by rw [h.mul_pow, px, py, mul_one]⟩
  inv_mem' := by
    rintro x ⟨hx, px⟩
    exact ⟨(Subgroup.center G).inv_mem hx, by rw [inv_pow, px, inv_one]⟩

private theorem elementaryCenter_map {G H : Type} [Group G] [Group H]
    (e : G ≃* H) {z : G} (hz : z ∈ elementaryCenter G) : e z ∈ elementaryCenter H := by
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [← map_pow, hz.2, map_one]⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz.1 y]

def centerRule : Rule where
  obj G _ _ := elementaryCenter G
  transport := by
    intro G H _ _ _ _ e
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact elementaryCenter_map e hx
    · intro y hy
      exact ⟨e.symm y, elementaryCenter_map e.symm hy, e.apply_symm_apply y⟩

abbrev B (X : Subgroup P) := centerRule.inside X

theorem mem_B {X : Subgroup P} {z : P} :
    z ∈ B X ↔ z ∈ X ∧ z ^ 2 = 1 ∧ z ∈ Subgroup.centralizer (X : Set P) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ elementaryCenter X at hx
    refine ⟨x.property, ?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
    · rw [← map_pow, hx.2, map_one]
    · intro y hy
      exact congrArg X.subtype (Subgroup.mem_center_iff.mp hx.1 ⟨y, hy⟩)
  · rintro ⟨hz, hp, hc⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change (⟨z, hz⟩ : X) ∈ elementaryCenter X
    refine ⟨Subgroup.mem_center_iff.mpr ?_, Subtype.ext ?_⟩
    · intro y
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hc y y.property)
    · rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact hp


namespace Witness

abbrev D (w : Witness P) := w.M ⊓ w.N
abbrev U (w : Witness P) := B w.M
abbrev W (w : Witness P) := B w.N
abbrev R (_w : Witness P) := B (⊤ : Subgroup P)
abbrev SD (w : Witness P) := B w.D
abbrev fixed (w : Witness P) (G : Subgroup P) :=
  w.W ⊓ Subgroup.centralizer (G : Set P)

def r (w : Witness P) := Nat.log 2 (w.R.relIndex w.W)
def s (w : Witness P) := Nat.log 2 (w.U.relIndex w.SD)

-- Taking the maximum avoids choosing a preferred line. The indices agree on the
-- three lines by F8/F11 for d, and F17 in the branch where b is used.
def lineMax (w : Witness P) (f : Subgroup P → ℕ) : ℕ := by
  classical
  let _ := Fintype.ofFinite {G : Subgroup P // w.Intermediate G}
  exact Finset.univ.sup fun G : {G : Subgroup P // w.Intermediate G} => f G.val

theorem le_lineMax (w : Witness P) (f : Subgroup P → ℕ) {G : Subgroup P}
    (h : w.Intermediate G) : f G ≤ w.lineMax f := by
  classical
  let _ := Fintype.ofFinite {G : Subgroup P // w.Intermediate G}
  exact Finset.le_sup (f := fun G : {G : Subgroup P // w.Intermediate G} => f G.val)
    (Finset.mem_univ ⟨G, h⟩)

theorem lineMax_le (w : Witness P) (f : Subgroup P → ℕ) (n : ℕ)
    (h : ∀ G, w.Intermediate G → f G ≤ n) : w.lineMax f ≤ n := by
  unfold lineMax
  exact Finset.sup_le fun G _ => h _ G.property

def d (w : Witness P) := w.lineMax fun G => Nat.log 2 ((w.fixed G).relIndex w.W)

theorem indexM (w : Witness P) : w.M.index = 4 := by
  rw [Subgroup.index_eq_card, Nat.card_congr w.cyclic.some.toEquiv]
  exact Nat.card_zmod 4

theorem indexN (w : Witness P) : w.N.index = 4 := by
  rw [Subgroup.index_eq_card, Nat.card_congr w.klein.some.toEquiv, Nat.card_prod]
  change Nat.card (ZMod 2) * Nat.card (ZMod 2) = 4
  rw [Nat.card_zmod]


theorem square_outside (w : Witness P) (h : w.M ⊔ w.N = ⊤) :
    ∃ x ∈ w.N, x ^ 2 ∉ w.M := by
  obtain ⟨a, ha, ka⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨u, hu⟩ : ∃ u : Four, u ^ 2 ≠ 1 := by decide
  obtain ⟨x, hx⟩ := ha u
  obtain ⟨m, hm, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ w.M ⊔ w.N by rw [h]; exact Subgroup.mem_top x)
  rw [map_mul, (ka _).mpr hm, one_mul] at hx
  refine ⟨n, hn, fun hmem => hu ?_⟩
  rw [← hx, ← map_pow]
  exact (ka _).mpr hmem


end Witness

namespace Escape

set_option linter.unusedSectionVars false
open Subgroup
open scoped commutatorElement

/-! H3.2. The intersection `L` of the largest elementary abelian subgroups
is intrinsic. To bound their order on every line it suffices to bound it on
one line not containing z, then transport the bound by isomorphism. -/

variable {X Y A H : Subgroup P} {x y z : P}

def El (X : Subgroup P) := ∀ x ∈ X, x ^ 2 = (1 : P)

theorem El.comm (h : El X) (hx : x ∈ X) (hy : y ∈ X) : x * y = y * x := by
  have inv {a : P} (ha : a ∈ X) : a⁻¹ = a :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h _ ha)
  rw [← inv (X.mul_mem hx hy), mul_inv_rev, inv hx, inv hy]


variable {Q : Type} [Group Q] [Finite Q]

theorem el_map (f : P →* Q) (h : El A) : El (A.map f) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [← map_pow, h a ha, map_one]

theorem el_sub (h : El A) : El (A.subgroupOf X) := by
  intro a ha
  exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact h a ha)


variable {w : Witness P} {u : P}

theorem even_part (hu : u ∉ w.M) (hu2 : u ^ 2 = 1) (hx : x ^ 2 ∈ w.M) :
    x ∈ w.M ∨ x*u ∈ w.M := by
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  rw [← ka, ← ka, map_mul]
  exact (by decide : ∀ i j : Four, i ≠ 1 → i ^ 2 = 1 → j ^ 2 = 1 → j = 1 ∨ j*i = 1)
    (a u) (a x) (mt (ka _).mp hu) (by rw [← map_pow, hu2, map_one])
    (by rw [← map_pow]; exact (ka _).mpr hx)


theorem rule_mem (A : Rule) (e : X ≃* Y) (x : X) :
    (e x : P) ∈ A.inside Y ↔ (x : P) ∈ A.inside X := by
  change e x ∈ (A.inside Y).subgroupOf Y ↔ x ∈ (A.inside X).subgroupOf X
  rw [A.inside_subgroupOf, A.inside_subgroupOf, ← A.transport e, mem_map_equiv, e.symm_apply_apply]

end Escape

private theorem rel_ne_zero (X Y : Subgroup P) : X.relIndex Y ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := X.subgroupOf Y)


omit [Finite P] in
private theorem rel_inf_of_le {X Y Z : Subgroup P} (h : Z ≤ Y) :
    (X ⊓ Y).relIndex Z = X.relIndex Z := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_eq_right.mpr h,
    Subgroup.relIndex_eq_one.mpr h, mul_one]


def Witness.Rank (w : Witness P) (i j : ℕ) := w.r = i ∧ w.d = j

namespace CD

variable {Q : Type} [Group Q] [Finite Q]

def weight (X : Subgroup P) := Nat.card X * Nat.card (Subgroup.centralizer (X : Set P))

def MaximalWeight (X : Subgroup P) : Prop := ∀ Y : Subgroup P, weight Y ≤ weight X

def greatest (G : Type) [Group G] [Finite G] : Subgroup G :=
  ⨆ X : Subgroup G, ⨆ _ : MaximalWeight X, X

omit [Finite P] [Finite Q] in
theorem map_centralizer (e : P ≃* Q) (X : Subgroup P) :
    (Subgroup.centralizer (X : Set P)).map e.toMonoidHom =
      Subgroup.centralizer (X.map e.toMonoidHom : Set Q) := by
  ext y
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    apply e.symm.injective
    rw [map_mul, map_mul]
    change e.symm (e x) * _ = _ * e.symm (e x)
    rw [e.symm_apply_apply]
    exact h _ hx
  · intro h x hx
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact h _ ⟨x, hx, rfl⟩

omit [Finite P] [Finite Q] in
theorem weight_map (e : P ≃* Q) (X : Subgroup P) :
    weight (X.map e.toMonoidHom) = weight X := by
  unfold weight
  rw [← map_centralizer, Subgroup.card_map_of_injective e.injective,
    Subgroup.card_map_of_injective e.injective]

theorem map_greatest_le (e : P ≃* Q) :
    (greatest P).map e.toMonoidHom ≤ greatest Q := by
  unfold greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro X
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hX
  have hY : MaximalWeight (X.map e.toMonoidHom) := by
    intro Y
    rw [weight_map, ← weight_map e.symm Y]
    exact hX _
  exact le_iSup_of_le (X.map e.toMonoidHom) (le_iSup_of_le hY le_rfl)

def topRule : Rule where
  obj := greatest
  transport := by
    intro G H _ _ _ _ e
    apply le_antisymm (map_greatest_le e)
    have h := Subgroup.map_le_iff_le_comap.mp (map_greatest_le e.symm)
    intro x hx
    exact Subgroup.mem_map_equiv.mpr (h hx)

def bottomRule : Rule where
  obj G _ _ := Subgroup.centralizer (topRule.obj G : Set G)
  transport := by
    intro G H _ _ _ _ e
    rw [map_centralizer, topRule.transport e]

end CD

abbrev cdH (X : Subgroup P) := CD.topRule.inside X
abbrev cdK (X : Subgroup P) := CD.bottomRule.inside X

namespace Witness

abbrev HM (w : Witness P) := cdH w.M
abbrev HN (w : Witness P) := cdH w.N
abbrev HD (w : Witness P) := cdH w.D
abbrev HP (_w : Witness P) := cdH (⊤ : Subgroup P)
def q (w : Witness P) := w.HD.relIndex w.HM
def b (w : Witness P) := w.lineMax fun G => w.HN.relIndex (cdH G)

/-- The order of the projection of H_N into N/D. -/
def imageN (w : Witness P) := w.D.relIndex (w.HN ⊔ w.D)

/-- The characters of H5.7 have kernels K_G in K_N. -/
def Independent (w : Witness P) : Prop :=
  ∀ G H, w.Intermediate G → w.Intermediate H → G ≠ H → cdK G ≠ cdK H

def Common (w : Witness P) : Prop :=
  ∀ G H, w.Intermediate G → w.Intermediate H → cdK G = cdK H

def SmallRanks (w : Witness P) := w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1

structure Safe (w : Witness P) : Prop where
  minimal : IsMinWitness w
  full : w.M ⊔ w.N = ⊤
  safe : w.W ≤ w.D

/-- Common path hypotheses after N7. -/
structure Branch (w : Witness P) (i j : ℕ) : Prop extends Safe w where
  moving : ¬ w.HM ≤ w.D
  rank : w.Rank i j


end Witness

namespace Stationary

open Subgroup

omit [Finite P] in
private theorem card_idx {A X : Subgroup P} (h : A ≤ X) :
    Nat.card A * A.relIndex X = Nat.card X := by
  have e := (A.subgroupOf X).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe h).toEquiv] at e
  exact e

private theorem prod_bound (A B : Subgroup P) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊔ B : Subgroup P) * Nat.card (A ⊓ B : Subgroup P) := by
  have h := relIndex_le_of_le_right (show B ≤ A ⊔ B from le_sup_right) (rel_ne_zero A _)
  calc
    _ = Nat.card A * ((Nat.card (A ⊓ B : Subgroup P)) * A.relIndex B) := by
      rw [← inf_relIndex_right, card_idx inf_le_right]
    _ ≤ Nat.card A * (Nat.card (A ⊓ B : Subgroup P) * A.relIndex (A ⊔ B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by rw [← mul_assoc, mul_right_comm, card_idx le_sup_left]

private theorem max_join {A B : Subgroup P} (ha : CD.MaximalWeight A)
    (hb : CD.MaximalWeight B) : CD.MaximalWeight (A ⊔ B) := by
  let C := centralizer (A : Set P)
  let E := centralizer (B : Set P)
  have h₁ : C ⊓ E ≤ centralizer (↑(A ⊔ B : Subgroup P) : Set P) :=
    le_centralizer_iff.mpr (sup_le
      (le_centralizer_iff.mp (show C ⊓ E ≤ C from inf_le_left))
      (le_centralizer_iff.mp (show C ⊓ E ≤ E from inf_le_right)))
  have h₂ : C ⊔ E ≤ centralizer (↑(A ⊓ B : Subgroup P) : Set P) :=
    sup_le (centralizer_le (fun _ h => h.1)) (centralizer_le (fun _ h => h.2))
  have bound : CD.weight A * CD.weight B ≤ CD.weight (A ⊔ B) * CD.weight (A ⊓ B) := by
    unfold CD.weight
    rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card ↥(A ⊔ B : Subgroup P))]
    refine Nat.mul_le_mul (prod_bound A B) ((prod_bound C E).trans ?_)
    rw [mul_comm]
    exact Nat.mul_le_mul (card_le_of_le h₁) (card_le_of_le h₂)
  intro Y
  apply (ha Y).trans
  exact Nat.le_of_mul_le_mul_right (bound.trans (Nat.mul_le_mul_left _ (hb _)))
    (Nat.mul_pos Nat.card_pos Nat.card_pos)

private theorem greatest_max : CD.MaximalWeight (CD.greatest P) := by
  classical
  let _ := Fintype.ofFinite (Subgroup P)
  obtain ⟨A, _, ha⟩ := Finset.exists_max_image Finset.univ (@CD.weight P _)
    Finset.univ_nonempty
  have ma : CD.MaximalWeight A := fun X => ha X (Finset.mem_univ _)
  let S := Finset.univ.filter (@CD.MaximalWeight P _)
  obtain ⟨B, hb, mb⟩ := Finset.exists_max_image S (fun X => Nat.card X)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ma⟩⟩
  have b : CD.MaximalWeight B := (Finset.mem_filter.mp hb).2
  have eq : CD.greatest P = B := by
    unfold CD.greatest
    refine le_antisymm ?_ (le_iSup_of_le B (by rw [iSup_pos b]))
    apply iSup_le
    intro X
    apply iSup_le
    intro hx
    have h := mb (X ⊔ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, max_join hx b⟩)
    exact le_sup_left.trans (eq_of_le_of_card_ge le_sup_right h).ge
  rw [eq]
  exact b

private abbrev comm (A B : Subgroup P) := B ≤ centralizer (A : Set P)

private theorem kcomm (X : Subgroup P) : comm (cdH X) (cdK X) := by
  rintro _ ⟨b, hb, rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨a, ha, rfl⟩
  exact congrArg X.subtype (mem_centralizer_iff.mp hb a ha)

private def val (X : Subgroup P) := Nat.card (cdH X) * Nat.card (cdK X)

private theorem pair {A B X : Subgroup P} (a : A ≤ X) (b : B ≤ X) (hc : comm A B) :
    Nat.card A * Nat.card B ≤ val X ∧
      (val X ≤ Nat.card A * Nat.card B → A ≤ cdH X ∧ B ≤ cdH X) := by
  have side {Y Z : Subgroup P} (y : Y ≤ X) (z : Z ≤ X) (yz : comm Y Z) :
      Nat.card Y * Nat.card Z ≤ CD.weight (Y.subgroupOf X) := by
    have h : Z.subgroupOf X ≤ centralizer (Y.subgroupOf X : Set X) := by
      intro u hu
      exact mem_centralizer_iff.mpr fun v hv =>
        Subtype.ext (mem_centralizer_iff.mp (yz hu) v hv)
    unfold CD.weight
    rw [Nat.card_congr (subgroupOfEquivOfLe y).toEquiv,
      ← Nat.card_congr (subgroupOfEquivOfLe z).toEquiv]
    exact Nat.mul_le_mul_left _ (card_le_of_le h)
  have ve : val X = CD.weight (CD.greatest X) := by
    unfold val cdH cdK Rule.inside
    rw [card_map_of_injective X.subtype_injective, card_map_of_injective X.subtype_injective]
    rfl
  have sub {Y : Subgroup P} (y : Y ≤ X) (hy : val X ≤ CD.weight (Y.subgroupOf X)) :
      Y ≤ cdH X := by
    rw [ve] at hy
    have m : CD.MaximalWeight (Y.subgroupOf X) := fun V => (greatest_max V).trans hy
    have l : Y.subgroupOf X ≤ CD.greatest X := by
      unfold CD.greatest
      exact le_iSup_of_le _ (by rw [iSup_pos m])
    exact (map_subgroupOf_eq_of_le y).symm.le.trans (map_mono l)
  refine ⟨(side a b hc).trans ((greatest_max _).trans ve.ge), fun h =>
    ⟨sub a (h.trans (side a b hc)), sub b ?_⟩⟩
  rw [mul_comm] at h
  exact h.trans (side b a (le_centralizer_iff.mp hc))

private theorem val_pair (X : Subgroup P) :
    cdK X ≤ cdH X := ((pair (CD.topRule.inside_le X)
      (CD.bottomRule.inside_le X) (kcomm X)).2 le_rfl).2


end Stationary

namespace L10

open Subgroup

variable {X Y A T C E : Subgroup P} {m n : ℕ}

omit [Finite P] in
private theorem card_restrict (A X : Subgroup P) :
    Nat.card (A.subgroupOf X) = Nat.card ↥(A ⊓ X) := by
  rw [← subgroupOf_map_subtype, card_map_of_injective X.subtype_injective]

omit [Finite P] in
private theorem card_cut (X A : Subgroup P) :
    Nat.card ↥(A ⊓ X) * X.relIndex A = Nat.card A := by
  rw [inf_comm, ← card_restrict]
  exact (X.subgroupOf A).card_mul_index

private theorem card_join (A C : Subgroup P) :
    Nat.card A * Nat.card C ≤ Nat.card ↥(A ⊔ C) * Nat.card ↥(A ⊓ C) := by
  have h := relIndex_le_of_le_right (show A ≤ A ⊔ C from le_sup_left)
    (rel_ne_zero C _)
  calc
    _ = (Nat.card ↥(A ⊓ C) * C.relIndex A) * Nat.card C := by rw [card_cut]
    _ ≤ (Nat.card ↥(A ⊓ C) * C.relIndex (A ⊔ C)) * Nat.card C :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (Nat.card C * C.relIndex (A ⊔ C)) * Nat.card ↥(A ⊓ C) := by ac_rfl
    _ = _ := by
      have hh := card_cut C (A ⊔ C)
      rw [inf_eq_right.mpr le_sup_right] at hh
      rw [hh]

private theorem card_strict (h : A < C) : Nat.card A < Nat.card C :=
  lt_of_not_ge fun he => h.ne (eq_of_le_of_card_ge h.le he)

private structure Pair (X A T : Subgroup P) : Prop where
  left : A ≤ X
  right : T ≤ X
  cent : T ≤ centralizer (A : Set P)

private structure Opt (X : Subgroup P) (m : ℕ) (A T : Subgroup P) : Prop
    extends Pair X A T where
  eq : Nat.card A * Nat.card T = m

private def Bound (X : Subgroup P) (m : ℕ) : Prop :=
  ∀ ⦃A T⦄, Pair X A T → Nat.card A * Nat.card T ≤ m

omit [Finite P] in
private theorem Opt.flip (h : Opt X m A T) : Opt X m T A :=
  ⟨⟨h.right, h.left, le_centralizer_iff.mp h.cent⟩, (mul_comm _ _).trans h.eq⟩

omit [Finite P] in
private theorem Opt.enlarge (h : Opt X m A T) (l : X ≤ Y) : Opt Y m A T :=
  ⟨⟨h.left.trans l, h.right.trans l, h.cent⟩, h.eq⟩

omit [Finite P] in
private theorem Pair.combine (h : Pair X A T) (k : Pair X C E) :
    Pair X (A ⊔ C) (T ⊓ E) :=
  ⟨sup_le h.left k.left, inf_le_left.trans h.right, le_centralizer_iff.mpr
    (sup_le (le_centralizer_iff.mpr (inf_le_left.trans h.cent))
      (le_centralizer_iff.mpr (inf_le_right.trans k.cent)))⟩

private theorem Opt.join (h : Opt X m A T) (k : Opt X m C E) (b : Bound X m) :
    Opt X m (A ⊔ C) (T ⊓ E) := by
  have p := h.toPair.combine k.toPair
  refine ⟨p, le_antisymm (b p) ?_⟩
  have mp : 0 < m := h.eq ▸ Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.le_of_mul_le_mul_right _ mp
  calc
    m * m = (Nat.card A * Nat.card C) * (Nat.card T * Nat.card E) := by
      conv_lhs => lhs; rw [← h.eq]
      conv_lhs => rhs; rw [← k.eq]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (card_join A C) (card_join T E)
    _ = (Nat.card ↥(A ⊔ C) * Nat.card ↥(T ⊓ E)) *
        (Nat.card ↥(T ⊔ E) * Nat.card ↥(A ⊓ C)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (b (h.flip.toPair.combine k.flip.toPair))

private def send (e : X ≃* Y) (A : Subgroup P) : Subgroup P :=
  (A.subgroupOf X).map (Y.subtype.comp e.toMonoidHom)

omit [Finite P] in
private theorem send_card (e : X ≃* Y) (h : A ≤ X) :
    Nat.card (send e A) = Nat.card A := by
  unfold send
  have inj : Function.Injective (Y.subtype.comp e.toMonoidHom) :=
    fun _ _ hxy => e.injective (Y.subtype_injective hxy)
  rw [card_map_of_injective inj, card_restrict,
    inf_eq_left.mpr h]

omit [Finite P] in
private theorem Pair.send (h : Pair X A T) (e : X ≃* Y) :
    Pair Y (L10.send e A) (L10.send e T) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact (e a).property
  · rintro _ ⟨t, _, rfl⟩
    exact (e t).property
  · rintro _ ⟨t, ht, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (mem_centralizer_iff.mp (h.cent ht) _ ha) : a * t = t * a)

omit [Finite P] in
private theorem Opt.send (h : Opt X m A T) (e : X ≃* Y) :
    Opt Y m (L10.send e A) (L10.send e T) := by
  refine ⟨h.toPair.send e, ?_⟩
  rw [send_card e h.left, send_card e h.right, h.eq]


end L10

namespace O4

open Subgroup L10
open scoped commutatorElement
variable {w : Witness P} {X Y A T V E : Subgroup P}

private abbrev cent (A : Subgroup P) := centralizer (A : Set P)
private abbrev mass (X : Subgroup P) := Stationary.val X

private theorem best (X : Subgroup P) : Opt X (mass X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, Stationary.kcomm _⟩, rfl⟩

private theorem bound (X : Subgroup P) : Bound X (mass X) :=
  fun _ _ p => (Stationary.pair p.left p.right p.cent).1


private theorem idx4 (plane : A ⊔ w.N = ⊤) (h : A ≤ w.M) : w.D.relIndex A = 4 := by
  rw [Witness.D, inf_comm, rel_inf_of_le h, ← relIndex_sup_right, plane,
    relIndex_top_right, w.indexN]

end O4

namespace L15

open Subgroup

variable {A B' C E X Y : Subgroup P}

omit [Finite P] in
private theorem size_inf (A C : Subgroup P) :
    Nat.card (A ⊓ C : Subgroup P) * C.relIndex A = Nat.card A := by
  have h := relIndex_mul_relIndex ⊥ (A ⊓ C) A bot_le inf_le_left
  rwa [relIndex_bot_left, relIndex_bot_left, inf_relIndex_left] at h

private theorem size_le (A C : Subgroup P) :
    Nat.card A * A.relIndex C ≤ Nat.card (A ⊔ C : Subgroup P) := by
  have h := size_inf (A ⊔ C) A
  rw [inf_eq_right.mpr le_sup_left] at h
  exact (Nat.mul_le_mul_left _ (relIndex_le_of_le_right le_sup_right
    (rel_ne_zero A (A ⊔ C)))).trans h.le

private theorem size_prod (A C : Subgroup P) :
    Nat.card A * Nat.card C ≤ Nat.card (A ⊔ C : Subgroup P) * Nat.card (A ⊓ C : Subgroup P) := by
  calc
    _ = Nat.card A * A.relIndex C * Nat.card (A ⊓ C : Subgroup P) := by
      rw [mul_assoc, mul_comm (A.relIndex C), inf_comm A C, size_inf]
    _ ≤ _ := Nat.mul_le_mul_right _ (size_le _ _)

private theorem greatest_max (G : Type) [Group G] [Finite G] :
    CD.MaximalWeight (CD.greatest G) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨T, _, ht⟩ := Finset.exists_max_image Finset.univ
    (CD.weight (P := G)) Finset.univ_nonempty
  have ht' : CD.MaximalWeight T := fun Z => ht Z (Finset.mem_univ _)
  let s := Finset.univ.filter (CD.MaximalWeight (P := G))
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image s (fun Z => Nat.card Z)
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩⟩
  have opt := (Finset.mem_filter.mp ha).2
  suffices CD.greatest G = A from this.symm ▸ opt
  have la : A ≤ CD.greatest G := le_iSup_of_le A
    (le_iSup (fun _ : CD.MaximalWeight A => A) opt)
  refine le_antisymm ?_ la
  apply iSup_le
  intro C
  apply iSup_le
  intro hc
  let a := centralizer (A : Set G)
  let c := centralizer (C : Set G)
  have h₁ : a ⊓ c ≤ centralizer ((A ⊔ C : Subgroup G) : Set G) :=
    le_centralizer_iff.mpr (sup_le
      (le_centralizer_iff.mp (show a ⊓ c ≤ a from inf_le_left))
      (le_centralizer_iff.mp (show a ⊓ c ≤ c from inf_le_right)))
  have h₂ : a ⊔ c ≤ centralizer ((A ⊓ C : Subgroup G) : Set G) :=
    sup_le (centralizer_le (show (↑(A ⊓ C : Subgroup G) : Set G) ⊆ A from fun _ h => h.1))
      (centralizer_le (show (↑(A ⊓ C : Subgroup G) : Set G) ⊆ C from fun _ h => h.2))
  have hprod : CD.weight A * CD.weight C ≤ CD.weight (A ⊔ C) * CD.weight C := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (hc (A ⊓ C)))
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_le_of_le h₁))
      (Nat.mul_le_mul_left _ (card_le_of_le h₂)))
    unfold CD.weight
    rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card ↥(A ⊔ C : Subgroup G)),
      mul_comm (Nat.card ↥(a ⊓ c : Subgroup G))]
    exact Nat.mul_le_mul (size_prod A C) (size_prod a c)
  have hs : CD.MaximalWeight (A ⊔ C) := fun Z =>
    (opt Z).trans (Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos Nat.card_pos Nat.card_pos))
  have eq := eq_of_le_of_card_ge (show A ≤ A ⊔ C from le_sup_left)
    (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  exact le_sup_right.trans eq.ge

private structure Pair (X A E : Subgroup P) : Prop where
  left : A ≤ X
  right : E ≤ X
  comm : E ≤ centralizer (A : Set P)

omit [Finite P] in
private theorem Pair.swap (h : Pair X A E) : Pair X E A :=
  ⟨h.right, h.left, le_centralizer_iff.mp h.comm⟩

private def mass (X : Subgroup P) := Nat.card (cdH X) * Nat.card (cdK X)

private structure Opt (X A E : Subgroup P) : Prop extends Pair X A E where
  eq : Nat.card A * Nat.card E = mass X

private theorem Opt.swap (h : Opt X A E) : Opt X E A :=
  ⟨h.toPair.swap, (mul_comm _ _).trans h.eq⟩

omit [Finite P] in
private theorem size_sub (h : A ≤ X) : Nat.card (A.subgroupOf X) = Nat.card A := by
  rw [← card_map_of_injective X.subtype_injective, map_subgroupOf_eq_of_le h]

private theorem mass_eq (X : Subgroup P) : mass X = CD.weight (CD.greatest X) := by
  unfold mass cdH cdK Rule.inside
  rw [card_map_of_injective X.subtype_injective, card_map_of_injective X.subtype_injective]
  rfl

private theorem Pair.bound (h : Pair X A E) :
    Nat.card A * Nat.card E ≤ CD.weight (A.subgroupOf X) := by
  have he : E.subgroupOf X ≤ centralizer (A.subgroupOf X : Set X) := by
    intro e he
    exact mem_centralizer_iff.mpr fun a ha =>
      Subtype.ext (mem_centralizer_iff.mp (h.comm he) _ ha)
  rw [← size_sub h.left, ← size_sub h.right]
  exact Nat.mul_le_mul_left _ (card_le_of_le he)

private theorem Pair.le (h : Pair X A E) :
    Nat.card A * Nat.card E ≤ mass X :=
  h.bound.trans ((greatest_max X _).trans (mass_eq X).ge)

private theorem Pair.opt (h : Pair X A E) (hi : mass X ≤ Nat.card A * Nat.card E) :
    Opt X A E := ⟨h, le_antisymm h.le hi⟩

private theorem Opt.top (h : Opt X A E) : A ≤ cdH X := by
  have ho : CD.MaximalWeight (A.subgroupOf X) := fun Z =>
    (greatest_max X Z).trans ((mass_eq X).ge.trans (h.eq.ge.trans h.bound))
  have le : A.subgroupOf X ≤ CD.greatest X :=
    le_iSup_of_le _ (le_iSup_of_le ho le_rfl)
  exact (map_subgroupOf_eq_of_le h.left).ge.trans (map_mono le)

private theorem biggest (X : Subgroup P) : Opt X (cdH X) (cdK X) := by
  refine ⟨⟨CD.topRule.inside_le X, CD.bottomRule.inside_le X, ?_⟩, rfl⟩
  rintro _ ⟨e, he, rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨a, ha, rfl⟩
  exact congrArg X.subtype (mem_centralizer_iff.mp he a ha)

private theorem Opt.enlarge (h : Opt X A E) (p : Pair X C E) (le : A ≤ C) :
    C ≤ A :=
  (eq_of_le_of_card_ge le (Nat.le_of_mul_le_mul_right (p.le.trans h.eq.ge) Nat.card_pos)).ge

private theorem Opt.bottom (h : Opt X A E) : cdK X ≤ A := by
  refine le_sup_right.trans (h.enlarge ?_ le_sup_left)
  exact ⟨sup_le h.left (biggest X).right, h.right, le_centralizer_iff.mpr
    (sup_le h.toPair.swap.comm ((biggest X).comm.trans (centralizer_le h.swap.top)))⟩

private theorem mass_mono (h : X ≤ Y) : mass X ≤ mass Y :=
  Pair.le (X := Y) (A := cdH X) (E := cdK X)
    ⟨(biggest X).left.trans h, (biggest X).right.trans h, (biggest X).comm⟩

private theorem mass_iso (e : X ≃* Y) : mass X = mass Y := by
  unfold mass cdH cdK
  rw [CD.topRule.card_inside e, CD.bottomRule.card_inside e]

private theorem Opt.extend (h : Opt X A E) (le : X ≤ Y) (eq : mass X = mass Y) :
    Opt Y A E :=
  ⟨⟨h.left.trans le, h.right.trans le, h.comm⟩, h.eq.trans eq⟩

private theorem Opt.join (h : Opt X A E) (k : Opt X C B') :
    Opt X (A ⊔ C) (E ⊓ B') := by
  have p : Pair X (A ⊔ C) (E ⊓ B') :=
    ⟨sup_le h.left k.left, inf_le_left.trans h.right, le_centralizer_iff.mpr
      (sup_le (le_centralizer_iff.mp (inf_le_left.trans h.comm))
        (le_centralizer_iff.mp (inf_le_right.trans k.comm)))⟩
  have q : Pair X (E ⊔ B') (A ⊓ C) :=
    ⟨sup_le h.right k.right, inf_le_left.trans h.left, le_centralizer_iff.mpr
      (sup_le (le_centralizer_iff.mp (inf_le_left.trans h.swap.comm))
        (le_centralizer_iff.mp (inf_le_right.trans k.swap.comm)))⟩
  apply p.opt
  apply Nat.le_of_mul_le_mul_right (c := mass X)
  · refine le_trans ?_ (Nat.mul_le_mul_left _ q.le)
    calc
      _ = (Nat.card A * Nat.card E) * (Nat.card C * Nat.card B') := by rw [h.eq, k.eq]
      _ = (Nat.card A * Nat.card C) * (Nat.card E * Nat.card B') := by ring
      _ ≤ _ := Nat.mul_le_mul (size_prod A C) (size_prod E B')
      _ = _ := by ring
  · exact Nat.mul_pos Nat.card_pos Nat.card_pos

private theorem Opt.center (h : Opt X A E) : B X ≤ A := by
  refine le_sup_right.trans (h.enlarge ?_ le_sup_left)
  exact ⟨sup_le h.left (centerRule.inside_le _), h.right, le_centralizer_iff.mpr
    (sup_le h.swap.comm fun _ hz => centralizer_le h.right (mem_B.mp hz).2.2)⟩

variable (w : Witness P)

private theorem line_bound (hb : w.b = 1) {G : Subgroup P} (line : w.Intermediate G)
    (h : Pair G A E) (lo : mass w.M ≤ Nat.card A * Nat.card E) : A ≤ w.N := by
  have le : cdH G ≤ w.N := by
    have hi : w.HN.relIndex (cdH G) ≤ w.b :=
      w.le_lineMax (fun L => w.HN.relIndex (cdH L)) line
    rw [hb] at hi
    have nz := rel_ne_zero w.HN (cdH G)
    exact (relIndex_eq_one.mp (by omega : w.HN.relIndex (cdH G) = 1)).trans
      (CD.topRule.inside_le _)
  have hi : mass G ≤ mass w.M := by
    rw [mass_iso w.iso.some]
    have hk := (biggest G).swap.top.trans le
    exact Pair.le (X := w.N) (A := cdH G) (E := cdK G)
      ⟨le, hk, (biggest G).comm⟩
  exact (h.opt (hi.trans lo)).top.trans le

private theorem no_line (hb : w.b = 1) (h : Opt w.M A E)
    (hD : mass w.D = mass w.M) (line : w.Intermediate (A ⊔ w.N)) : False := by
  let G := A ⊔ w.N
  have k := h.join ((biggest w.D).extend inf_le_left hD)
  have d : w.D ≤ G := inf_le_right.trans le_sup_right
  have p : Pair G (A ⊔ cdH w.D) (E ⊓ cdK w.D) :=
    ⟨sup_le le_sup_left ((biggest w.D).left.trans d),
     inf_le_right.trans ((biggest w.D).right.trans d), k.comm⟩
  have ext := line_bound w hb line p k.eq.ge
  exact line.1.not_ge (sup_le (le_sup_left.trans ext) le_rfl)

private theorem gen_M (h : A ≤ w.M) (full : A ⊔ w.N = ⊤) : w.M ≤ A ⊔ w.D := by
  intro x hx
  obtain ⟨a, ha, n, hn, rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ A ⊔ w.N by rw [full]; exact mem_top x)
  exact mul_mem (mem_sup_left ha) (mem_sup_right
    (show n ∈ w.D from ⟨(w.M.mul_mem_cancel_left (h ha)).mp hx, hn⟩))

private theorem gain_full (hs : 2 ≤ w.s) (h : Pair w.M A E)
    (full : E ⊔ w.N = ⊤) : 4 ≤ A.relIndex w.SD := by
  have hu : A ⊓ w.SD ≤ w.U := by
    intro z hz
    obtain ⟨_, h2, hc⟩ := mem_B.mp hz.2
    have co : E ⊔ w.D ≤ centralizer ({z} : Set P) := sup_le
      (fun x hx => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (h.swap.comm hz.1) x hx))
      (fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hc x hx))
    exact mem_B.mpr ⟨h.left hz.1, h2, mem_centralizer_iff.mpr fun x hx =>
      mem_centralizer_singleton_iff.mp (co (gen_M w h.right full hx))⟩
  have hi := relIndex_le_of_le_left hu (rel_ne_zero _ w.SD)
  rw [inf_relIndex_right] at hi
  have hh := Nat.pow_log_le_self 2 (rel_ne_zero w.U w.SD)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (hh.trans hi)

private theorem gain (hs : 2 ≤ w.s) (h : Pair w.M A E)
    (proj : E ≤ w.D ∨ E ⊔ w.N = ⊤) :
    w.D.relIndex E ≤ (A ⊓ w.D : Subgroup P).relIndex w.SD := by
  rw [rel_inf_of_le (centerRule.inside_le _)]
  rcases proj with le | full
  · rw [relIndex_eq_one.mpr le]
    exact Nat.pos_of_ne_zero (rel_ne_zero _ _)
  have hD : w.D.relIndex E = 4 := by
    unfold Witness.D
    rw [inf_comm, rel_inf_of_le h.right, ← relIndex_sup_right, full,
      relIndex_top_right, w.indexN]
  rw [hD]
  exact gain_full w hs h full

private def cut (A : Subgroup P) := (A ⊓ w.D) ⊔ w.SD

private theorem retract_pair (hs : 2 ≤ w.s) (h : Opt w.M A E)
    (a : A ≤ w.D ∨ A ⊔ w.N = ⊤) (e : E ≤ w.D ∨ E ⊔ w.N = ⊤) :
    Opt w.D (cut w A) (cut w E) ∧ mass w.D = mass w.M := by
  have ss : w.SD ≤ w.D := centerRule.inside_le _
  have sc : w.SD ≤ centralizer (w.D : Set P) := fun _ hz => (mem_B.mp hz).2.2
  have p : Pair w.D (cut w A) (cut w E) := by
    refine ⟨sup_le inf_le_right ss, sup_le inf_le_right ss,
      sup_le (le_centralizer_iff.mpr (sup_le ?_ ?_)) ?_⟩
    · exact inf_le_left.trans (h.swap.comm.trans (centralizer_le
        (show (↑(E ⊓ w.D : Subgroup P) : Set P) ⊆ E from fun _ hz => hz.1)))
    · exact sc.trans (centralizer_le (show (↑(E ⊓ w.D : Subgroup P) : Set P) ⊆ w.D
        from fun _ hz => hz.2))
    · exact sc.trans (centralizer_le (show (↑(cut w A) : Set P) ⊆ w.D from
        (show cut w A ≤ w.D from sup_le inf_le_right ss)))
  have lo : mass w.M ≤ Nat.card (cut w A) * Nat.card (cut w E) := by
    rw [← h.eq, ← size_inf A w.D, ← size_inf E w.D]
    rw [mul_comm (Nat.card ↥(E ⊓ w.D : Subgroup P)), mul_mul_mul_comm,
      mul_comm (w.D.relIndex A)]
    exact Nat.mul_le_mul
      ((Nat.mul_le_mul_left _ (gain w hs h.toPair e)).trans (size_le _ _))
      ((Nat.mul_le_mul_left _ (gain w hs h.swap.toPair a)).trans (size_le _ _))
  exact ⟨p.opt ((mass_mono inf_le_left).trans lo),
    le_antisymm (mass_mono inf_le_left) (lo.trans p.le)⟩

private theorem mass_D (hb : w.b = 1) (hs : 2 ≤ w.s) (plane : w.HM ⊔ w.N = ⊤) :
    mass w.D = mass w.M := by
  have h := biggest w.M
  have a : w.HM ≤ w.D ∨ w.HM ⊔ w.N = ⊤ := Or.inr plane
  by_cases hK : cdK w.M ≤ w.D
  · exact (retract_pair w hs h a (Or.inl hK)).2
  by_cases full : cdK w.M ⊔ w.N = ⊤
  · exact (retract_pair w hs h a (Or.inr full)).2
  let G := cdK w.M ⊔ w.N
  have line : w.Intermediate G :=
    ⟨⟨le_sup_right, fun l => hK (le_inf h.right (le_sup_left.trans l))⟩,
      lt_top_iff_ne_top.mpr full⟩
  have d : w.D ≤ G := inf_le_right.trans le_sup_right
  have p : Pair G (cdK w.M ⊔ w.SD) (w.HM ⊓ w.D) := by
    refine ⟨sup_le le_sup_left ((centerRule.inside_le _).trans d), inf_le_right.trans d,
      le_centralizer_iff.mpr (sup_le ?_ ?_)⟩
    · exact h.comm.trans (centralizer_le (show (↑(w.HM ⊓ w.D : Subgroup P) : Set P)
        ⊆ w.HM from fun _ hz => hz.1))
    · exact fun z hz => centralizer_le (show (↑(w.HM ⊓ w.D : Subgroup P) : Set P)
        ⊆ w.D from fun _ hy => hy.2) (mem_B.mp hz).2.2
  have g := gain w hs h.swap.toPair a
  rw [rel_inf_of_le (centerRule.inside_le _)] at g
  have ext : cdK w.M ⊔ w.SD ≤ w.N := by
    apply line_bound w hb line p
    rw [← h.swap.eq, ← size_inf w.HM w.D, mul_comm (Nat.card ↥(w.HM ⊓ w.D : Subgroup P)),
      ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ g).trans (size_le _ _))
  exact (hK (le_inf h.right (le_sup_left.trans ext))).elim

private theorem proj_cases (hb : w.b = 1) (hD : mass w.D = mass w.M) (h : Opt w.M A E) :
    A ≤ w.D ∨ A ⊔ w.N = ⊤ := by
  by_cases a : A ≤ w.D
  · exact Or.inl a
  exact Or.inr (Classical.byContradiction fun b => no_line w hb h hD
    ⟨⟨le_sup_right, fun le => a (le_inf h.left (le_sup_left.trans le))⟩,
      lt_top_iff_ne_top.mpr b⟩)


private theorem Opt.reverse (h : Opt X A E) (k : Opt X C B') (le : A ≤ C) :
    B' ≤ E := by
  refine le_sup_right.trans (h.swap.enlarge ?_ le_sup_left)
  exact ⟨sup_le h.right k.right, h.left, le_centralizer_iff.mpr
    (sup_le h.comm (k.comm.trans (centralizer_le le)))⟩

private theorem card_strict (h : A < C) : Nat.card A < Nat.card C :=
  lt_of_not_ge fun hi => h.ne (eq_of_le_of_card_ge h.le hi)

-- Instead of constructing the graded CD lattice, use the least possible
-- upper bound on a strictly increasing natural-number labelling of its pairs.
private def Ranked (X : Subgroup P) (n : ℕ) : Prop :=
  ∃ r : Subgroup P → Subgroup P → ℕ,
    (∀ A E, Opt X A E → r A E ≤ n) ∧
    ∀ A E C F, Opt X A E → Opt X C F → A < C → r A E < r C F

private theorem can_rank (X : Subgroup P) : ∃ n, Ranked X n :=
  ⟨Nat.card X, fun A _ => Nat.card A, fun _ _ h => card_le_of_le h.left,
    fun _ _ _ _ _ _ lt => card_strict lt⟩

private def send (e : X ≃* Y) (A : Subgroup P) :=
  ((A.subgroupOf X).map e.toMonoidHom).map Y.subtype

omit [Finite P] in
private theorem send_card (e : X ≃* Y) (h : A ≤ X) :
    Nat.card (send e A) = Nat.card A := by
  unfold send
  rw [card_map_of_injective Y.subtype_injective, card_map_of_injective e.injective, size_sub h]

private theorem send_opt (e : X ≃* Y) (h : Opt X A E) : Opt Y (send e A) (send e E) := by
  refine ⟨⟨map_subtype_le _, map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have com : a * b = b * a := Subtype.ext (mem_centralizer_iff.mp (h.comm hb) _ ha)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, com]
  · rw [send_card e h.left, send_card e h.right, h.eq, mass_iso e]

private theorem ranked_iso {n : ℕ} (e : X ≃* Y) (h : Ranked Y n) : Ranked X n := by
  obtain ⟨r, bound, strict⟩ := h
  refine ⟨fun A E => r (send e A) (send e E),
    fun _ _ h => bound _ _ (send_opt e h), ?_⟩
  intro A E C F h k lt
  apply strict _ _ _ _ (send_opt e h) (send_opt e k)
  refine ⟨map_mono (map_mono ?_), ?_⟩
  · exact fun _ ha => lt.le ha
  · intro le
    have hi := card_le_of_le le
    rw [send_card e h.left, send_card e k.left] at hi
    exact (card_strict lt).not_ge hi

private theorem cut_size (hs : 2 ≤ w.s) (h : Opt w.M A E)
    (a : A ≤ w.D ∨ A ⊔ w.N = ⊤) (e : E ≤ w.D ∨ E ⊔ w.N = ⊤) :
    Nat.card (cut w A) = Nat.card (A ⊓ w.D : Subgroup P) * w.D.relIndex E := by
  have lo := (Nat.mul_le_mul_left (Nat.card ↥(A ⊓ w.D : Subgroup P))
    (gain w hs h.toPair e)).trans (size_le _ _)
  have lo' := (Nat.mul_le_mul_left (Nat.card ↥(E ⊓ w.D : Subgroup P))
    (gain w hs h.swap.toPair a)).trans (size_le _ _)
  obtain ⟨p, hd⟩ := retract_pair w hs h a e
  refine le_antisymm ?_ lo
  apply Nat.le_of_mul_le_mul_right (c := Nat.card (cut w E))
  · rw [p.eq, hd, ← h.eq]
    refine le_trans ?_ (Nat.mul_le_mul_left _ lo')
    rw [← size_inf A w.D, ← size_inf E w.D]
    exact le_of_eq (by ring)
  · exact Nat.card_pos

private theorem proj_eq (h : Opt w.M A E) (a : A ≤ w.D ∨ A ⊔ w.N = ⊤) :
    w.D.relIndex A = 1 ∨ w.D.relIndex A = 4 := by
  rcases a with a | a
  · exact Or.inl (relIndex_eq_one.mpr a)
  · right
    unfold Witness.D
    rw [inf_comm, rel_inf_of_le h.left, ← relIndex_sup_right, a, relIndex_top_right, w.indexN]

private theorem rank_M (hb : w.b = 1) (hs : 2 ≤ w.s) (hd : mass w.D = mass w.M)
    {n : ℕ} (rank : Ranked w.D n) : Ranked w.M (n + 2) := by
  obtain ⟨r, bound, strict⟩ := rank
  have proj := fun {A E} (h : Opt w.M A E) => proj_cases w hb hd h
  have cutopt := fun {A E} (h : Opt w.M A E) =>
    (retract_pair w hs h (proj h) (proj h.swap)).1
  refine ⟨fun A E => r (cut w A) (cut w E) + (if w.D.relIndex A = 1 then 0 else 1)
      + (if w.D.relIndex E = 1 then 1 else 0), ?_, ?_⟩
  · intro A E h
    have b := bound _ _ (cutopt h)
    dsimp only
    split_ifs <;> omega
  intro A E C F h k lt
  dsimp only
  have ac : cut w A ≤ cut w C := sup_le_sup (inf_le_inf_right _ lt.le) le_rfl
  have ac' := relIndex_le_of_le_right lt.le (rel_ne_zero w.D C)
  have fe' := relIndex_le_of_le_right (h.reverse k lt.le) (rel_ne_zero w.D E)
  have ia := proj_eq w h (proj h)
  have ic := proj_eq w k (proj k)
  have ie := proj_eq w h.swap (proj h.swap)
  have jf := proj_eq w k.swap (proj k.swap)
  rcases ac.eq_or_lt with eq | slt
  · have eq' := le_antisymm ((cutopt h).reverse (cutopt k) eq.le)
      ((cutopt k).reverse (cutopt h) eq.ge)
    have notboth : ¬ (w.D.relIndex A = w.D.relIndex C ∧ w.D.relIndex E = w.D.relIndex F) := by
      rintro ⟨ea, ee⟩
      have card := congrArg (fun Z : Subgroup P => Nat.card Z) eq
      rw [cut_size w hs h (proj h) (proj h.swap), cut_size w hs k (proj k) (proj k.swap),
        ee] at card
      have eqinf := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (rel_ne_zero _ _)) card
      have less := card_strict lt
      rw [← size_inf A w.D, ← size_inf C w.D, eqinf, ea] at less
      exact lt_irrefl _ less
    rw [eq, eq']
    split_ifs <;> omega
  · have sl := strict _ _ _ _ (cutopt h) (cutopt k) slt
    split_ifs <;> omega


end L15

namespace O5

def level (X : Subgroup P) : ℕ → Subgroup P
  | 0 => cdK X
  | i + 1 => ⁅level X i, X⁆

/-- Group words with arbitrary finite support, evaluated on X. -/
def verbal (u : FreeGroup ℕ) (X : Subgroup P) : Subgroup P :=
  Subgroup.closure (Set.range fun f : ℕ → X => ((FreeGroup.lift f u : X) : P))

/-- Start at Λ₁ and bracket successively with the given verbal subgroups. -/
def chain (us : List (FreeGroup ℕ)) (X : Subgroup P) : Subgroup P :=
  us.foldl (fun J u => ⁅J, verbal u X⁆) (level X 1)

def comparable (A B : Subgroup P) : Prop := A ≤ B ∨ B ≤ A

variable (w : Witness P)

def reroot : Prop :=
  ∀ G H, w.Intermediate G → w.Intermediate H →
    Nonempty (↥(w.M ⊓ G) ≃* ↥(w.M ⊓ H))

def deep : Prop :=
  ∃ us : List (FreeGroup ℕ), us ≠ [] ∧ chain us w.N ≠ ⊥ ∧
    comparable (chain us w.D) (chain us w.N)

def absorbed : Prop :=
  comparable (level w.D 1) (level w.N 1) ∧
    ∀ G, w.Intermediate G → ⁅w.SD, w.M ⊓ G⁆ ≤ level w.N 1

def residual : Prop := ¬ reroot w ∧ ¬ deep w ∧ ¬ absorbed w

def apart : Prop :=
  residual w ∧ ∃ n : ℕ, 2 ≤ n ∧ level w.N n = ⊥ ∧ level w.D n = ⊥ ∧
    (∀ i, 1 ≤ i → i < n → ¬ comparable (level w.D i) (level w.N i)) ∧
    level w.D (n - 1) ≤ w.U ∧ level w.N (n - 1) ≤ w.R ∧
    Nat.card (level w.D (n - 1)) = Nat.card (level w.N (n - 1))

def escaping : Prop :=
  residual w ∧ level w.D 1 = level w.N 1 ∧ level w.N 1 ≠ ⊥ ∧ level w.N 2 = ⊥ ∧
    level w.N 1 ≤ w.R ∧ ⁅w.SD, w.N⁆ ≤ level w.N 1 ∧
    (∃ G, w.Intermediate G ∧ ¬ ⁅w.SD, w.M ⊓ G⁆ ≤ level w.N 1) ∧ 8 ≤ Nat.card w.R

omit [Finite P] in
private def cut (X Y : Subgroup P) : Y.subgroupOf X ≃* ↥(X ⊓ Y) :=
  ((Y.subgroupOf X).equivMapOfInjective X.subtype X.subtype_injective).trans
    (MulEquiv.subgroupCongr (by rw [Subgroup.subgroupOf_map_subtype, inf_comm]))

end O5

namespace O5Plane

open Subgroup L10 O4

variable {w : Witness P} {X Y A T : Subgroup P}

-- L15 bounds the height of the optimal pairs in M, hence in N, by the
-- height in D plus two. A strict intermediate above H_D would cost three.
private theorem cover (hb : w.b = 1) (hs : 2 ≤ w.s) (md : L15.mass w.D = L15.mass w.M)
    (o : Opt w.N (mass w.D) X Y) : X ≤ w.HD ∨ w.HD ⊔ X = w.HN := by
  classical
  have nd := md.trans (L15.mass_iso w.iso.some)
  have x : L15.Opt w.N X Y := ⟨⟨o.left, o.right, o.cent⟩, o.eq.trans nd⟩
  have j := ((L15.biggest w.D).extend inf_le_right nd).join x
  by_cases h : X ≤ w.HD
  · exact Or.inl h
  right
  by_contra ne
  have lo : w.HD < w.HD ⊔ X := ⟨le_sup_left, fun l => h (le_sup_right.trans l)⟩
  have hi : w.HD ⊔ X < w.HN := lt_of_le_of_ne j.top ne
  have base := L15.can_rank w.D
  let n := Nat.find base
  have rk : L15.Ranked w.N (n + 2) :=
    L15.ranked_iso w.iso.some.symm (L15.rank_M w hb hs md (Nat.find_spec base))
  obtain ⟨r, bound, strict⟩ := rk
  have range (A E : Subgroup P) (a : L15.Opt w.D A E) :
      1 ≤ r A E ∧ r A E ≤ n := by
    have b := a.extend inf_le_right nd
    have bot : cdK w.N < A := by
      refine lt_of_le_of_ne b.bottom ?_
      intro eq
      have l : w.HN ≤ E := b.reverse (L15.biggest w.N).swap eq.ge
      exact hi.not_ge (l.trans (a.swap.top.trans le_sup_left))
    have := strict _ _ _ _ (L15.biggest w.N).swap b bot
    have := strict _ _ _ _ b j (a.top.trans_lt lo)
    have := strict _ _ _ _ j (L15.biggest w.N) hi
    have := bound _ _ (L15.biggest w.N)
    omega
  have pos := range _ _ (L15.biggest w.D)
  apply Nat.find_min base (show n - 1 < n by omega)
  refine ⟨fun A E => r A E - 1, ?_, ?_⟩
  · intro A E a
    have := range _ _ a
    dsimp only
    omega
  · intro A E C F a b lt
    have := range _ _ a
    have := strict _ _ _ _ (a.extend inf_le_right nd) (b.extend inf_le_right nd) lt
    dsimp only
    omega

private structure Data (w : Witness P) : Prop where
  full : w.M ⊔ w.N = ⊤
  plane : w.HM ⊔ w.N = ⊤
  middle : w.imageN = 2
  meet : w.HM ⊓ w.D = w.HD
  join : cdK w.M ⊔ w.SD = cdK w.D
  hdN : w.HD ≤ w.HN
  kn : cdK w.N ≤ cdK w.D
  bn : Bound w.N (mass w.D)
  cover : ∀ {X Y}, Opt w.N (mass w.D) X Y → X ≤ w.HD ∨ w.HD ⊔ X = w.HN

private theorem setup (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (hs : 2 ≤ w.s) (middle : w.imageN = 2) : Data w := by
  have md := L15.mass_D w hb hs plane
  have nd := md.trans (L15.mass_iso w.iso.some)
  have a := (L15.biggest w.D).extend inf_le_left md
  have b := (L15.biggest w.D).extend inf_le_right nd
  have km := a.swap.bottom.trans (L15.biggest w.D).right
  have p := (L15.retract_pair w hs (L15.biggest w.M) (Or.inr plane) (Or.inl km)).1
  have meet : w.HM ⊓ w.D = w.HD :=
    le_antisymm (le_sup_left.trans p.top) (le_inf a.top (L15.biggest _).left)
  have join : cdK w.M ⊔ w.SD = cdK w.D :=
    le_antisymm (sup_le a.swap.bottom (L15.biggest _).swap.center)
      (p.swap.bottom.trans (sup_le_sup inf_le_left le_rfl))
  refine ⟨c.full, plane, middle, meet, join, b.top, b.swap.bottom, ?_, cover hb hs md⟩
  exact fun _ _ h => (bound w.N h).trans nd.ge

namespace Data

variable (d : Data w)
include d

private theorem hdM : w.HD ≤ w.HM := d.meet.ge.trans inf_le_left

private theorem middle_lt : w.HD < w.HN ⊓ w.D := by
  have h := card_cut w.D w.HM
  have j := card_cut w.D w.HN
  have k : w.D.relIndex w.HN = 2 := by rw [← relIndex_sup_right]; exact d.middle
  rw [d.meet, O4.idx4 d.plane (best w.M).left, CD.topRule.card_inside w.iso.some] at h
  rw [k] at j
  refine ⟨le_inf d.hdN (best _).left, fun l => ?_⟩
  have lt := Nat.mul_lt_mul_of_pos_left (show 2 < 4 by decide) (Nat.card_pos (α := w.HD))
  exact lt.not_ge ((h.trans j.symm).le.trans (Nat.mul_le_mul_right 2 (card_le_of_le l)))

private theorem out : ¬ w.HN ≤ w.D := by
  intro l
  have h := d.middle
  rw [Witness.imageN, relIndex_sup_right, relIndex_eq_one.mpr l] at h
  contradiction

end Data

-- The two-chain argument of L4b/leaf_O5d_2_draft.md §§2–4, adapted from
-- L4/leaf_O1.lean with the elementary centre of D in place of W.
-- If q separates at least as many points as p but has smaller range,
-- then in fact the ranges and the two equivalence relations agree.
private theorem pigeon {I Q : Type} [Finite Q] (p q : I → Q)
    (sub : ∀ x, q x ∈ Set.range p) (sep : ∀ x y, q x = q y → p x = p y) :
    (∀ x, p x ∈ Set.range q) ∧ ∀ x y, p x = p y → q x = q y := by
  let r : Set.range p → I := fun a => a.property.choose
  have hr (a : Set.range p) : p (r a) = a.val := a.property.choose_spec
  let g : Set.range p → Set.range p := fun a => ⟨_, sub (r a)⟩
  have inj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    rw [← hr a, ← hr b]
    exact sep _ _ (congrArg Subtype.val h)
  have all (x : I) : ∃ a : Set.range p, q (r a) = p x := by
    obtain ⟨a, h⟩ := Finite.surjective_of_injective inj ⟨_, Set.mem_range_self x⟩
    exact ⟨a, congrArg Subtype.val h⟩
  constructor
  · intro x
    obtain ⟨a, h⟩ := all x
    exact ⟨r a, h⟩
  · have step (x : I) : ∃ a : Set.range p, a.val = p x ∧ q (r a) = q x := by
      obtain ⟨y, hy⟩ := sub x
      obtain ⟨a, ha⟩ := all y
      exact ⟨a, (hr a).symm.trans (sep _ _ (ha.trans hy)), ha.trans hy⟩
    intro x y h
    obtain ⟨a, ha, hx⟩ := step x
    obtain ⟨b, hb, hy⟩ := step y
    have e : a = b := Subtype.ext (ha.trans (h.trans hb.symm))
    rw [← hx, ← hy, e]

omit [Finite P] in
private theorem send_mono (e : X ≃* Y) (h : A ≤ T) : send e A ≤ send e T :=
  map_mono (subgroupOf_mono _ h)

private theorem send_el (e : X ≃* Y) (h : Escape.El A) : Escape.El (send e A) :=
  Escape.el_map _ (Escape.el_sub h)

namespace Data

variable (d : Data w) (e : w.M ≃* w.N)
include d

private theorem no_escape {L : Subgroup P} (el : Escape.El L)
    (shift : L ≤ w.SD ⊔ send e L) (span : w.HD ⊔ send e L = w.HN) : False := by
  let S := send e L
  have es : Escape.El S := send_el e el
  have sn : S ≤ w.HN := le_sup_right.trans span.le
  obtain ⟨u, hu, ud⟩ : ∃ u ∈ S, u ∉ w.D := by
    by_contra! h
    exact d.out (span.ge.trans (sup_le (best _).left h))
  have um : u ∉ w.M := fun h => ud ⟨h, (best w.N).left (sn hu)⟩
  haveI : w.HD.Normal := CD.topRule.inside_normal _
  obtain ⟨v, hv, va⟩ := SetLike.exists_of_lt d.middle_lt
  obtain ⟨a, ha, l, hl, rfl⟩ := mem_sup_of_normal_left.mp (span.ge hv.1)
  have ld : l ∈ w.D := (w.D.mul_mem_cancel_left ((best _).left ha)).mp hv.2
  have la : l ∉ w.HD := fun h => va (w.HD.mul_mem ha h)
  have fixes {x : P} (xd : x ∈ w.D) (xs : x ∈ centralizer (S : Set P)) :
      x ∈ centralizer (L : Set P) := by
    have le : w.SD ⊔ S ≤ centralizer ({x} : Set P) := sup_le
      (fun z hz => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (mem_B.mp hz).2.2 x xd).symm)
      (fun z hz => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp xs z hz))
    exact mem_centralizer_iff.mpr fun z hz =>
      mem_centralizer_singleton_iff.mp (le (shift hz))
  haveI : w.HN.Normal := CD.topRule.inside_normal _
  let π := QuotientGroup.mk' w.HN
  let I := {x : w.M // (x : P) ∈ w.D ∧ (x : P)^2 = 1 ∧ (x : P) ∈ centralizer (L : Set P)}
  let p : I → P ⧸ w.HN := fun x => π x.val
  let q : I → P ⧸ w.HN := fun x => π (e x.val)
  have sep (x y : I) (h : q x = q y) : p x = p y := by
    have k : (e (x.val⁻¹ * y.val) : P) ∈ w.HN := by
      rw [map_mul, map_inv, coe_mul, coe_inv]
      exact QuotientGroup.eq.mp h
    have m : ((x.val : P)⁻¹ * y.val) ∈ w.HM := (Escape.rule_mem CD.topRule e _).mp k
    exact QuotientGroup.eq.mpr (d.hdN (d.meet.le
      ⟨m, w.D.mul_mem (w.D.inv_mem x.property.1) y.property.1⟩))
  have sub (x : I) : q x ∈ Set.range p := by
    let z : P := e x.val
    have zn : z ∈ w.N := (e x.val).property
    have z2 : z^2 = 1 := by
      have xx : x.val ^ 2 = 1 := Subtype.ext (by
        rw [coe_pow, coe_one]; exact x.property.2.1)
      unfold z
      rw [← coe_pow, ← map_pow, xx, map_one, coe_one]
    have zs : z ∈ centralizer (S : Set P) := by
      apply mem_centralizer_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      change (e y : P) * (e x.val : P) = (e x.val : P) * (e y : P)
      rw [← coe_mul, ← coe_mul, ← map_mul, ← map_mul]
      exact congrArg (fun t : w.M => (e t : P)) (Subtype.ext
        (mem_centralizer_iff.mp x.property.2.2 _ hy))
    rcases Escape.even_part um (es u hu) (show z^2 ∈ w.M by rw [z2]; exact w.M.one_mem) with h | h
    · have xd : z ∈ w.D := ⟨h, zn⟩
      exact ⟨⟨⟨z, h⟩, xd, z2, fixes xd zs⟩, rfl⟩
    · have xd : z*u ∈ w.D := ⟨h, w.N.mul_mem zn ((best w.N).left (sn hu))⟩
      have c : Commute z u := (mem_centralizer_iff.mp zs u hu).symm
      have h2 : (z*u)^2 = 1 := by rw [c.mul_pow, z2, es u hu, one_mul]
      have us : u ∈ centralizer (S : Set P) := mem_centralizer_iff.mpr fun _ h' => es.comm h' hu
      refine ⟨⟨⟨_, h⟩, xd, h2, fixes xd ((centralizer _).mul_mem zs us)⟩, ?_⟩
      change π (z*u) = π z
      rw [map_mul, show π u = 1 from (QuotientGroup.eq_one_iff _).mpr (sn hu), mul_one]
  have ls : l ∈ centralizer (S : Set P) := mem_centralizer_iff.mpr fun _ h => es.comm h hl
  let i : I := ⟨⟨l, ld.1⟩, ld, es l hl, fixes ld ls⟩
  let j : I := ⟨1, w.D.one_mem, one_pow 2, (centralizer _).one_mem⟩
  have eq : p i = p j := by
    change π l = π 1
    rw [map_one]
    exact (QuotientGroup.eq_one_iff _).mpr (sn hl)
  have b := (pigeon p q sub sep).2 i j eq
  change π (e i.val) = π (e 1) at b
  rw [map_one, coe_one, map_one] at b
  exact la (d.meet.le ⟨(Escape.rule_mem CD.topRule e i.val).mp
    ((QuotientGroup.eq_one_iff _).mp b), ld⟩)

-- L collects the elementary iterates, so each successful step can
-- transport the optimal pair (F, K_M ⊔ L) back into D.
private theorem advance {F L : Subgroup P}
    (o : Opt w.D (mass w.D) F (cdK w.M ⊔ L))
    (el : Escape.El L) (shift : L ≤ w.SD ⊔ send e L) :
    Opt w.D (mass w.D) (w.HD ⊓ send e F) (cdK w.M ⊔ (w.SD ⊔ send e L)) ∧
      Escape.El (w.SD ⊔ send e L) := by
  have p := (o.enlarge (show w.D ≤ w.M from inf_le_left)).send e
  haveI : (cdK w.M).Normal := CD.bottomRule.inside_normal _
  have lD : L ≤ w.D := le_sup_right.trans o.right
  have le : send e (cdK w.M ⊔ L) ≤ cdK w.N ⊔ send e L := by
    rintro _ ⟨x, hx, rfl⟩
    change (x : P) ∈ cdK w.M ⊔ L at hx
    obtain ⟨k, hk, a, ha, eq⟩ := mem_sup_of_normal_left.mp hx
    let u : w.M := ⟨k, (best _).right hk⟩
    let v : w.M := ⟨a, (lD ha).1⟩
    have eq' : x = u * v := Subtype.ext eq.symm
    change (e x : P) ∈ _
    rw [eq', map_mul, coe_mul]
    exact (cdK w.N ⊔ send e L : Subgroup P).mul_mem
      (mem_sup_left ((Escape.rule_mem CD.bottomRule e u).mpr hk)) (mem_sup_right ⟨v, ha, rfl⟩)
  have sub : send e (cdK w.M ⊔ L) ≤ w.HD := by
    rcases d.cover p.flip with h | h
    · exact h
    exfalso
    apply d.no_escape e el shift
    apply le_antisymm
    · have u : send e (cdK w.M ⊔ L) ≤ w.HN := le_sup_right.trans h.le
      exact sup_le d.hdN ((send_mono e le_sup_right).trans u)
    · exact h.ge.trans (sup_le le_sup_left (le.trans
        (sup_le ((d.kn.trans (Stationary.val_pair _)).trans le_sup_left) le_sup_right)))
  have sl : send e L ≤ w.D := (send_mono e le_sup_right).trans (sub.trans (best _).left)
  have h := (((best w.D).enlarge inf_le_right).flip.join p.flip d.bn).flip
  have eq : cdK w.D ⊔ send e (cdK w.M ⊔ L) = cdK w.M ⊔ (w.SD ⊔ send e L) := by
    rw [← sup_assoc, d.join]
    exact le_antisymm (sup_le le_sup_left (le.trans
      (sup_le (d.kn.trans le_sup_left) le_sup_right)))
      (sup_le_sup_left (send_mono e le_sup_right) _)
  have right : cdK w.D ⊔ send e (cdK w.M ⊔ L) ≤ w.D :=
    sup_le (best _).right (sub.trans (best _).left)
  rw [eq] at h right
  refine ⟨⟨⟨inf_le_left.trans (best _).left, right, h.cent⟩, h.eq⟩, ?_⟩
  haveI : w.SD.Normal := centerRule.inside_normal _
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_left.mp hx
  have c : Commute u v := (mem_centralizer_iff.mp (mem_B.mp hu).2.2 v (sl hv)).symm
  rw [c.mul_pow, (mem_B.mp hu).2.1, send_el e el v hv, one_mul]

end Data

private theorem sqdiff (Z : Subgroup P) [Z.Normal] (x z : P) (hz : z ∈ Z) :
    (x^2)⁻¹ * (x*z)^2 ∈ Z := by
  rw [show (x^2)⁻¹ * (x*z)^2 = (x⁻¹*z*(x⁻¹)⁻¹)*z by
    simp only [pow_two, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]]
  exact Z.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hz _) hz

-- X = D_i, F = F_i.  At i = 0 use Z = H_M; subsequently Z = F_{i-1}.
-- The span invariant records the product decomposition modulo H_D.
private structure State (w : Witness P) (e : w.M ≃* w.N) (X Z F L : Subgroup P) : Prop where
  opt : Opt w.D (mass w.D) F (cdK w.M ⊔ L)
  el : Escape.El L
  shift : L ≤ w.SD ⊔ send e L
  xd : X ≤ w.D
  dec : w.D ⊓ send e X ≤ X
  zh : Z ≤ w.HM
  meet : X ⊓ w.HD = F
  lift : F ≤ send e Z
  span : ∀ t ∈ w.N, ∃ x z : w.M, (x : P) ∈ X ∧ (z : P) ∈ Z ∧
    (e (x*z) : P)⁻¹ * t ∈ w.HD
  square : ∀ x ∈ X, ∀ z ∈ Z, (x^2)⁻¹ * (x*z)^2 ∈ F

namespace Data

variable (d : Data w) (e : w.M ≃* w.N) {Z F L : Subgroup P}
include d

private theorem start : State w e w.D w.HM w.HD w.SD := by
  haveI : w.HM.Normal := CD.topRule.inside_normal _
  refine ⟨by rw [d.join]; exact best _, fun _ h => (mem_B.mp h).2.1, le_sup_left,
    le_rfl, inf_le_left, le_rfl, inf_eq_right.mpr (best _).left, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx⟩ := e.surjective ⟨a, (best w.N).left (d.hdN ha)⟩
    have eq : (e x : P) = a := congrArg w.N.subtype hx
    exact ⟨x, (Escape.rule_mem CD.topRule e x).mp (eq.symm ▸ d.hdN ha), eq⟩
  · intro t ht
    obtain ⟨y, hy⟩ := e.surjective ⟨t, ht⟩
    have h : (y : P) ∈ w.N ⊔ w.HM := by rw [sup_comm, d.plane]; exact mem_top _
    obtain ⟨x, xn, z, zh, eq⟩ := mem_sup_of_normal_left.mp h
    have zm := (best w.M).left zh
    have xm : x ∈ w.M := (w.M.mul_mem_cancel_right zm).mp (eq.symm ▸ y.property)
    refine ⟨⟨x, xm⟩, ⟨z, zm⟩, ⟨xm, xn⟩, zh, ?_⟩
    rw [show (⟨x, xm⟩ : w.M) * ⟨z, zm⟩ = y from Subtype.ext eq,
      hy, inv_mul_cancel]
    exact w.HD.one_mem
  · intro x hx z hz
    have zm := (best w.M).left hz
    have sq : (x*z)^2 ∈ w.N := by
      obtain ⟨f, _, ker⟩ := quotient_map w.N w.klein.some
      rw [← ker, map_pow]
      exact (by decide : ∀ a : Klein, a^2 = 1) _
    exact d.meet.le ⟨sqdiff _ _ _ hz, w.D.mul_mem (w.D.inv_mem (w.D.pow_mem hx _))
      ⟨w.M.pow_mem (w.M.mul_mem hx.1 zm) _, sq⟩⟩

-- At a terminal step the squares in N/H_D are all already represented
-- by images of squares from X. Their number cannot exceed that for D/H_D.
private theorem terminal (s : State w e X Z F L) (stable : send e F ≤ w.HD) : False := by
  haveI : w.HD.Normal := CD.topRule.inside_normal _
  let π := QuotientGroup.mk' w.HD
  let I := {x : w.M // (x : P) ∈ X}
  let p : I → P ⧸ w.HD := fun x => π ((e x.val : P)^2)
  let q : I → P ⧸ w.HD := fun x => π ((x.val : P)^2)
  have map_mem (a : w.M) (ha : (a : P) ∈ F) : (e a : P) ∈ w.HD :=
    stable ⟨a, ha, rfl⟩
  have sq (t : P) (ht : t ∈ w.N) : π (t^2) ∈ Set.range p := by
    obtain ⟨x, z, hx, hz, he⟩ := s.span t ht
    refine ⟨⟨x, hx⟩, ?_⟩
    have eq : π (e (x*z)) = π t := QuotientGroup.eq.mpr he
    change π ((e x : P)^2) = π (t^2)
    rw [map_pow π t, ← eq, ← map_pow]
    apply QuotientGroup.eq.mpr
    have h := map_mem ((x^2)⁻¹ * (x*z)^2) (s.square _ hx _ hz)
    rw [map_mul, map_inv, map_pow, map_pow, coe_mul, coe_inv, coe_pow, coe_pow] at h
    exact h
  have sub (a : I) : q a ∈ Set.range p := sq _ (s.xd a.property).2
  have sep (a b : I) (h : q a = q b) : p a = p b := by
    have h' : ((a.val : P)^2)⁻¹ * (b.val : P)^2 ∈ w.HD := QuotientGroup.eq.mp h
    have r := map_mem ((a.val^2)⁻¹ * b.val^2) (s.meet.le
      ⟨X.mul_mem (X.inv_mem (X.pow_mem a.property _)) (X.pow_mem b.property _), h'⟩)
    rw [map_mul, map_inv, map_pow, map_pow, coe_mul, coe_inv, coe_pow, coe_pow] at r
    exact QuotientGroup.eq.mpr r
  obtain ⟨t, ht, out⟩ := w.square_outside d.full
  obtain ⟨a, ha⟩ := sq t ht
  obtain ⟨b, hb⟩ := (pigeon p q sub sep).1 a
  have h : ((b.val : P)^2)⁻¹ * t^2 ∈ w.HD := QuotientGroup.eq.mp (hb.trans ha)
  exact out ((w.M.mul_mem_cancel_left (w.M.inv_mem (w.M.pow_mem b.val.property 2))).mp
    ((best w.D).left h).1)

private theorem step (s : State w e X Z F L) :
    State w e (w.D ⊓ send e X) F (w.HD ⊓ send e F) (w.SD ⊔ send e L) ∧
    Nat.card ↥(w.HD ⊓ send e F) < Nat.card F := by
  haveI : w.HD.Normal := CD.topRule.inside_normal _
  have fx : F ≤ X := s.meet.ge.trans inf_le_left
  have fa : F ≤ w.HD := s.meet.ge.trans inf_le_right
  have o := (s.opt.enlarge (show w.D ≤ w.M from inf_le_left)).send e
  have out : ¬ send e F ≤ w.HD := d.terminal e s
  have span := (d.cover o).resolve_left out
  -- The new full drop covers the missing H_N-cosets. Thus f(X) H_D = N.
  have onto : w.N ≤ send e X ⊔ w.HD := by
    intro t ht
    obtain ⟨x, z, hx, hz, he⟩ := s.span t ht
    have hn : w.HN ≤ send e X ⊔ w.HD :=
      span.ge.trans (sup_le le_sup_right ((send_mono e fx).trans le_sup_left))
    have h : (e (x*z) : P) ∈ send e X ⊔ w.HD := by
      rw [map_mul, coe_mul]
      exact (send e X ⊔ w.HD : Subgroup P).mul_mem (mem_sup_left ⟨x, hx, rfl⟩)
        (hn ((Escape.rule_mem CD.topRule e z).mpr (s.zh hz)))
    simpa only [mul_inv_cancel_left] using
      (send e X ⊔ w.HD : Subgroup P).mul_mem h (mem_sup_right he)
  obtain ⟨op, el⟩ := d.advance e s.opt s.el s.shift
  refine ⟨⟨op, el, sup_le_sup_left (send_mono e s.shift) _, inf_le_left,
    inf_le_inf_left _ (send_mono e s.dec), fa.trans d.hdM, ?_, inf_le_right, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨⟨_, ⟨x, hx, rfl⟩⟩, ha⟩
      have hm := (Escape.rule_mem CD.topRule e x).mp (d.hdN ha)
      exact ⟨ha, ⟨x, s.meet.le ⟨hx, d.meet.le ⟨hm, s.xd hx⟩⟩, rfl⟩⟩
    · exact fun _ h => ⟨⟨(best _).left h.1, send_mono e fx h.2⟩, h.1⟩
  · intro t ht
    obtain ⟨_, ⟨y, hy, rfl⟩, a, ha, eq⟩ := mem_sup_of_normal_right.mp (onto ht)
    obtain ⟨x, hx, z, hz, eq'⟩ := mem_sup_of_normal_right.mp (onto (s.xd hy).2)
    have xd : x ∈ w.D := (w.D.mul_mem_cancel_right ((best _).left hz)).mp
      (eq'.symm ▸ s.xd hy)
    have xx := s.dec ⟨xd, hx⟩
    have zx := (X.mul_mem_cancel_left xx).mp (show x * z ∈ X by rw [eq']; exact hy)
    let u : w.M := ⟨x, xd.1⟩
    let v : w.M := ⟨z, (s.xd zx).1⟩
    refine ⟨u, v, ⟨xd, hx⟩, s.meet.le ⟨zx, hz⟩, ?_⟩
    rw [show u * v = y from Subtype.ext eq', ← eq]
    change (e y : P)⁻¹ * ((e y : P) * a) ∈ w.HD
    rwa [inv_mul_cancel_left]
  · intro x hx z hz
    refine ⟨sqdiff _ _ _ (fa hz), ?_⟩
    obtain ⟨a, ha, rfl⟩ := hx.2
    obtain ⟨b, hb, rfl⟩ := s.lift hz
    refine ⟨(a^2)⁻¹ * (a*b)^2, s.square _ ha _ hb, ?_⟩
    change (e ((a^2)⁻¹ * (a*b)^2) : P) = ((e a : P)^2)⁻¹ * ((e a : P)*(e b : P))^2
    rw [map_mul, map_inv, map_pow, map_pow, map_mul, coe_mul, coe_inv, coe_pow, coe_pow,
      coe_mul]
  · have lt : w.HD ⊓ send e F < send e F :=
      ⟨inf_le_right, fun l => out (l.trans inf_le_left)⟩
    exact (card_strict lt).trans_eq (send_card e (s.opt.left.trans inf_le_left))

private theorem contradiction : False := by
  let f := w.iso.some
  have chain (i : ℕ) : ∃ X Z F L, State w f X Z F L ∧ Nat.card F + i ≤ Nat.card w.HD := by
    induction i with
    | zero => exact ⟨_, _, _, _, d.start f, le_rfl⟩
    | succ i ih =>
      obtain ⟨X, Z, F, L, s, h⟩ := ih
      obtain ⟨t, lt⟩ := d.step f s
      exact ⟨_, _, _, _, t, by omega⟩
  obtain ⟨_, _, _, _, _, le⟩ := chain (Nat.card w.HD + 1)
  omega

end Data
end O5Plane

/-- [CLOSED-VERIFIED] L4b/leaf_O5d_2_draft.md: uniform plane transport, incomparable towers. -/
theorem leaf_O5d_1 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.apart w) : False := by
  exact (O5Plane.setup c hb plane hs middle).contradiction

/-- [CLOSED-VERIFIED] L4b/leaf_O5d_2_draft.md: uniform plane transport, escaping line. -/
theorem leaf_O5d_2 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.escaping w) : False := by
  exact (O5Plane.setup c hb plane hs middle).contradiction


#print axioms leaf_O5d_1
#print axioms leaf_O5d_2
end
end OMA.Sk163306
