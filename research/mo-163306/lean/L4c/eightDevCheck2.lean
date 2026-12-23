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

theorem exists_minWitness (w : Witness P) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (v : Witness Q), IsMinWitness v := by sorry










theorem no_four_klein (e : Four ≃* Klein) : False := by sorry






theorem split_N0 (w : Witness P) : w.M = w.N ∨ w.M ≠ w.N := Classical.em _

/-- [CLOSED-ELEMENTARY] CASETREE L1, quotient obstruction (H1). -/
theorem leaf_L1 (w : Witness P) (h : w.M = w.N) : False := by sorry





theorem Witness.ne (w : Witness P) : w.M ≠ w.N := leaf_L1 w

theorem split_N1 (w : Witness P) : w.M ⊔ w.N ≠ ⊤ ∨ w.M ⊔ w.N = ⊤ :=
  (Classical.em _).symm

def Witness.Intermediate (w : Witness P) (G : Subgroup P) : Prop :=
  w.N < G ∧ G < ⊤

omit [Finite P] in
private theorem quotient_map {A : Type} [Group A] (X : Subgroup P) [X.Normal]
    (e : P ⧸ X ≃* A) :
    ∃ f : P →* A, Function.Surjective f ∧ ∀ x, f x = 1 ↔ x ∈ X :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' X),
    e.surjective.comp (QuotientGroup.mk'_surjective X),
    fun x => e.map_eq_one_iff.trans (QuotientGroup.eq_one_iff x)⟩

private theorem klein_line (w : Witness P) (f : P →* Klein) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 1 ↔ x ∈ w.N) (u : Klein) (hu : u ≠ 1) :
    ∃ G, w.Intermediate G ∧ ∀ x, x ∈ G ↔ f x = 1 ∨ f x = u := by
  let L : Subgroup Klein :=
    { carrier := {z | z = 1 ∨ z = u}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        change a = 1 ∨ a = u at ha
        change b = 1 ∨ b = u at hb
        change a * b = 1 ∨ a * b = u
        have hu2 := (by decide : ∀ z : Klein, z * z = 1) u
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hu2]
      inv_mem' := by sorry



























-- The two isomorphic groups have the same number of elements killed by n.
-- If all such elements of Y lie in X, their inclusion into X must be onto.
private theorem transfer_power {X Y : Subgroup P} (e : X ≃* Y)
    {x : P} {n : ℕ} (hx : x ∈ X) (hy : x ∉ Y) (hp : x ^ n = 1) :
    ∃ y : P, y ∈ Y ∧ y ∉ X ∧ y ^ n = 1 := by
  by_contra! h
  let T := {z : X // z ^ n = 1}
  have pow_image (z : T) : (e z.val : P) ^ n = 1 := by
    rw [← Subgroup.coe_pow, ← map_pow, z.property, map_one, Subgroup.coe_one]
  have mem_image (z : T) : (e z.val : P) ∈ X :=
    Classical.byContradiction fun hz => h _ (e z.val).property hz (pow_image z)
  let g : T → T := fun z => ⟨⟨_, mem_image z⟩, Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact pow_image z)⟩
  have inj : Function.Injective g := by sorry



















private theorem even_of_proper (w : Witness P) (h : w.M ⊔ w.N ≠ ⊤)
    (a : P →* Four) (hk : ∀ x, a x = 1 ↔ x ∈ w.M) :
    ∀ x ∈ w.N, a x ^ 2 = 1 := by
  intro x hx
  by_contra hodd
  apply h
  apply top_unique
  intro y _
  have move (z : P) (hz : z ∈ w.N) (he : a y = a z) : y ∈ w.M ⊔ w.N := by sorry

















/-- [CLOSED-ELEMENTARY] aletheia/r1_no/draft_1.md §2, Theorem 4.
Minimise the two-power exponent of an element mapping to a generator of C₄. -/
theorem leaf_L2 (w : Witness P) (hne : w.M ≠ w.N) (h : w.M ⊔ w.N ≠ ⊤) : False := by
  classical
  obtain ⟨e⟩ := w.iso
  obtain ⟨a, ha, ka⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨f, hf, kf⟩ := quotient_map w.N w.klein.some
  have even := even_of_proper w h a ka
  have hK : w.Intermediate (w.M ⊔ w.N) := by
    refine ⟨⟨le_sup_right, fun le => hne ?_⟩, lt_top_iff_ne_top.mpr h⟩
    exact Subgroup.eq_of_le_of_card_ge (le_sup_left.trans le) (Nat.card_congr e.toEquiv).ge
  have ex : ∃ k : ℕ, ∃ x : P, a x ^ 2 ≠ 1 ∧ x ^ (2 ^ k) = 1 := by
    obtain ⟨u, hu⟩ : ∃ u : Four, u ^ 2 ≠ 1 := by decide
    obtain ⟨x, hx⟩ := ha u
    obtain ⟨k, hk⟩ := w.two x
    exact ⟨k, x, by rw [hx]; exact hu, hk⟩
  obtain ⟨x, hodd, hx⟩ := Nat.find_spec ex
  obtain ⟨G, hG, memG⟩ := klein_line w f hf kf (f x) (fun he => hodd (even x ((kf x).mp he)))
  cases hk : Nat.find ex with
  | zero =>
    rw [hk, pow_zero, pow_one] at hx
    exact hodd (by rw [hx, map_one, one_pow])
  | succ k =>
    rw [hk, pow_succ', pow_mul] at hx
    have hn : x ^ 2 ∈ w.N := (kf _).mp (by
      rw [map_pow]; exact (by decide : ∀ z : Klein, z ^ 2 = 1) _)
    have hm : x ^ 2 ∉ w.M := fun hmem => hodd (by rw [← map_pow]; exact (ka _).mpr hmem)
    obtain ⟨y, hy, hyN, hyp⟩ := transfer_power e.symm hn hm hx
    obtain ⟨i⟩ := w.overIso _ _ hK.1 hK.2 hG.1 hG.2
    obtain ⟨z, hz, hzK, hzp⟩ := transfer_power i (Subgroup.mem_sup_left hy) (fun hG' => by
      have he := ((memG y).mp hG').resolve_left (fun h1 => hyN ((kf _).mp h1))
      have hn' := (kf (y⁻¹ * x)).mp (by rw [map_mul, map_inv, he, inv_mul_cancel])
      have h1 := even _ hn'
      rw [map_mul, map_inv, (ka _).mpr hy, inv_one, one_mul] at h1
      exact hodd h1) hyp
    have he := ((memG z).mp hz).resolve_left (fun h1 => hzK (Subgroup.mem_sup_right ((kf _).mp h1)))
    have hzodd : a z ^ 2 ≠ 1 := by sorry









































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
    Nat.card (A.inside X) = Nat.card (A.inside Y) := by sorry






theorem inside_normal (A : Rule) (X : Subgroup P) [X.Normal] : (A.inside X).Normal := by
  constructor
  intro y hy g
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  let e : X ≃* X := MulAut.conjNormal g
  have he : e x ∈ A.obj X := by sorry









private theorem inside_subgroupOf (A : Rule) (X : Subgroup P) :
    (A.inside X).subgroupOf X = A.obj X := by sorry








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
  have he : (J.subgroupOf X).map e.toMonoidHom = J.subgroupOf Y := by sorry









end Rule

/-- F13: common characteristic-subgroup descent (aletheia/r2_no/draft_2.md, Lemma 10). -/
theorem descent (w : Witness P) (hmin : IsMinWitness w) (A C : Rule)
    (J : Subgroup P) (hne : J ≠ ⊥) (hM : A.inside w.M = J) (hN : A.inside w.N = J)
    (hG : ∀ G, w.Intermediate G → C.inside G = J) : False := by
  have : J.Normal := hN ▸ A.inside_normal w.N
  have jm : J ≤ w.M := hM ▸ A.inside_le _
  have jn : J ≤ w.N := hN ▸ A.inside_le _
  let f := QuotientGroup.mk' J
  have hf := QuotientGroup.mk'_surjective J
  have lift (G : Subgroup (P ⧸ J)) (h₁ : w.N.map f < G) (h₂ : G < ⊤) :
      w.Intermediate (G.comap f) := by
    have lo := (Subgroup.comap_lt_comap_of_surjective hf).mpr h₁
    have hi := (Subgroup.comap_lt_comap_of_surjective hf).mpr h₂
    rw [Subgroup.comap_map_eq_self (show f.ker ≤ w.N by rw [QuotientGroup.ker_mk']; exact jn)] at lo
    rw [Subgroup.comap_top] at hi
    exact ⟨lo, hi⟩
  have hlt : Nat.card (P ⧸ J) < Nat.card P := by sorry




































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
    (e : G ≃* H) {z : G} (hz : z ∈ elementaryCenter G) : e z ∈ elementaryCenter H := by sorry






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
    z ∈ B X ↔ z ∈ X ∧ z ^ 2 = 1 ∧ z ∈ Subgroup.centralizer (X : Set P) := by sorry

















def squareRule : Rule where
  obj G _ _ := Subgroup.closure (Set.range fun x : G => x ^ 2)
  transport := by
    intro G H _ _ _ _ e
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e.toMonoidHom x, (map_pow _ _ _).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      exact ⟨z ^ 2, ⟨z, rfl⟩, map_pow e z 2⟩

theorem square_le {X Y : Subgroup P} :
    squareRule.inside X ≤ Y ↔ ∀ x ∈ X, x ^ 2 ∈ Y := by sorry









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
    (h : w.Intermediate G) : f G ≤ w.lineMax f := by sorry






theorem lineMax_le (w : Witness P) (f : Subgroup P → ℕ) (n : ℕ)
    (h : ∀ G, w.Intermediate G → f G ≤ n) : w.lineMax f ≤ n := by sorry




def d (w : Witness P) := w.lineMax fun G => Nat.log 2 ((w.fixed G).relIndex w.W)

theorem indexM (w : Witness P) : w.M.index = 4 := by sorry



theorem indexN (w : Witness P) : w.N.index = 4 := by sorry




theorem covered (w : Witness P) (x : P) : ∃ G, w.Intermediate G ∧ x ∈ G := by sorry








theorem index_line (w : Witness P) {G : Subgroup P} (h : w.Intermediate G) :
    w.N.relIndex G = 2 ∧ G.index = 2 := by sorry










theorem two_lines (w : Witness P) :
    ∃ G H, w.Intermediate G ∧ w.Intermediate H ∧ G ⊔ H = ⊤ := by sorry













theorem square_outside (w : Witness P) (h : w.M ⊔ w.N = ⊤) :
    ∃ x ∈ w.N, x ^ 2 ∉ w.M := by sorry











theorem W_nontrivial (w : Witness P) (h : w.M ⊔ w.N = ⊤) : w.W ≠ ⊥ := by sorry



















private theorem squares_of_extra_center (w : Witness P) {G : Subgroup P}
    (hg : w.Intermediate G) (hex : ¬ B G ≤ w.N) :
    squareRule.inside G ≤ squareRule.inside w.N := by
  have lo : w.N ≤ B G ⊔ w.N := le_sup_right
  have hi : B G ⊔ w.N ≤ G := sup_le (centerRule.inside_le _) hg.1.le
  have prod := Subgroup.relIndex_mul_relIndex _ _ _ lo hi
  rw [(w.index_line hg).1] at prod
  have eq : B G ⊔ w.N = G := by sorry





















end Witness

theorem split_N2 (w : Witness P) : w.W ≤ w.D ∨ ¬ w.W ≤ w.D := Classical.em _

namespace Escape

set_option linter.unusedSectionVars false
open Subgroup
open scoped commutatorElement

/-! H3.2. The intersection `L` of the largest elementary abelian subgroups
is intrinsic. To bound their order on every line it suffices to bound it on
one line not containing z, then transport the bound by isomorphism. -/

variable {X Y A H : Subgroup P} {x y z : P}

def El (X : Subgroup P) := ∀ x ∈ X, x ^ 2 = (1 : P)

theorem El.comm (h : El X) (hx : x ∈ X) (hy : y ∈ X) : x * y = y * x := by sorry




theorem card_index (h : A ≤ X) : A.relIndex X * Nat.card A = Nat.card X := by sorry



theorem double_card (le : A ≤ X) (hx : x ∈ X) (hne : x ∉ A)
    (hc : ∀ y ∈ X, y ∈ A ∨ y * x ∈ A) : Nat.card X = 2 * Nat.card A := by
  have hi : A.relIndex X = 2 := by sorry








theorem extend (hA : El A) (hx : x ^ 2 = 1) (c : ∀ a ∈ A, a * x = x * a) (hn : x ∉ A) :
    ∃ T : Subgroup P, El T ∧ Nat.card T = 2 * Nat.card A ∧
      ∀ y, y ∈ T ↔ y ∈ A ∨ y * x ∈ A := by
  have xx : x * x = 1 := by rw [← sq, hx]
  have cancel (y : P) : y * x * x = y := by rw [mul_assoc, xx, mul_one]
  have move (y : P) (h : y * x ∈ A) : y * x = x * y := by
    simpa [mul_assoc, xx] using (congrArg (· * x) (c _ h))
  let T : Subgroup P :=
    { carrier := {y | y ∈ A ∨ y * x ∈ A}
      one_mem' := Or.inl A.one_mem
      mul_mem' := by
        intro a b ha hb
        change a * b ∈ A ∨ a * b * x ∈ A
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (A.mul_mem ha hb)
        · exact Or.inr (by rw [mul_assoc]; exact A.mul_mem ha hb)
        · exact Or.inr (by rw [mul_assoc, c b hb, ← mul_assoc]; exact A.mul_mem ha hb)
        · left
          have := A.mul_mem ha hb
          rwa [← mul_assoc, mul_assoc a x b, ← move b hb, ← mul_assoc, cancel] at this
      inv_mem' := by sorry



































def Best (X A : Subgroup P) : Prop :=
  A ≤ X ∧ El A ∧ ∀ H : Subgroup P, H ≤ X → El H → Nat.card H ≤ Nat.card A

theorem exists_best (X : Subgroup P) : ∃ A, Best X A := by sorry





def L (X : Subgroup P) : Subgroup P := ⨅ A, ⨅ _ : Best X A, A

theorem memL : x ∈ L X ↔ ∀ A, Best X A → x ∈ A := by simp [L]

theorem Lle (X : Subgroup P) : L X ≤ X := by sorry



theorem Lel (X : Subgroup P) : El (L X) := by sorry



theorem central_L (hx : x ∈ X) (h2 : x ^ 2 = 1)
    (hc : ∀ a ∈ X, a ^ 2 = 1 → a * x = x * a) : x ∈ L X := by
  apply memL.mpr
  intro A ha
  by_contra hn
  obtain ⟨T, ht, sz, m⟩ := extend ha.2.1 h2 (fun a h => hc a (ha.1 h) (ha.2.1 _ h)) hn
  have sub : T ≤ X := by sorry












variable {Q : Type} [Group Q] [Finite Q]

theorem el_map (f : P →* Q) (h : El A) : El (A.map f) := by sorry



theorem el_sub (h : El A) : El (A.subgroupOf X) := by sorry



theorem top_best (A : Subgroup X) : Best ⊤ A ↔ Best X (A.map X.subtype) := by sorry














theorem top_best_iso (e : P ≃* Q) (h : Best ⊤ A) : Best ⊤ (A.map e.toMonoidHom) := by sorry






def core : Rule where
  obj G _ _ := L (⊤ : Subgroup G)
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv, memL, memL]
    constructor
    · intro h A ha
      have := h _ (top_best_iso e.symm ha)
      simpa only [mem_map_equiv, MulEquiv.symm_symm, MulEquiv.apply_symm_apply] using this
    · intro h A ha
      exact mem_map_equiv.mp (h _ (top_best_iso e ha))

theorem core_eq (X : Subgroup P) : core.inside X = L X := by sorry














theorem Lcard (e : X ≃* Y) : Nat.card (L X) = Nat.card (L Y) := by sorry



theorem Lnormal (X : Subgroup P) [X.Normal] : (L X).Normal := by sorry



theorem best_iso (e : X ≃* Y) (ha : Best X A) (hb : Best Y H) :
    Nat.card A = Nat.card H := by sorry











-- Subtract the common part of two isomorphic finite sets by pigeonhole.
theorem move {p : X → Prop} {q : Y → Prop} (e : X ≃* Y)
    (ep : ∀ a, p a → q (e a)) (sub : ∀ b : Y, q b → (b : P) ∈ X →
      ∃ a : X, p a ∧ (a : P) = b) (a : X) (ha : p a) (hne : (a : P) ∉ Y) :
    ∃ b : Y, q b ∧ (b : P) ∉ X := by
  by_contra! h
  let T := {x : X // p x}
  have ex (x : T) : ∃ y : T, (y.val : P) = e x.val := by
    obtain ⟨y, hy, eq⟩ := sub _ (ep _ x.property) (h _ (ep _ x.property))
    exact ⟨⟨y, hy⟩, eq⟩
  choose f hf using ex
  have inj : Function.Injective f := by sorry




















def CI (G : Type) [Group G] (x : G) : Prop := x ^ 2 = 1 ∧ ∀ y : G, y ^ 2 = 1 → y*x = x*y

theorem CI_map (e : X ≃* Y) (x : X) (h : CI X x) : CI Y (e x) := by sorry





theorem sq_sub {a : X} : a ^ 2 = 1 ↔ (a : P) ^ 2 = 1 := by sorry


-- u is the escaping central involution of N, z the unique exterior
-- direction of involutions in M.
structure Axis (w : Witness P) (u z : P) : Prop where
  hu : u ∈ w.W
  um : u ∉ w.M
  hz : z ∈ w.M
  zn : z ∉ w.N
  z2 : z ^ 2 = 1
  zc : ∀ x ∈ w.M, x ^ 2 = 1 → x*z = z*x
  only : ∀ x ∈ w.M, x ^ 2 = 1 → x ∈ w.N ∨ x*z ∈ w.N

variable {w : Witness P} {u : P}

theorem even_part (hu : u ∉ w.M) (hu2 : u ^ 2 = 1) (hx : x ^ 2 ∈ w.M) :
    x ∈ w.M ∨ x*u ∈ w.M := by sorry







theorem axes (escape : ¬ w.W ≤ w.D) : ∃ u z, Axis w u z := by
  obtain ⟨u, hu, hD⟩ := SetLike.not_le_iff_exists.mp escape
  obtain ⟨un, u2, uc⟩ := mem_B.mp hu
  have um : u ∉ w.M := fun h => hD ⟨h, un⟩
  have un' : CI w.N ⟨u,un⟩ :=
    ⟨sq_sub.mpr u2, fun y _ => Subtype.ext (mem_centralizer_iff.mp uc y y.property)⟩
  have sub (b : w.M) (hb : CI w.M b) (hn : (b : P) ∈ w.N) :
      ∃ a : w.N, CI w.N a ∧ (a : P) = b := by
    refine ⟨⟨b,hn⟩, ⟨sq_sub.mpr ((sq_sub (a := b)).mp hb.1), ?_⟩, rfl⟩
    intro a ha
    apply Subtype.ext
    have fix (x : P) (hx : x ∈ w.M) (h2 : x ^ 2 = 1) : x*b = (b : P)*x :=
      congrArg w.M.subtype (hb.2 ⟨x,hx⟩ (sq_sub.mpr h2))
    have h2 := sq_sub.mp ha
    rcases even_part um u2 (show (a : P) ^ 2 ∈ w.M by rw [h2]; exact w.M.one_mem) with h | h
    · exact fix _ h h2
    · have c : Commute (a : P) u := mem_centralizer_iff.mp uc _ a.property
      have eq := fix _ h (by rw [c.mul_pow, h2, u2, mul_one])
      rw [mul_assoc, ← mem_centralizer_iff.mp uc _ hn, ← mul_assoc, ← mul_assoc, mul_left_inj] at eq
      exact eq
  obtain ⟨⟨z, hz⟩, hz', zn⟩ := move w.iso.some.symm (CI_map _) sub _ un' um
  have h2 : z ^ 2 = 1 := sq_sub.mp hz'.1
  have hc (x : P) (hx : x ∈ w.M) (h : x ^ 2 = 1) : x*z = z*x :=
    congrArg w.M.subtype (hz'.2 ⟨x,hx⟩ (sq_sub.mpr h))
  refine ⟨u, z, hu, um, hz, zn, h2, hc, ?_⟩
  let T := {a : w.N // a ^ 2 = 1}
  let S := {a : w.M // a ^ 2 = 1}
  let e := w.iso.some
  have E : S ≃ T :=
    { toFun := fun a => ⟨e a.val, by rw [← map_pow, a.property, map_one]⟩
      invFun := fun a => ⟨e.symm a.val, by rw [← map_pow, a.property, map_one]⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun a => Subtype.ext (e.apply_symm_apply _) }
  have ex (a : T) : ∃ b : S, (b.val : P) = a.val ∨
      ((b.val : P)*z = (a.val : P)*u ∧ (b.val : P) ∉ w.N) := by
    have ha := sq_sub.mp a.property
    rcases even_part um u2 (show (a.val : P)^2 ∈ w.M by rw [ha]; exact w.M.one_mem) with h | h
    · exact ⟨⟨⟨_, h⟩, sq_sub.mpr ha⟩, Or.inl rfl⟩
    · have c : Commute (a.val : P) u := mem_centralizer_iff.mp uc _ a.val.property
      have p : ((a.val : P)*u)^2 = 1 := by rw [c.mul_pow, ha, u2, mul_one]
      have q : Commute ((a.val : P)*u) z := hc _ h p
      refine ⟨⟨⟨_, w.M.mul_mem h hz⟩, sq_sub.mpr (by
        change ((a.val : P)*u*z)^2 = 1
        rw [q.mul_pow, p, h2, mul_one])⟩, Or.inr ⟨?_, ?_⟩⟩
      · change (a.val : P)*u*z*z = _
        rw [mul_assoc, ← sq, h2, mul_one]
      · exact fun h => zn ((w.N.mul_mem_cancel_left (w.N.mul_mem a.val.property un)).mp h)
  choose f hf using ex
  have inj : Function.Injective (E ∘ f) := by sorry





































































theorem pair_line (hg : w.Intermediate X) (hx : x ∈ X) (hy : y ∈ X)
    (xn : x ∉ w.N) (yn : y ∉ w.N) : x*y ∈ w.N := by
  obtain ⟨a, ha, h⟩ := relIndex_eq_two_iff.mp (w.index_line hg).1
  have m : x*a ∈ w.N := ((h x hx).resolve_right (fun z => xn z.1)).1
  have k : a⁻¹*y ∈ w.N := by sorry








theorem product_D (w : Witness P) (m : x ∉ w.M) (n : y ∉ w.M)
    (mx : x ^ 2 = 1) (my : y ^ 2 = 1) : x*y ∈ w.M :=
  (even_part n my (show x ^ 2 ∈ w.M by rw [mx]; exact w.M.one_mem)).resolve_left m

def Thin (w : Witness P) (X : Subgroup P) : Prop :=
  ∀ A : Subgroup P, A ≤ X → El A → ∀ x ∈ A, x ∉ w.D → ∀ y ∈ A, y ∉ w.D → x*y ∈ w.D

theorem Thin.bound (t : Thin w X) (ha : A ≤ X) (ea : El A) :
    Nat.card A ≤ 2 * Nat.card (A ⊓ w.D : Subgroup P) := by sorry










theorem Thin.max (t : Thin w X) (h : Best w.D H) (ha : A ≤ X) (ea : El A) :
    Nat.card A ≤ 2 * Nat.card H :=
  (t.bound ha ea).trans (Nat.mul_le_mul_left _ (h.2.2 _ inf_le_right (fun _ hx => ea _ hx.1)))

theorem Thin.includeL (t : Thin w X) (h : Best w.D H)
    (sz : ∀ A, Best X A → Nat.card A = 2 * Nat.card H) : L w.D ≤ L X := by
  intro x hx
  apply memL.mpr
  intro A ha
  have eq := sz A ha
  have le := t.bound ha.1 ha.2.1
  have e : Best w.D (A ⊓ w.D) := by sorry












theorem append_best (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a) (h : Best w.D H) :
    ∃ T : Subgroup P, T ≤ X ∧ El T ∧ Nat.card T = 2 * Nat.card H ∧
      ∀ y, y ∈ T ↔ y ∈ H ∨ y*x ∈ H := by sorry









theorem thin_size (t : Thin w X) (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a) (h : Best w.D H)
    (A : Subgroup P) (ha : Best X A) : Nat.card A = 2 * Nat.card H := by sorry





theorem cutL (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a)
    (sz : ∀ H, Best w.D H → ∀ A, Best X A → Nat.card A = 2 * Nat.card H)
    (hy : y ∈ L X) (yd : y ∈ w.D) : y ∈ L w.D := by sorry












namespace Axis

variable (a : Axis w u z)
include a

theorem un : u ∈ w.N := (mem_B.mp a.hu).1
theorem u2 : u ^ 2 = 1 := (mem_B.mp a.hu).2.1
theorem uc (hx : x ∈ w.N) : x*u = u*x := mem_centralizer_iff.mp (mem_B.mp a.hu).2.2 _ hx
theorem ud : u ∉ w.D := fun h => a.um h.1
theorem zd : z ∉ w.D := fun h => a.zn h.2
theorem uD : ∀ x ∈ w.D, x^2 = 1 → x*u = u*x := fun _ hx _ => a.uc hx.2
theorem zD : ∀ x ∈ w.D, x^2 = 1 → x*z = z*x := fun _ hx => a.zc _ hx.1

theorem thinN : Thin w w.N := by sorry




theorem thinM : Thin w w.M := by sorry








theorem off (hg : w.Intermediate X) (ho : z ∉ X) (hx : x ∈ X) (xn : x ∉ w.N)
    (h2 : x ^ 2 = 1) : x ∉ w.M := by sorry




theorem thinOff (hg : w.Intermediate X) (ho : z ∉ X) : Thin w X := by
  intro A le el
  by_cases h : A ≤ w.N
  · exact a.thinN _ h el
  obtain ⟨v, hv, vn⟩ := SetLike.not_le_iff_exists.mp h
  have out (b : P) (hb : b ∈ A) (bn : b ∉ w.N) := a.off hg ho (le hb) bn (el _ hb)
  have mn (b : P) (hb : b ∈ A) (bd : b ∉ w.D) : b ∉ w.N := by sorry















theorem sizeN (H : Subgroup P) (h : Best w.D H) (A : Subgroup P) (ha : Best w.N A) :
    Nat.card A = 2 * Nat.card H := thin_size a.thinN inf_le_right a.un a.ud a.u2 a.uD h A ha

theorem sizeM (H : Subgroup P) (h : Best w.D H) (A : Subgroup P) (ha : Best w.M A) :
    Nat.card A = 2 * Nat.card H := thin_size a.thinM inf_le_left a.hz a.zd a.z2 a.zD h A ha

theorem inclN : L w.D ≤ L w.N := by sorry



theorem inclM : L w.D ≤ L w.M := by sorry



theorem cutN (hx : x ∈ L w.N) (hd : x ∈ w.D) : x ∈ L w.D :=
  cutL inf_le_right a.un a.ud a.u2 a.uD a.sizeN hx hd

theorem cutM (hx : x ∈ L w.M) (hd : x ∈ w.D) : x ∈ L w.D :=
  cutL inf_le_left a.hz a.zd a.z2 a.zD a.sizeM hx hd

theorem uL : u ∈ L w.N := central_L a.un a.u2 (fun _ h _ => a.uc h)
theorem zL : z ∈ L w.M := central_L a.hz a.z2 a.zc

theorem partsN (hx : x ∈ L w.N) : x ∈ L w.D ∨ x*u ∈ L w.D := by sorry





theorem partsM (hx : x ∈ L w.M) : x ∈ L w.D ∨ x*z ∈ L w.D := by sorry





theorem offLine : ∃ G, w.Intermediate G ∧ z ∉ G := by sorry







theorem sizeG (hg : w.Intermediate X) (H : Subgroup P) (h : Best w.D H)
    (A : Subgroup P) (ha : Best X A) : Nat.card A = 2 * Nat.card H := by sorry







theorem onL (hg : w.Intermediate X) (hz : z ∈ X) : L X ≤ L w.D := by
  intro b hb
  have bn : b ∈ w.N := by sorry



















theorem commonL (hg : w.Intermediate X) : L X = L w.D := by sorry











end Axis

theorem bracket (hx : x ∈ X) (hy : y ∈ Y) : ⁅x,y⁆ ∈ ⁅X,Y⁆ :=
  commutator_le.mp le_rfl _ hx _ hy

theorem norm_bracket (X : Subgroup P) [X.Normal] (hx : x ∈ X) (y : P) : ⁅y,x⁆ ∈ X :=
  commutator_le_right ⊤ X (bracket (mem_top _) hx)

theorem old (w : Witness P) (x y : P) : ⁅x,y⁆ ∈ w.D := by sorry





theorem split2 (hg : w.Intermediate X) (hx : x ∉ X) (y : P) : y ∈ X ∨ y*x ∈ X := by
  by_cases hy : y ∈ X
  · exact Or.inl hy
  obtain ⟨a,h⟩ := index_eq_two_iff.mp (w.index_line hg).2
  have m : y*a ∈ X := ((h y).resolve_right (fun z => hy z.1)).1
  have k : a⁻¹*x ∈ X := by sorry









theorem rule_mem (A : Rule) (e : X ≃* Y) (x : X) :
    (e x : P) ∈ A.inside Y ↔ (x : P) ∈ A.inside X := by sorry




theorem Lmem (e : X ≃* Y) (x : X) :
    (e x : P) ∈ L Y ↔ (x : P) ∈ L X := by sorry



def Fix (x : P) (A : Subgroup P) := ∀ l ∈ A, l*x = x*l

theorem Fix.mul (hx : Fix x A) (hy : Fix y A) : Fix (x*y) A := by sorry



theorem Fix.inv (hx : Fix x A) : Fix x⁻¹ A := by sorry



theorem fix_map (e : X ≃* Y) (x : X) (h : Fix (x : P) (L X)) : Fix (e x : P) (L Y) := by sorry







def Test (X : Subgroup P) (x : P) :=
  x ^ 2 = 1 ∧ Fix x (L X) ∧ ∀ g ∈ X, ⁅g,x⁆ ∈ L X

theorem test_map (e : X ≃* Y) (x : X) (t : Test X x) : Test Y (e x) := by sorry










theorem mul_bracket (x y z : P) : ⁅x*y,z⁆ = x*⁅y,z⁆*x⁻¹ * ⁅x,z⁆ := by sorry


theorem bracket_mul (x y z : P) : ⁅x,y*z⁆ = ⁅x,y⁆ * (y*⁅x,z⁆*y⁻¹) := by sorry


theorem flip_mem (h : ⁅x,y⁆ ∈ A) : ⁅y,x⁆ ∈ A :=
  commutatorElement_inv x y ▸ A.inv_mem h

/-! H3.3–4. The central lifts give square containment. Comparing the
orders of `F X = Φ(X) L(X)` on the kernels avoids choosing a generator
of N/D in the split quotient. Squaring F again gives a common descent. -/

structure Nice (w : Witness P) (x : P) : Prop where
  sq : x ^ 2 ∈ L w.D
  fix : Fix x (L w.D)
  central : ∀ g : P, ⁅g,x⁆ ∈ L w.D

theorem Nice.mul (h : Nice w x) (k : Nice w y) : Nice w (x*y) := by sorry












namespace Axis
variable (a : Axis w u z)
include a

theorem znice : Nice w z := by sorry





theorem unice : Nice w u := by sorry





theorem ztest (hg : w.Intermediate X) : Test X z := by sorry




theorem move_line (hg : w.Intermediate X) (ho : z ∉ X)
    (p : Subgroup P → P → Prop)
    (tr : ∀ {G H : Subgroup P}, w.Intermediate G → w.Intermediate H → (e : G ≃* H) →
      ∀ b : G, p G b → p H (e b))
    (src : ∀ {G}, w.Intermediate G → p G z)
    (back : ∀ {G}, w.Intermediate G → z ∈ G → ∀ b ∈ w.N, p X b → p G b) :
    ∃ b ∈ X, b ∉ w.N ∧ p X b := by
  obtain ⟨G,k,zh⟩ := w.covered z
  obtain ⟨e⟩ := w.overIso _ _ k.1 k.2 hg.1 hg.2
  have sub (b : X) (hb : p X b) (bg : (b : P) ∈ G) :
      ∃ c : G, p G c ∧ (c : P) = b := by
    have bn : (b : P) ∈ w.N := by sorry


















theorem backTest (hg : w.Intermediate X) (hk : w.Intermediate Y)
    (hy : z ∈ Y) (hb : Test X x) : Test Y x := by sorry













theorem liftTest (hg : w.Intermediate X) (ho : z ∉ X) :
    ∃ b ∈ X, b ∉ w.N ∧ Test X b :=
  a.move_line hg ho Test (fun _ _ e => test_map e) (fun h => a.ztest h)
    (fun h hz _ _ => a.backTest hg h hz)

theorem off_noncomm (hg : w.Intermediate X) (ho : z ∉ X) (hx : x ∈ X)
    (xn : x ∉ w.N) (xp : x ^ 2 = 1) (yn : y ∈ w.N) (ym : y ∉ w.M) (yp : y ^ 2 = 1) :
    x*y ≠ y*x := by sorry








theorem uz : z*u ≠ u*z := by
  obtain ⟨G,g,o⟩ := a.offLine
  obtain ⟨H,k,zh⟩ := w.covered z
  obtain ⟨b,bg,bn,bt⟩ := a.liftTest g o
  have incl : B G ≤ B H := by
    intro x hx
    obtain ⟨xg,x2,c⟩ := mem_B.mp hx
    have xn : x ∈ w.N := by
      by_contra xn
      exact a.off_noncomm g o xg xn x2 a.un a.um a.u2 (mem_centralizer_iff.mp c u (g.1.le a.un)).symm
    have xm : x ∈ w.M := by
      by_contra xm
      exact a.off_noncomm g o bg bn bt.1 xn xm x2 (mem_centralizer_iff.mp c b bg)
    refine mem_B.mpr ⟨k.1.le xn,x2,mem_centralizer_iff.mpr ?_⟩
    intro y yh
    by_cases yn : y ∈ w.N
    · exact mem_centralizer_iff.mp c _ (g.1.le yn)
    have e := mem_centralizer_iff.mp c _ (g.1.le (pair_line k yh zh yn a.zn))
    rw [mul_assoc y, ← a.zc _ xm x2, ← mul_assoc, ← mul_assoc, mul_left_inj] at e
    exact e
  obtain ⟨e⟩ := w.overIso _ _ k.1 k.2 g.1 g.2
  have eq := eq_of_le_of_card_ge incl (centerRule.card_inside e).le
  intro c
  have uh : u ∈ B H := by sorry


































theorem globalTest (hg : w.Intermediate X) (ho : z ∉ X) (t : Test X x) :
    Nice w x := by sorry












theorem niceG (hg : w.Intermediate X) : ∃ x ∈ X, x ∉ w.N ∧ Nice w x := by sorry





theorem niceM (x : P) (hx : x ∈ w.M) :
    ∃ b ∈ w.M, Nice w b ∧ x*b ∈ w.D := by sorry











end Axis

theorem Nice.square (h : Nice w x) (y : P) (hl : L w.D ≤ A) :
    (y*x)^2 ∈ A ↔ y^2 ∈ A := by
  have := Lnormal w.D
  let π := QuotientGroup.mk' (L w.D)
  have c : Commute (π y) (π x) := commutatorElement_eq_one_iff_mul_comm.mp (by
    rw [← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).mpr (h.central y))
  have eq : π ((y*x)^2) = π (y^2) := by sorry















def joinRule (A C : Rule) : Rule where
  obj G _ _ := A.obj G ⊔ C.obj G
  transport := by
    intro G H _ _ _ _ e
    rw [Subgroup.map_sup, A.transport e, C.transport e]

abbrev F (X : Subgroup P) := squareRule.inside X ⊔ L X

theorem F_eq (X : Subgroup P) : (joinRule squareRule core).inside X = F X := by sorry




theorem F_le (X : Subgroup P) : F X ≤ X := sup_le (squareRule.inside_le _) (Lle X)
theorem Fs (hx : x ∈ X) : x^2 ∈ F X := mem_sup_left (square_le.mp le_rfl _ hx)
theorem Fl (hx : x ∈ L X) : x ∈ F X := mem_sup_right hx

theorem Fcard (e : X ≃* Y) : Nat.card (F X) = Nat.card (F Y) := by sorry


namespace Axis
variable (a : Axis w u z)
include a

theorem fdn : F w.D ≤ F w.N := by sorry



theorem fdm : F w.D ≤ F w.M := by sorry



theorem sqM : squareRule.inside w.M ≤ F w.D := by sorry





theorem partsFM (hx : x ∈ F w.M) : x ∈ F w.D ∨ x*z ∈ F w.D := by sorry






theorem partsFN (hx : x ∈ F w.N) : x ∈ F w.D ∨ x*u ∈ F w.D := by sorry













theorem squareG (hg : w.Intermediate X) : squareRule.inside X ≤ F w.N := by sorry







theorem commonF (hg : w.Intermediate X) : F X = F w.N := by
  have le := a.squareG hg
  have l := a.commonL hg
  apply le_antisymm (sup_le le (l.le.trans (a.inclN.trans le_sup_right)))
  have fin : F w.D ≤ F X := by
    refine sup_le (square_le.mpr ?_) (l.ge.trans le_sup_right)
    exact fun _ h => Fs (hg.1.le h.2)
  have sqn : squareRule.inside w.N ≤ F X := square_le.mpr (fun _ h => Fs (hg.1.le h))
  have fu : u ∈ F X := by sorry




















end Axis

def squareOn (A : Rule) : Rule where
  obj G _ _ := Subgroup.closure {x | ∃ y ∈ A.obj G, y^2 = x}
  transport := by
    intro G H _ _ _ _ e
    rw [MonoidHom.map_closure, ← A.transport e]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨e y,mem_map_of_mem _ hy,(map_pow e y 2).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y^2,⟨y,hy,rfl⟩,map_pow e.toMonoidHom y 2⟩

theorem squareOn_le (A : Rule) :
    (squareOn A).inside X ≤ Y ↔ ∀ x ∈ A.inside X, x^2 ∈ Y := by sorry












abbrev FR := joinRule squareRule core

theorem squareF_le : (squareOn FR).inside X ≤ Y ↔ ∀ x ∈ F X, x^2 ∈ Y := by sorry


theorem common_zero (w : Witness P) (hm : IsMinWitness w) (A : Rule)
    (hg : ∀ G, w.Intermediate G → A.inside G = A.inside w.N)
    (inc : A.inside w.M ≤ A.inside w.N ∨ A.inside w.N ≤ A.inside w.M) :
    A.inside w.N = ⊥ := by
  have eq : A.inside w.M = A.inside w.N := by sorry









theorem Axis.fel (a : Axis w u z) (hm : IsMinWitness w) : El (F w.N) := by
  have he : (squareOn FR).inside w.N = ⊥ := by sorry















theorem Axis.zF (a : Axis w u z) (hm : IsMinWitness w) : Fix z (F w.D) :=
  fun l hl => a.zD _ (F_le _ hl) (a.fel hm l (a.fdn hl))

/-! H3.5–6. In the centralizer of L, the intrinsic commutator subgroup
`Delta` separates the two off-axis directions. Including centrality
modulo L in the transferred test avoids a separate derived-group bound. -/

def centralRule (A : Rule) : Rule where
  obj G _ _ := Subgroup.centralizer (A.obj G : Set G)
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff, ← A.transport e]
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      apply e.symm.injective
      rw [map_mul,map_mul]
      change e.symm (e x) * _ = _ * e.symm (e x)
      rw [e.symm_apply_apply]; exact h _ hx
    · intro h x hx
      apply e.injective
      rw [map_mul,map_mul,e.apply_symm_apply]
      exact h _ ⟨x,hx,rfl⟩

def bracketRule (A C : Rule) : Rule where
  obj G _ _ := ⁅A.obj G, C.obj G⁆
  transport := by
    intro G H _ _ _ _ e
    rw [map_commutator, A.transport e, C.transport e]

abbrev J (X : Subgroup P) := (centralRule core).inside X
abbrev DR := bracketRule (centralRule core) FR
abbrev Delta (X : Subgroup P) := DR.inside X

theorem memJ : x ∈ J X ↔ x ∈ X ∧ Fix x (L X) := by sorry











theorem delta_eq (X : Subgroup P) : Delta X = ⁅J X,F X⁆ := by sorry



theorem delta_in (h : x ∈ J X) (k : y ∈ F X) : ⁅x,y⁆ ∈ Delta X := by sorry


theorem delta_le : Delta X ≤ Y ↔ ∀ x ∈ J X, ∀ y ∈ F X, ⁅x,y⁆ ∈ Y := by sorry


namespace Axis
variable (a : Axis w u z)
include a

theorem memJN : x ∈ J w.N ↔ x ∈ w.N ∧ Fix x (L w.D) := by sorry










theorem deltaSub (hg : w.Intermediate X) : Delta w.N ≤ Delta X := by sorry






theorem deltaM (hg : w.Intermediate X) (ho : z ∉ X) (hm : IsMinWitness w) :
    Delta w.M ≤ Delta X := by
  apply delta_le.mpr
  intro x hx y hy
  have xl : Fix x (L w.D) := fun _ hl => (memJ.mp hx).2 _ (a.inclM hl)
  have xz := (memJ.mp hx).2 _ a.zL
  have red (b : P) (hb : b ∈ F w.D) : ⁅x,b⁆ ∈ Delta X := by sorry


















theorem delta_strict (hg : w.Intermediate X) (hm : IsMinWitness w) :
    ¬ Delta X ≤ Delta w.N := by
  intro le
  have common (G : Subgroup P) (k : w.Intermediate G) : Delta G = Delta w.N := by sorry














end Axis

def OneImage (x : P) (A : Subgroup P) :=
  ∀ a ∈ A, ∀ b ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,b⁆ = 1 ∨ ⁅x,a⁆ = ⁅x,b⁆

theorem oneMap (R : Rule) (e : X ≃* Y) (x : X) (h : OneImage (x : P) (R.inside X)) :
    OneImage (e x : P) (R.inside Y) := by sorry





















structure Direction (w : Witness P) (u x : P) : Prop where
  out : x ∉ w.N
  inv : x^2 = 1
  nice : Nice w x
  nonzero : ⁅x,u⁆ ≠ 1
  small : ∀ f ∈ F w.N, ⁅x,f⁆ = 1 ∨ ⁅x,f⁆ = ⁅x,u⁆

theorem reduced (h : x * y = y * x) : x * y * x⁻¹ = y := by rw [h,mul_inv_cancel_right]

theorem oneImage_of_two (A : Subgroup P) (r : P)
    (h : ∀ a ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,a⁆ = r) : OneImage x A := by sorry








namespace Axis
variable (a : Axis w u z)
include a

theorem zdir (hm : IsMinWitness w) : Direction w u z := by sorry












theorem directions (hg : w.Intermediate X) (hm : IsMinWitness w) :
    ∃ b ∈ X, Direction w u b := by
  by_cases h : z ∈ X
  · exact ⟨z,h,a.zdir hm⟩
  let p := fun (G : Subgroup P) (b : P) => Test G b ∧ OneImage b (F G)
  have tr {G H : Subgroup P} (_ : w.Intermediate G) (_ : w.Intermediate H) (e : G ≃* H)
      (b : G) (t : p G b) : p H (e b) := by
    refine ⟨test_map e b t.1,?_⟩
    rw [← F_eq]; apply oneMap FR e b
    rw [F_eq]; exact t.2
  have src {G : Subgroup P} (k : w.Intermediate G) : p G z := by
    refine ⟨a.ztest k,?_⟩
    rw [a.commonF k]
    exact oneImage_of_two _ _ (a.zdir hm).small
  have back {G : Subgroup P} (k : w.Intermediate G) (gz : z ∈ G) (b : P) (_ : b ∈ w.N)
      (t : p X b) : p G b := by sorry

























theorem delta_bound (hg : w.Intermediate X) (hx : x ∈ X) (r : Direction w u x)
    (sub : Delta w.N ≤ A) (rx : ⁅x,u⁆ ∈ A) : Delta X ≤ A := by sorry
















theorem notDelta (hg : w.Intermediate X) (hm : IsMinWitness w) (hx : x ∈ X)
    (r : Direction w u x) : ⁅x,u⁆ ∉ Delta w.N :=
  fun h => a.delta_strict hg hm (a.delta_bound hg hx r le_rfl h)

theorem deltaParts (hg : w.Intermediate X) (hm : IsMinWitness w) (hx : x ∈ X)
    (r : Direction w u x) (h : y ∈ Delta X) :
    y ∈ Delta w.N ∨ y*⁅x,u⁆ ∈ Delta w.N := by
  have sub : Delta w.N ≤ F w.N := by sorry













theorem offF (hg : w.Intermediate X) (ho : z ∉ X) (hm : IsMinWitness w) (hx : x ∈ X)
    (r : Direction w u x) : Fix x (F w.D) ∧ ⁅x,u⁆ ≠ ⁅z,u⁆ := by
  obtain ⟨H,k,bh⟩ := w.covered (x*z)
  have bn : x*z ∉ w.N := fun n => ho ((X.mul_mem_cancel_left hx).mp (hg.1.le n))
  obtain ⟨y,yh,q⟩ := a.directions k hm
  have rx := a.fdn (Fl (a.unice.central x))
  have rz := a.fdn (Fl (a.unice.central z))
  have ry := a.fdn (Fl (a.unice.central y))
  have eq : ⁅x,u⁆*⁅y,u⁆ = ⁅z,u⁆ := by
    have n := pair_line k bh yh bn q.out
    have h : ⁅x*z*y,u⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (a.uc n)
    rw [mul_bracket,reduced (((r.nice.fix.mul a.znice.fix) _ (a.unice.central y)).symm),
      mul_bracket,reduced ((r.nice.fix _ (a.unice.central z)).symm),
      (a.fel hm).comm rz rx, ← mul_assoc] at h
    have yy := a.fel hm _ rz
    rw [sq] at yy
    exact ((a.fel hm).comm rx ry).trans (mul_right_cancel (h.trans yy.symm))
  have no : ⁅x,u⁆ ∉ Delta H := by sorry





































end Axis

theorem br_mul (x y z : P) :
    ⁅x*y,z⁆ = ⁅x,⁅y,z⁆⁆ * (⁅y,z⁆ * ⁅x,z⁆) := by sorry



theorem action_mul (hx : x ∈ X) (hy : y ∈ X) : ⁅x,y⁆ ∈ F X := by
  have eq : ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y^2)⁻¹ := by sorry






def Sym (w : Witness P) (u x : P) : Prop :=
  (∀ n ∈ w.N, ⁅n,x⁆ ∈ L w.D) ∧
  (∀ n ∈ w.N, ∀ m ∈ w.N, ⁅n,⁅m,x⁆⁆ = ⁅m,⁅n,x⁆⁆) ∧
  (∀ n ∈ w.N, n^2 ∈ w.M → ⁅n,⁅n,x⁆⁆ = 1) ∧
  (∀ n ∈ w.N, n^2 ∉ w.M → ⁅n,⁅n,x⁆⁆ = ⁅x,u⁆)

theorem cutF (a : Axis w u z) (h : x ∈ F w.N) (m : x ∈ w.M) : x ∈ F w.D := by sorry




theorem symm_dir (a : Axis w u z) (hm : IsMinWitness w) (r : Direction w u x)
    (f : Fix x (F w.D)) : Sym w u x := by
  have fix (y : P) (h : y ∈ F w.D) (m : P) : ⁅y*m,x⁆ = ⁅m,x⁆ := by
    rw [mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (f _ h),mul_one]
    exact reduced ((a.fel hm).comm (a.fdn h) (a.fdn (Fl (r.nice.central m))))
  have diag (n : P) : ⁅n,⁅n,x⁆⁆ = ⁅n^2,x⁆ := by sorry






















abbrev C (w : Witness P) (X : Subgroup P) :=
  X ⊓ Subgroup.centralizer (L w.D : Set P)

theorem memC : x ∈ C w X ↔ x ∈ X ∧ Fix x (L w.D) :=
  ⟨fun h => ⟨h.1,mem_centralizer_iff.mp h.2⟩,fun h => ⟨h.1,mem_centralizer_iff.mpr h.2⟩⟩

theorem even_J (a : Axis w u z) (hm : IsMinWitness w) (h : x ∈ J w.N) :
    x^2 ∈ w.M := by sorry







namespace Axis
variable (a : Axis w u z)
include a

theorem sizeJ (hm : IsMinWitness w) : Nat.card (J w.N) = 2 * Nat.card (C w w.D) := by
  have le : C w w.D ≤ J w.N := by sorry










theorem sizeC (full : w.M ⊔ w.N = ⊤) :
    Nat.card (C w w.M) = 4 * Nat.card (C w w.D) := by
  have sup : C w w.M ⊔ w.N = ⊤ := by
    apply top_unique
    rw [← full]
    refine sup_le ?_ le_sup_right
    intro x hx
    obtain ⟨b,bm,bt,bd⟩ := a.niceM _ hx
    exact ((C w w.M ⊔ w.N).mul_mem_cancel_right (mem_sup_left (memC.mpr ⟨bm,bt.fix⟩))).mp
      (mem_sup_right bd.2)
  have eq : w.N ⊓ C w w.M = C w w.D := by
    unfold C Witness.D
    ac_rfl
  have i : w.N.relIndex (C w w.M) = 4 := by
    rw [← relIndex_sup_right,sup,relIndex_top_right,w.indexN]
  have hi : (C w w.D).relIndex (C w w.M) = 4 := by sorry



















theorem memJM : x ∈ J w.M ↔ x ∈ C w w.M ∧ ⁅x,z⁆ = 1 := by sorry










theorem kernel (full : w.M ⊔ w.N = ⊤) (hm : IsMinWitness w) :
    ∃ s ∈ C w w.M, ⁅s,z⁆ ≠ 1 ∧ ∀ x ∈ C w w.M, ⁅x,z⁆ = 1 ∨ ⁅x,z⁆ = ⁅s,z⁆ := by
  have le : J w.M ≤ C w w.M := fun _ h => (a.memJM.mp h).1
  have size : Nat.card (C w w.M) = 2 * Nat.card (J w.M) := by
    have e : Nat.card (J w.M) = Nat.card (J w.N) := Rule.card_inside _ w.iso.some
    rw [a.sizeC full,e,a.sizeJ hm]; ring
  have idx : (J w.M).relIndex (C w w.M) = 2 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((card_index le).trans size)
  obtain ⟨s,hs,h⟩ := relIndex_eq_two_iff.mp idx
  have sn : s ∉ J w.M := by sorry























end Axis

/-! H3.7. The kernel line cannot be generated by rank-one images on
`L N`: otherwise `lines` is a common nontrivial characteristic value. -/

theorem OneImage.map {x : P} (h : OneImage x A) (f : P →* Q) :
    OneImage (f x) (A.map f) := by sorry








theorem OneImage.pull (f : P →* Q) (hf : Function.Injective f) (h : OneImage (f x) (A.map f)) :
    OneImage x A := by sorry









def lines : Rule where
  obj G _ _ := Subgroup.closure {v | ∃ x : G, OneImage x (core.obj G) ∧
    ∃ y ∈ core.obj G, ⁅x,y⁆ = v}
  transport := by
    intro G H _ _ _ _ e
    rw [MonoidHom.map_closure, ← core.transport e]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨x,h,y,hy,rfl⟩,rfl⟩
      exact ⟨e x,h.map e.toMonoidHom,e y,mem_map_of_mem _ hy,
        (map_commutatorElement e.toMonoidHom _ _).symm⟩
    · rintro ⟨x,h,_,⟨y,hy,rfl⟩,rfl⟩
      obtain ⟨b,rfl⟩ := e.surjective x
      exact ⟨⁅b,y⁆,⟨b,OneImage.pull e.toMonoidHom e.injective h,y,hy,rfl⟩,
        map_commutatorElement e.toMonoidHom _ _⟩

theorem lines_le : lines.inside X ≤ A ↔
    ∀ x ∈ X, OneImage x (L X) → ∀ y ∈ L X, ⁅x,y⁆ ∈ A := by sorry


















theorem lines_in (hx : x ∈ X) (o : OneImage x (L X)) (hy : y ∈ L X) :
    ⁅x,y⁆ ∈ lines.inside X := lines_le.mp le_rfl _ hx o _ hy

theorem fix_shift (h : Fix y A) (x : P) (l : P) (hl : l ∈ A) : ⁅x*y,l⁆ = ⁅x,l⁆ := by sorry



theorem OneImage.shift (h : OneImage x A) (k : Fix y A) : OneImage (x*y) A := by sorry




theorem OneImage.restrict (h : OneImage x X) (le : A ≤ X) : OneImage x A :=
  fun _ hl _ ht => h _ (le hl) _ (le ht)

theorem action_z (a : Axis w u z) (h : Fix x (L w.D)) (hl : y ∈ L w.M) :
    ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = ⁅x,z⁆ := by sorry









namespace Axis
variable (a : Axis w u z)
include a

theorem oneN (xn : x ∈ w.N) (h : OneImage x (L w.D)) : OneImage x (L w.N) := by
  have reduce (y : P) (hy : y ∈ L w.N) : ∃ b ∈ L w.D, ⁅x,y⁆ = ⁅x,b⁆ := by sorry










theorem linesG (hg : w.Intermediate X) : lines.inside X = lines.inside w.N := by sorry




















theorem line_forbidden (full : w.M ⊔ w.N = ⊤) (hm : IsMinWitness w) :
    ∃ s ∈ C w w.M, ⁅s,z⁆ ≠ 1 ∧ (∀ x ∈ C w w.M, ⁅x,z⁆ = 1 ∨ ⁅x,z⁆ = ⁅s,z⁆) ∧
      ⁅s,z⁆ ∉ lines.inside w.N := by
  obtain ⟨s,hs,sn,sk⟩ := a.kernel full hm
  refine ⟨s,hs,sn,sk,?_⟩
  intro sin
  have le : lines.inside w.M ≤ lines.inside w.N := by sorry



























end Axis

/-! The operator flag. `T` is projection along u followed by the kernel
isomorphism. We keep actual representatives in N instead of quotienting
by the kernel of the conjugation action. -/

def Shift (w : Witness P) (ψ T : P → P) (g d : P) :=
  ∀ v ∈ L w.N, ⁅g,T v⁆ = ψ ⁅d,v⁆

structure Frame (w : Witness P) where
  ψ : P → P
  T : P → P
  s : P
  p : P
  ne : p ≠ 1
  sn : s ∈ w.N
  one : ψ 1 = 1
  inj : ∀ x ∈ L w.D, ∀ y, ψ x = ψ y → x = y ∨ x = 1
  toV : ∀ v ∈ L w.N, T v ∈ L w.N
  down : ∀ n ∈ w.N, ∃ d ∈ w.N, Shift w ψ T n d
  up : ∀ n ∈ w.N, n^2 ∈ w.M → ∃ g ∈ w.N, Shift w ψ T g n
  even : ∀ n ∈ w.N, Fix n (L w.N) → n^2 ∈ w.M
  sp : p ∈ T '' (L w.N : Set P)
  kill : ∀ v ∈ L w.N, ⁅s,T v⁆ = 1
  act : ∀ v ∈ L w.N, v ∉ T '' (L w.N : Set P) → ⁅s,v⁆ = p
  proper : ∃ v ∈ L w.N, v ∉ T '' (L w.N : Set P)
  coset : ∀ v ∈ L w.N, v ∉ T '' (L w.N : Set P) →
    ∀ y ∈ L w.N, y ∉ T '' (L w.N : Set P) → y*v ∈ T '' (L w.N : Set P)
  ker : ∀ n ∈ w.N, (∀ v ∈ L w.N, ⁅n,T v⁆ = 1) →
    ∀ v ∈ L w.N, ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = p
  forbidden : ∀ x ∈ lines.inside w.N, ψ x ≠ p
  output : ∀ {n v : P}, n ∈ w.N → v ∈ L w.N → ⁅n,v⁆ ∈ L w.D
  inside : ∀ {l : P}, l ∈ L w.D → ψ l ∈ T '' (L w.N : Set P)
  incl : L w.D ≤ L w.N

theorem Axis.frame (a : Axis w u z) (hm : IsMinWitness w) (full : w.M ⊔ w.N = ⊤) :
    Nonempty (Frame w) := by
  classical
  obtain ⟨s,sc,sn,sk,forbid⟩ := a.line_forbidden full hm
  obtain ⟨sm,sl⟩ := memC.mp sc
  let e := w.iso.some
  let ψ := fun b : P => if h : b ∈ w.M then (e ⟨b,h⟩ : P) else 1
  have val (b : P) (h : b ∈ w.M) : ψ b = e ⟨b,h⟩ := dif_pos h
  have inj {b c : P} (hb : b ∈ w.M) (hc : c ∈ w.M) (h : ψ b = ψ c) : b = c := by
    rw [val b hb,val c hc] at h
    exact congrArg w.M.subtype (e.injective (Subtype.ext h))
  have one : ψ 1 = 1 := by
    rw [val 1 w.M.one_mem]
    change (e 1 : P) = 1
    rw [map_one,Subgroup.coe_one]
  have nonzero {b : P} (hb : b ∈ w.M) (hn : b ≠ 1) : ψ b ≠ 1 :=
    fun h => hn (inj hb w.M.one_mem (h.trans one.symm))
  have mul {b c : P} (hb : b ∈ w.M) (hc : c ∈ w.M) : ψ (b*c) = ψ b * ψ c := by
    rw [val _ (w.M.mul_mem hb hc),val _ hb,val _ hc]
    exact congrArg w.N.subtype (map_mul e ⟨b,hb⟩ ⟨c,hc⟩)
  have br {b c : P} (hb : b ∈ w.M) (hc : c ∈ w.M) : ⁅ψ b,ψ c⁆ = ψ ⁅b,c⁆ := by
    rw [val _ (old w b c).1,val _ hb,val _ hc]
    exact congrArg w.N.subtype (map_commutatorElement e ⟨b,hb⟩ ⟨c,hc⟩).symm
  have nn {b : P} (hb : b ∈ w.M) : ψ b ∈ w.N := by
    rw [val _ hb]; exact (e ⟨b,hb⟩).property
  have sur {b : P} (hb : b ∈ w.N) : ∃ m ∈ w.M, ψ m = b := by
    obtain ⟨m,k⟩ := e.surjective ⟨b,hb⟩
    exact ⟨m,m.property,(val _ m.property).trans (congrArg w.N.subtype k)⟩
  have lmem {b : P} (hb : b ∈ w.M) : ψ b ∈ L w.N ↔ b ∈ L w.M := by
    rw [val _ hb]; exact Lmem e _
  let pr := fun v : P => if v ∈ L w.D then v else v*u
  let T := fun v : P => ψ (pr v)
  have pl {v : P} (hv : v ∈ L w.N) : pr v ∈ L w.D := by
    unfold pr
    split
    · assumption
    · exact (a.partsN hv).resolve_left (by assumption)
  have tl {v : P} (hv : v ∈ L w.D) : T v = ψ v := by simp [T,pr,hv]
  have tin {v : P} (hv : v ∈ L w.D) : ψ v ∈ T '' (L w.N : Set P) :=
    ⟨v,a.inclN hv,tl hv⟩
  have pre {v : P} (hv : v ∈ L w.N) (vo : v ∉ T '' (L w.N : Set P)) :
      ∃ b ∈ L w.M, ψ b = v ∧ b*z ∈ L w.D := by
    obtain ⟨b,bm,rfl⟩ := sur (Lle _ hv)
    have bl := (lmem bm).mp hv
    exact ⟨b,bl,rfl,(a.partsM bl).resolve_left (fun h => vo (tin h))⟩
  have shift {m d : P} (h : m ∈ w.M) (n : d ∈ w.N)
      (eq : ∀ l ∈ L w.D, ⁅d,l⁆ = ⁅m,l⁆) : Shift w ψ T (ψ m) d := by
    intro v hv
    change ⁅ψ m,ψ (pr v)⁆ = _
    rw [br h (Lle _ (pl hv)).1,← eq _ (pl hv)]
    unfold pr
    split
    · rfl
    · rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (a.uc n),
        mul_one,mul_inv_cancel,mul_one]
  have pL := a.znice.central s
  have pn := nonzero (Lle _ pL).1 sn
  have kill (v : P) (hv : v ∈ L w.N) : ⁅ψ s,T v⁆ = 1 := by
    change ⁅ψ s,ψ (pr v)⁆ = _
    rw [br sm (Lle _ (pl hv)).1,commutatorElement_eq_one_iff_mul_comm.mpr
      (sl _ (pl hv)).symm,one]
  refine ⟨⟨ψ,T,ψ s,ψ ⁅s,z⁆,pn,nn sm,one,?_,?_,?_,?_,?_,tin pL,kill,?_,?_,?_,?_,?_,?_,
    fun {_} h => tin h,a.inclN⟩⟩
  · intro x hx y eq
    by_cases m : y ∈ w.M
    · exact Or.inl (inj (Lle _ hx).1 m eq)
    · exact Or.inr (inj (Lle _ hx).1 w.M.one_mem (eq.trans ((dif_neg m).trans one.symm)))
  · intro v hv
    exact (lmem (Lle _ (pl hv)).1).mpr (a.inclM (pl hv))
  · intro n hn
    obtain ⟨m,h,rfl⟩ := sur hn
    obtain ⟨b,_,bt,d⟩ := a.niceM m h
    exact ⟨m*b,d.2,shift h d.2 (fun _ hl => fix_shift bt.fix _ _ hl)⟩
  · intro n hn he
    rcases even_part a.um a.u2 he with m | m
    · exact ⟨ψ n,nn m,shift m hn (fun _ _ => rfl)⟩
    · exact ⟨ψ (n*u),nn m,shift m hn (fun _ h => (fix_shift a.unice.fix _ _ h).symm)⟩
  · intro n hn c
    exact even_J a hm (memJ.mpr ⟨hn,c⟩)
  · intro v hv vo
    obtain ⟨b,hb,rfl,bz⟩ := pre hv vo
    have e' : b*z*z = b := by rw [mul_assoc,← sq,a.z2,mul_one]
    rw [br sm (Lle _ hb)]
    congr 1
    conv_lhs => rw [← e']
    rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (sl _ bz).symm,
      reduced ((Lel w.D).comm bz pL),one_mul]
  · refine ⟨ψ z,(lmem a.hz).mpr a.zL,?_⟩
    rintro ⟨v,hv,eq⟩
    exact pn ((br sm a.hz).symm.trans (eq ▸ kill v hv))
  · intro v hv vo y hy yo
    obtain ⟨b,hb,rfl,bz⟩ := pre hv vo
    obtain ⟨d,hd,rfl,dz⟩ := pre hy yo
    rw [← mul (Lle _ hd) (Lle _ hb)]
    apply tin
    have k := (L w.D).mul_mem dz bz
    rwa [← mul_assoc,mul_assoc d z b,← (Lel w.M).comm hb a.zL,
      ← mul_assoc,mul_assoc,← sq,a.z2,mul_one] at k
  · intro n hn h v hv
    obtain ⟨m,hmm,rfl⟩ := sur hn
    have c : Fix m (L w.D) := by sorry

























































































































namespace Frame

variable (f : Frame w) {i j : ℕ} {n v b : P}

/-! H3.7–8. Work with the entire increasing sequence of pointwise
stabilizers K of the descending images V. The first K containing an odd
operator determines the same nonzero diagonal for every direction. -/

def V : ℕ → Set P
  | 0 => L w.N
  | k+1 => f.T '' V k

def K (i : ℕ) : Set P := {n | n ∈ w.N ∧ ∀ v ∈ f.V i, ⁅n,v⁆ = 1}

def Even (i : ℕ) : Prop := ∀ n ∈ f.K i, n^2 ∈ w.M

def coeff : ℕ → P
  | 0 => f.p
  | k+1 => f.ψ (coeff k)

theorem coeff_succ (i : ℕ) : f.coeff (i+1) = f.ψ (f.coeff i) := rfl

theorem vdec (i : ℕ) : f.V (i+1) ⊆ f.V i := by sorry





theorem vsub (h : v ∈ f.V i) : v ∈ L w.N := by sorry




theorem kmono : Monotone f.K := by sorry




theorem subeven (h : f.Even i) (le : j ≤ i) : f.Even j :=
  fun _ k => h _ (f.kmono le k)

theorem base_even : f.Even 0 := by sorry



theorem unψ (hx : x ∈ L w.D) (h : f.ψ x = 1) : x = 1 :=
  (f.inj _ hx 1 (h.trans f.one.symm)).elim id id

theorem stepK (hn : n ∈ w.N) (hb : b ∈ w.N) (h : Shift w f.ψ f.T n b) :
    n ∈ f.K (i+1) ↔ b ∈ f.K i := by sorry













theorem sk : f.s ∈ f.K 1 := by sorry




theorem new_op (h : f.Even i) : ∃ n ∈ f.K (i+1), n ∉ f.K i := by sorry









theorem first_odd : ∃ i, f.Even i ∧ ∃ n ∈ f.K (i+1), n^2 ∉ w.M := by
  classical
  have ex : ∃ i, ∃ n ∈ f.K i, n^2 ∉ w.M := by
    by_contra! h
    have strict : StrictMono f.K := by sorry























theorem diag_line (k : n ∈ f.K (i+1)) (h : v ∈ f.V i) :
    ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.coeff i := by sorry












theorem next (k : n ∈ f.K (i+1)) (o : n ∉ f.K i)
    (h : v ∈ f.V i) (c : ⁅n,v⁆ = 1) : v ∈ f.V (i+1) := by sorry


















-- If a whole kernel has at most the binary line p as its image on an
-- exterior vector, one can correct successive lifts by s to fix that vector.
theorem correct (hv : v ∈ L w.N) (vo : v ∉ f.V 1) (gn : n ∈ w.N) (dn : b ∈ w.N)
    (r : Shift w f.ψ f.T n b) (h : ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.p) :
    ∃ g ∈ w.N, Shift w f.ψ f.T g b ∧ ⁅g,v⁆ = 1 := by sorry










theorem realize (he : f.Even i) (hv : v ∈ L w.N) (vo : v ∉ f.V 1)
    (u : ∀ n ∈ f.K (i+1), ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.p) :
    ∃ n ∈ f.K (i+1), (∀ y ∈ L w.N, ⁅n,y⁆ = 1 ∨ ⁅n,y⁆ = f.coeff i) ∧
      ∃ y ∈ L w.N, ⁅n,y⁆ = f.coeff i := by
  induction i with
  | zero =>
    exact ⟨f.s,f.sk,fun y hy => f.diag_line (i := 0) f.sk hy,v,hv,f.act _ hv vo⟩
  | succ i ih =>
    obtain ⟨d,dk,h,t,ht,et⟩ := ih (f.subeven he (Nat.le_succ i))
      (fun n k => u n (f.kmono (Nat.le_succ _) k))
    obtain ⟨g,gn,r⟩ := f.up _ dk.1 (he _ dk)
    obtain ⟨m,mn,q,c⟩ := f.correct hv vo gn dk.1 r (u g ((f.stepK gn dk.1 r).mpr dk))
    refine ⟨m,(f.stepK mn dk.1 q).mpr dk,?_,f.T t,f.toV _ ht,?_⟩
    · have small (y : P) (hy : y ∈ f.V 1) : ⁅m,y⁆ = 1 ∨ ⁅m,y⁆ = f.coeff (i+1) := by sorry

























theorem no_jump (he : f.Even i) (hv : v ∈ L w.N)
    (h : ∀ n ∈ f.K (i+1), ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.coeff (i+1)) : v ∈ f.V (i+1) := by sorry




























theorem level (sym : Sym w u x) (he : f.Even i)
    (prev : ∀ n ∈ f.K i, ⁅n,x⁆ ∈ f.V i) (n : P) (kn : n ∈ f.K (i+1)) :
    ⁅n,x⁆ ∈ f.V i := by sorry










-- The symmetry and vanishing diagonal force all even commutators into
-- the next flag term, independently of the choice of exterior lift.
theorem lower (sym : Sym w u x) (he : f.Even i) : ∀ n ∈ f.K i, ⁅n,x⁆ ∈ f.V i := by sorry















theorem odd (sym : Sym w u x) (r : Direction w u x) (he : f.Even i)
    (k : n ∈ f.K (i+1)) (o : n^2 ∉ w.M) : ⁅x,u⁆ = f.coeff i := by sorry





theorem contradiction (f : Frame w) (a : Axis w u z) (hm : IsMinWitness w) : False := by sorry








end Frame
end Escape

/-- [CLOSED-VERIFIED] cosci/c4/test3/report.md H3.2–H3.8, escaping W. -/
theorem leaf_L3 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (escape : ¬ w.W ≤ w.D) : False := by sorry





theorem split_N3 (w : Witness P) : w.r = 0 ∨ 1 ≤ w.r := by omega

private theorem rel_ne_zero (X Y : Subgroup P) : X.relIndex Y ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := X.subgroupOf Y)

/-- [CLOSED-ELEMENTARY] cosci/c3/test1/report.md H5.1, descent by the elementary
centre. Extra central involutions in the overgroups would force all squares into
M by comparing square subgroups, so we need not assume the centralizer theorem F8. -/
theorem leaf_L4 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (safe : w.W ≤ w.D) (hr : w.r = 0) : False := by
  have nz := rel_ne_zero w.R w.W
  have lt := Nat.log_eq_zero_iff.mp hr
  have cent : w.W ≤ w.R := Subgroup.relIndex_eq_one.mp (by omega)
  have incl (X : Subgroup P) (le : w.W ≤ X) : w.W ≤ B X := by
    intro z hz
    obtain ⟨_, h2, hc⟩ := mem_B.mp (cent hz)
    exact mem_B.mpr ⟨le hz, h2, Subgroup.centralizer_le (show (X : Set P) ⊆ ↑(⊤ : Subgroup P)
      from fun x _ => Subgroup.mem_top x) hc⟩
  have bw (G : Subgroup P) (hg : w.Intermediate G) : w.W ≤ B G :=
    incl _ ((centerRule.inside_le w.N).trans hg.1.le)
  by_cases common : ∀ G, w.Intermediate G → B G = w.W
  · have eq : w.W = w.U := Subgroup.eq_of_le_of_card_ge (incl _ (safe.trans inf_le_left))
      (centerRule.card_inside w.iso.some).le
    exact descent w hmin centerRule centerRule w.W (w.W_nontrivial h) eq.symm rfl common
  push Not at common
  obtain ⟨H, hh, hdiff⟩ := common
  have extra (G : Subgroup P) (hg : w.Intermediate G) : ¬ B G ≤ w.N := by
    intro le
    have bg : B G ≤ w.W := by
      intro z hz
      obtain ⟨_, h2, hc⟩ := mem_B.mp hz
      exact mem_B.mpr ⟨le hz, h2, Subgroup.centralizer_le hg.1.le hc⟩
    obtain ⟨e⟩ := w.overIso H G hh.1 hh.2 hg.1 hg.2
    exact hdiff (Subgroup.eq_of_le_of_card_ge (bw H hh)
      ((centerRule.card_inside e).le.trans (Subgroup.card_le_of_le bg))).symm
  have sm : squareRule.inside w.M ≤ squareRule.inside w.N := by sorry



































omit [Finite P] in
private theorem rel_inf_of_le {X Y Z : Subgroup P} (h : Z ≤ Y) :
    (X ⊓ Y).relIndex Z = X.relIndex Z := by sorry




/-- F12: two distinct lines generate P. The two fixed spaces therefore intersect
in W ∩ R. Taking a maximum also works before proving uniformity of line ranks. -/
theorem Witness.rank_bounds (w : Witness P) : w.d ≤ w.r ∧ w.r ≤ 2 * w.d := by
  constructor
  · apply w.lineMax_le
    intro G _
    have incl : w.R ⊓ w.W ≤ w.fixed G := by
      intro z hz
      have hc := (mem_B.mp hz.1).2.2
      exact ⟨hz.2, Subgroup.centralizer_le (show (G : Set P) ⊆ ↑(⊤ : Subgroup P)
        from fun x _ => Subgroup.mem_top x) hc⟩
    have hi := Subgroup.relIndex_le_of_le_left incl (rel_ne_zero _ w.W)
    rw [rel_inf_of_le le_rfl] at hi
    exact Nat.log_mono_right hi
  obtain ⟨G, H, hg, hh, gen⟩ := w.two_lines
  have incl : w.fixed G ⊓ w.fixed H ≤ w.R := by
    intro z hz
    have c : G ⊔ H ≤ Subgroup.centralizer ({z} : Set P) := by sorry












































theorem split_N4 (w : Witness P) : w.d = 0 ∨ 1 ≤ w.d := by omega

/-- [CLOSED-ELEMENTARY] CASETREE F12, cosci/c3/test1/report.md H5.1. -/
theorem leaf_L5 (w : Witness P) (hr : 1 ≤ w.r) (hd : w.d = 0) : False := by sorry



def Witness.Rank (w : Witness P) (i j : ℕ) := w.r = i ∧ w.d = j

theorem split_N5 (w : Witness P) (hr : 1 ≤ w.r) (hd : 1 ≤ w.d) :
    (2 ≤ w.d ∧ 3 ≤ w.r) ∨ w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1 := by sorry





namespace L6

-- No exponent restriction is needed: use the subgroup generated by all
-- abelian subgroups whose order reaches a fixed threshold.
def abelian (A : Subgroup P) : Prop := A ≤ Subgroup.centralizer (A : Set P)

omit [Finite P] in
theorem abelian_map {Q : Type} [Group Q] (f : P →* Q) {A : Subgroup P}
    (ha : abelian A) : abelian (A.map f) := by sorry






def generated (n : ℕ) (G : Type) [Group G] : Subgroup G :=
  ⨆ A : Subgroup G, ⨆ _ : abelian A ∧ n ≤ Nat.card A, A

omit [Finite P] in
theorem generated_map {Q : Type} [Group Q] (n : ℕ) (e : P ≃* Q) :
    (generated n P).map e.toMonoidHom ≤ generated n Q := by sorry












def rule (n : ℕ) : Rule where
  obj G _ _ := generated n G
  transport := by
    intro G H _ _ _ _ e
    apply le_antisymm (generated_map n e)
    have h := Subgroup.map_le_iff_le_comap.mp (generated_map n e.symm)
    intro x hx
    exact Subgroup.mem_map_equiv.mpr (h hx)

theorem inside_le {n : ℕ} {X Y : Subgroup P} :
    (rule n).inside X ≤ Y ↔ ∀ A : Subgroup P, A ≤ X → abelian A → n ≤ Nat.card A → A ≤ Y := by
  change (generated n X).map X.subtype ≤ Y ↔ _
  unfold generated
  rw [Subgroup.map_iSup, iSup_le_iff]
  constructor
  · intro h A hAX ha hn
    have ha' : abelian (A.subgroupOf X) := by
      intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
        Subtype.ext (Subgroup.mem_centralizer_iff.mp (ha hx) y hy)
    have hc : n ≤ Nat.card (A.subgroupOf X) := by sorry























omit [Finite P] in
theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by sorry






-- The gain from adjoining W to the intersection dominates the cost of
-- intersecting with N, unless the initial subgroup was too small.
theorem replacement (w : Witness P) {n : ℕ}
    (bound : ∀ B : Subgroup P, B ≤ w.N → abelian B → Nat.card B ≤ n)
    {A : Subgroup P} (ha : abelian A) (hn : n ≤ Nat.card A) :
    A.relIndex w.W ≤ w.N.relIndex A := by
  let C := w.N ⊓ A
  have cn : C ≤ w.N := inf_le_left
  have ca : C ≤ A := inf_le_right
  have wn : w.W ≤ w.N := centerRule.inside_le _
  have wc : w.W ≤ Subgroup.centralizer (w.N : Set P) :=
    fun _ hz => (mem_B.mp hz).2.2
  have ab : abelian (C ⊔ w.W) := by sorry
























theorem fixed_le (w : Witness P) {A G : Subgroup P} (ha : abelian A)
    (h : G ≤ A ⊔ w.N) : (w.fixed G).relIndex w.W ≤ A.relIndex w.W := by
  have incl : A ⊓ w.W ≤ w.fixed G := by
    intro z hz
    have c : A ⊔ w.N ≤ Subgroup.centralizer ({z} : Set P) := by sorry
















theorem high_line (w : Witness P) (hd : 2 ≤ w.d) :
    ∃ G, w.Intermediate G ∧ 2 < (w.fixed G).relIndex w.W := by
  by_contra! low
  have h : w.d ≤ 1 := by sorry








theorem on_lines (w : Witness P) (hd : 2 ≤ w.d) {n : ℕ}
    (bound : ∀ B : Subgroup P, B ≤ w.N → abelian B → Nat.card B ≤ n) :
    ∀ G, w.Intermediate G → (rule n).inside G = (rule n).inside w.N := by
  obtain ⟨H, hh, high⟩ := high_line w hd
  have incl : (rule n).inside H ≤ (rule n).inside w.N := by
    apply inside_le.mpr
    intro A ah ha hn
    have an : A ≤ w.N := by
      by_contra out
      have sub : A ⊔ w.N ≤ H := sup_le ah hh.1.le
      have line : w.Intermediate (A ⊔ w.N) :=
        ⟨⟨le_sup_right, fun le => out (le_sup_left.trans le)⟩, sub.trans_lt hh.2⟩
      have prod := Subgroup.relIndex_mul_index sub
      rw [(w.index_line hh).2, (w.index_line line).2] at prod
      have gen : H ≤ A ⊔ w.N := Subgroup.relIndex_eq_one.mp (by omega)
      have hi := (fixed_le w ha gen).trans (replacement w bound ha hn)
      exact high.not_ge (hi.trans ((Subgroup.relIndex_le_of_le_right ah
        (rel_ne_zero _ _)).trans (w.index_line hh).1.le))
    exact inside_le.mp le_rfl A an ha hn
  -- One line suffices: transport the cardinality to the others, which
  -- already contain the same subgroup generated inside N.
  intro G hg
  have le : (rule n).inside w.N ≤ (rule n).inside G := by sorry





























theorem no_plane (w : Witness P) (hr : 3 ≤ w.r) {n : ℕ}
    (bound : ∀ B : Subgroup P, B ≤ w.N → abelian B → Nat.card B ≤ n)
    {A : Subgroup P} (ha : abelian A) (hn : n ≤ Nat.card A) (plane : A ⊔ w.N = ⊤) :
    False := by
  have cent : w.fixed ⊤ ≤ w.R := by
    intro z hz
    exact mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.1).2.1, hz.2⟩
  have cost : w.N.relIndex A = 4 := by sorry














end L6

/-- [CLOSED-VERIFIED] cosci/c3/test1/report.md H5.1, bounded-exponent maximizers. -/
theorem leaf_L6 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (safe : w.W ≤ w.D) (large : 2 ≤ w.d ∧ 3 ≤ w.r) : False := by
  let S := {A : Subgroup P | A ≤ w.N ∧ L6.abelian A}
  have wn : w.W ≤ w.N := safe.trans inf_le_right
  have ws : w.W ∈ S := ⟨wn, fun _ hz =>
    Subgroup.centralizer_le wn (mem_B.mp hz).2.2⟩
  obtain ⟨T, ht⟩ := Set.Finite.exists_maximalFor (fun A : Subgroup P => Nat.card A) S
    (Set.toFinite S) ⟨_, ws⟩
  let n := Nat.card T
  have bound (A : Subgroup P) (an : A ≤ w.N) (ha : L6.abelian A) : Nat.card A ≤ n :=
    le_of_not_gt fun lt => lt.not_ge (ht.2 (show A ∈ S from ⟨an, ha⟩) lt.le)
  have lines := L6.on_lines w large.1 bound
  let J := (L6.rule n).inside w.N
  have nt : J ≠ ⊥ := by
    have tj : T ≤ J := L6.inside_le.mp le_rfl T ht.1.1 ht.1.2 le_rfl
    have wt := ((w.W.one_lt_card_iff_ne_bot).mpr (w.W_nontrivial h)).trans_le
      (bound _ wn ws.2)
    exact J.one_lt_card_iff_ne_bot.mp (wt.trans_le (Subgroup.card_le_of_le tj))
  have incl : (L6.rule n).inside w.M ≤ J := by sorry





























/-! ### Chermak–Delgado extremes (CASETREE §1.4) -/

namespace CD

variable {Q : Type} [Group Q] [Finite Q]

def weight (X : Subgroup P) := Nat.card X * Nat.card (Subgroup.centralizer (X : Set P))

def MaximalWeight (X : Subgroup P) : Prop := ∀ Y : Subgroup P, weight Y ≤ weight X

def greatest (G : Type) [Group G] [Finite G] : Subgroup G :=
  ⨆ X : Subgroup G, ⨆ _ : MaximalWeight X, X

omit [Finite P] [Finite Q] in
theorem map_centralizer (e : P ≃* Q) (X : Subgroup P) :
    (Subgroup.centralizer (X : Set P)).map e.toMonoidHom =
      Subgroup.centralizer (X.map e.toMonoidHom : Set Q) := by sorry
















omit [Finite P] [Finite Q] in
theorem weight_map (e : P ≃* Q) (X : Subgroup P) :
    weight (X.map e.toMonoidHom) = weight X := by sorry





theorem map_greatest_le (e : P ≃* Q) :
    (greatest P).map e.toMonoidHom ≤ greatest Q := by
  unfold greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro X
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hX
  have hY : MaximalWeight (X.map e.toMonoidHom) := by sorry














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

theorem Safe.r_le_s {w : Witness P} (c : w.Safe) : w.r ≤ w.s := by
  have wd : w.W ≤ w.SD := by
    intro z hz
    obtain ⟨_, h2, hc⟩ := mem_B.mp hz
    exact mem_B.mpr ⟨c.safe hz, h2, Subgroup.centralizer_le
      (show (w.D : Set P) ⊆ w.N from fun _ h => h.2) hc⟩
  have meet : w.U ⊓ w.W ≤ w.R := by sorry






















theorem imageM_cases (w : Witness P) (moving : ¬ w.HM ≤ w.D) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := by sorry






theorem imageN_cases (w : Witness P) (full : w.M ⊔ w.N = ⊤) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := by
  have i : w.D.relIndex w.N = 4 := by sorry


















end Witness

/-! ### N6–N19. Sources prefixed `c3` and `c4` are under `cosci/`. -/

theorem split_N6 (w : Witness P) : w.HM ≤ w.D ∨ ¬ w.HM ≤ w.D := Classical.em _

namespace Stationary

open Subgroup

omit [Finite P] in
private theorem card_idx {A X : Subgroup P} (h : A ≤ X) :
    Nat.card A * A.relIndex X = Nat.card X := by sorry





private theorem prod_bound (A B : Subgroup P) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊔ B : Subgroup P) * Nat.card (A ⊓ B : Subgroup P) := by
  have h := relIndex_le_of_le_right (show B ≤ A ⊔ B from le_sup_right) (rel_ne_zero A _)
  calc
    _ = Nat.card A * ((Nat.card (A ⊓ B : Subgroup P)) * A.relIndex B) := by sorry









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
  have bound : CD.weight A * CD.weight B ≤ CD.weight (A ⊔ B) * CD.weight (A ⊓ B) := by sorry




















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
  have eq : CD.greatest P = B := by sorry





















private abbrev comm (A B : Subgroup P) := B ≤ centralizer (A : Set P)

private theorem kcomm (X : Subgroup P) : comm (cdH X) (cdK X) := by sorry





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
    have l : Y.subgroupOf X ≤ CD.greatest X := by sorry





























private theorem val_pair (X : Subgroup P) :
    cdK X ≤ cdH X := ((pair (CD.topRule.inside_le X)
      (CD.bottomRule.inside_le X) (kcomm X)).2 le_rfl).2

private theorem intoK {X A : Subgroup P} (a : A ≤ X) (h : comm (cdH X) A) :
    A ≤ cdK X := by sorry






private theorem centerK (X : Subgroup P) : B X ≤ cdK X := by sorry



private theorem stationary_eq (w : Witness P) (h : w.HM ≤ w.D) :
    w.HM = w.HN ∧ cdK w.M = cdK w.N := by sorry









private theorem line_gen (w : Witness P) {G A : Subgroup P} (hg : w.Intermediate G)
    (a : A ≤ G) (out : ¬ A ≤ w.N) : A ⊔ w.N = G := by sorry











-- An extra central involution on one line forces equality of the square
-- subgroups on every line, which is incompatible with the cyclic quotient.
private theorem no_extra (w : Witness P) (c : w.Safe) {G : Subgroup P}
    (hg : w.Intermediate G) : B G ≤ w.N := by
  by_contra ex
  have sg := w.squares_of_extra_center hg ex
  have sm : squareRule.inside w.M ≤ squareRule.inside w.N := by sorry

















private theorem moves (w : Witness P) (c : w.Safe) (hr : 1 ≤ w.r)
    {G : Subgroup P} (hg : w.Intermediate G) : ¬ comm G w.W := by
  intro h
  have inc : w.W ≤ B G := fun z hz =>
    mem_B.mpr ⟨hg.1.le (centerRule.inside_le _ hz), (mem_B.mp hz).2.1, h hz⟩
  have all (H : Subgroup P) (hh : w.Intermediate H) : B H = w.W := by
    have sub : B H ≤ w.W := fun z hz =>
      mem_B.mpr ⟨no_extra w c hh hz, (mem_B.mp hz).2.1,
        centralizer_le hh.1.le (mem_B.mp hz).2.2⟩
    exact eq_of_le_of_card_ge sub ((card_le_of_le inc).trans
      (centerRule.card_inside (w.overIso G H hg.1 hg.2 hh.1 hh.2).some).le)
  have r0 : w.W ≤ w.R := by sorry




















private theorem fixed_only (w : Witness P) (c : w.Safe) (hr : 1 ≤ w.r)
    {G A : Subgroup P} (hg : w.Intermediate G) (a : A ≤ G) (h : comm A w.W) :
    A ≤ w.N := by sorry









private def repl (w : Witness P) (A : Subgroup P) := (w.N ⊓ A) ⊔ w.W

private theorem line_eq (w : Witness P) (c : w.Safe) (hr : 1 ≤ w.r)
    {G : Subgroup P} (hg : w.Intermediate G) :
    val G = val w.N ∧ w.N ⊓ cdH G = w.HN ∧ cdK G ≤ cdK w.N ∧ cdK G ⊔ w.W = cdK w.N := by
  have hW := centerRule.inside_le w.N
  have wc : comm w.N w.W := fun _ hz => (mem_B.mp hz).2.2
  have into (A : Subgroup P) : repl w A ≤ w.N := sup_le inf_le_left hW
  have gain {A B : Subgroup P} (a : A ≤ G) (ab : comm A B) :
      w.N.relIndex A ≤ (w.N ⊓ B).relIndex (repl w B) := by
    have pos := rel_ne_zero (w.N ⊓ B) (repl w B)
    by_cases sub : A ≤ w.N
    · rw [relIndex_eq_one.mpr sub]
      omega
    have ne : (w.N ⊓ B).relIndex (repl w B) ≠ 1 := by
      intro e
      have wb : w.W ≤ B := le_sup_right.trans ((relIndex_eq_one.mp e).trans inf_le_right)
      exact sub (fixed_only w c hr hg a (wb.trans ab))
    have bound := relIndex_le_of_le_right a (rel_ne_zero w.N _)
    rw [(w.index_line hg).1] at bound
    omega
  have p : comm (repl w (cdH G)) (repl w (cdK G)) := by
    apply sup_le _ (wc.trans (centralizer_le (into _)))
    apply le_centralizer_iff.mpr
    refine sup_le ?_ (wc.trans (centralizer_le inf_le_left))
    exact inf_le_right.trans ((le_centralizer_iff.mp (kcomm G)).trans
      (centralizer_le inf_le_right))
  have hv := pair (into _) (into _) p
  have lower : val G ≤ Nat.card (repl w (cdH G)) * Nat.card (repl w (cdK G)) := by sorry























































-- An element fixing even an index-two subgroup of the least member
-- already belongs to the greatest member.
private theorem strict {X A : Subgroup P} (a : A ≤ cdK X) (idx : A.relIndex (cdK X) ≤ 2)
    {x : P} (hx : x ∈ X) (ha : x ∈ centralizer (A : Set P)) : x ∈ cdH X := by sorry

















private structure Line (w : Witness P) (G : Subgroup P) : Prop where
  inter : w.Intermediate G
  meet : w.N ⊓ cdH G = w.HN
  sub : cdK G ≤ cdK w.N
  span : cdK G ⊔ w.W = cdK w.N
  index : (cdK G).relIndex (cdK w.N) ≤ 2
  out : ¬ cdH G ≤ w.N
  gen : cdH G ⊔ w.N = G

private theorem lines (w : Witness P) (c : w.Safe) (hr : 1 ≤ w.r) (ek : cdK w.M = cdK w.N)
    {G : Subgroup P} (hg : w.Intermediate G) : Line w G := by
  obtain ⟨eq, he, kl, span⟩ := line_eq w c hr hg
  have hi : (cdK G).relIndex (cdK w.N) = w.N.relIndex (cdH G) := by
    have card : Nat.card w.HN * w.N.relIndex (cdH G) = Nat.card (cdH G) := by
      rw [← he, ← inf_relIndex_right, card_idx inf_le_right]
    change Nat.card (cdH G) * Nat.card (cdK G) = Nat.card w.HN * Nat.card (cdK w.N) at eq
    rw [← card, ← card_idx kl, mul_right_comm, mul_assoc] at eq
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq)).symm
  have bound := relIndex_le_of_le_right (CD.topRule.inside_le G) (rel_ne_zero w.N G)
  rw [(w.index_line hg).1, ← hi] at bound
  have out : ¬ cdH G ≤ w.N := by sorry























open scoped commutatorElement

omit [Finite P] in
private theorem comm_join {A B C T : Subgroup P} [T.Normal]
    (a : ⁅A, C⁆ ≤ T) (b : ⁅B, C⁆ ≤ T) : ⁅A ⊔ B, C⁆ ≤ T := by
  let f := QuotientGroup.mk' T
  have iff (X : Subgroup P) : ⁅X, C⁆ ≤ T ↔ X.map f ≤ centralizer (C.map f : Set (P ⧸ T)) := by sorry








omit [Finite P] in
private theorem comm_join' {A B C T : Subgroup P} [T.Normal]
    (a : ⁅C, A⁆ ≤ T) (b : ⁅C, B⁆ ≤ T) : ⁅C, A ⊔ B⁆ ≤ T := by sorry




private def commRule : Rule where
  obj G _ _ := ⁅(⊤ : Subgroup G), CD.bottomRule.obj G⁆
  transport := by
    intro G H _ _ _ _ e
    rw [map_commutator, CD.bottomRule.transport e, map_top_of_surjective _ e.surjective]

private theorem commRule_eq (X : Subgroup P) :
    commRule.inside X = ⁅X, cdK X⁆ := by sorry





private theorem line_comm {w : Witness P} {G : Subgroup P} (l : Line w G) :
    ⁅G, cdK G⁆ = ⁅w.N, cdK w.N⁆ := by sorry















private def delta (w : Witness P) (x : P) : cdK w.N →* P where
  toFun a := ⁅x, (a : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro a b
    have hb := (CD.bottomRule.inside_normal w.N).conj_mem b b.property x
    have h : Commute (a : P)⁻¹ ⁅x, (b : P)⁆ :=
      mem_centralizer_iff.mp (kcomm _ ((cdK w.N).mul_mem hb ((cdK w.N).inv_mem b.property)))
        _ (val_pair _ ((cdK w.N).inv_mem a.property))
    change ⁅x, (a : P) * b⁆ = ⁅x, (a : P)⁆ * ⁅x, (b : P)⁆
    rw [commutatorElement_def x (a : P), mul_assoc _ (a : P)⁻¹, h.eq]
    simp only [commutatorElement_def]
    group

private theorem delta_card (w : Witness P) (x : P) :
    Nat.card (delta w x).range = (centralizer ({x} : Set P)).relIndex (cdK w.N) := by
  have h : (delta w x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK w.N) := by sorry








private theorem delta_small {w : Witness P} {G : Subgroup P} (l : Line w G)
    {x : P} (hx : x ∈ cdH G) : Nat.card (delta w x).range ≤ 2 := by sorry






private theorem delta_large (w : Witness P) {x : P} (hx : x ∈ w.N) (out : x ∉ w.HN) :
    2 < Nat.card (delta w x).range := by sorry







private theorem line_bound {w : Witness P} {G : Subgroup P} (l : Line w G) :
    Nat.card (⁅G, w.W⁆ : Subgroup P) ≤ 2 := by
  obtain ⟨x, hx, out⟩ := SetLike.not_le_iff_exists.mp l.out
  have xg := CD.topRule.inside_le G hx
  apply le_trans _ (delta_small l hx)
  apply card_le_of_le
  apply commutator_le.mpr
  intro g hg z hz
  have wc := (mem_B.mp hz).2.2
  by_cases gn : g ∈ w.N
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp wc g gn)]
    exact one_mem _
  obtain ⟨a, _, ha⟩ := relIndex_eq_two_iff.mp (w.index_line l.inter).1
  have coset (t : P) (ht : t ∈ G) (nt : t ∉ w.N) : t⁻¹ * a ∈ w.N := by
    rcases ha _ (G.inv_mem ht) with h | h
    · exact h.1
    · exact (nt (inv_mem_iff.mp h.1)).elim
  have n : x⁻¹ * g ∈ w.N := by sorry




























-- The three lines together move W in a subgroup of order at most four:
-- two suffice to generate P, and each contributes at most two.
private theorem total_bound (w : Witness P) (ls : ∀ G, w.Intermediate G → Line w G) :
    Nat.card (⁅(⊤ : Subgroup P), w.W⁆ : Subgroup P) ≤ 4 := by
  obtain ⟨G, H, hg, hh, gen⟩ := w.two_lines
  have : G.Normal := normal_of_index_eq_two (w.index_line hg).2
  have : H.Normal := normal_of_index_eq_two (w.index_line hh).2
  have : w.W.Normal := centerRule.inside_normal _
  let A := ⁅G, w.W⁆
  let C := ⁅H, w.W⁆
  have le : ⁅(⊤ : Subgroup P), w.W⁆ ≤ A ⊔ C := by
    rw [← gen]
    exact comm_join le_sup_left le_sup_right
  have idx : A.relIndex (A ⊔ C) ≤ Nat.card C := by sorry


















private theorem line_action {w : Witness P} {G : Subgroup P} (l : Line w G) :
    ⁅cdH G, cdK w.N⁆ ≤ ⁅(⊤ : Subgroup P), w.W⁆ := by sorry







-- All exterior lifts in the three greatest members have the same nonzero
-- even image in P/M. Their product lies in N but not in its greatest member.
private theorem triple (w : Witness P) (h : w.HM ≤ w.D) (eh : w.HM = w.HN)
    (ek : cdK w.M = cdK w.N) (ls : ∀ G, w.Intermediate G → Line w G) :
    ∃ y ∈ w.N, y ∉ w.HN ∧ (delta w y).range ≤ ⁅(⊤ : Subgroup P), w.W⁆ := by
  obtain ⟨f, hf, kf⟩ := quotient_map w.N w.klein.some
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  have hn : w.HN ≤ w.M := eh.ge.trans (h.trans inf_le_left)
  have lift (u : Klein) (hu : u ≠ 1) :
      ∃ G x, Line w G ∧ x ∈ cdH G ∧ f x = u ∧ a x ≠ 1 ∧ a x ^ 2 = 1 := by sorry








































private theorem transport (w : Witness P) (ls : ∀ G, w.Intermediate G → Line w G)
    {y : P} (yn : y ∈ w.N) (out : y ∉ w.HN)
    (le : (delta w y).range ≤ ⁅(⊤ : Subgroup P), w.W⁆) :
    ⁅w.M, cdK w.N⁆ ≤ ⁅w.N, cdK w.N⁆ := by
  have large := delta_large w yn out
  have bound := total_bound w ls
  have e : (delta w y).range = ⁅(⊤ : Subgroup P), w.W⁆ := by
    have i := card_idx le
    have nz := rel_ne_zero (delta w y).range ⁅(⊤ : Subgroup P), w.W⁆
    apply le_antisymm le
    apply relIndex_eq_one.mp
    by_contra ne
    have hi : 2 ≤ (delta w y).range.relIndex ⁅(⊤ : Subgroup P), w.W⁆ := by omega
    have m := Nat.mul_le_mul (show 3 ≤ Nat.card (delta w y).range from large) hi
    omega
  have act : ⁅(⊤ : Subgroup P), w.W⁆ ≤ ⁅w.N, cdK w.N⁆ := by sorry



























end Stationary

open Stationary in
/-- [CLOSED-VERIFIED] c4/test1/report.md H2.8 ¶1–2, stationary kernel. -/
theorem leaf_L7 (w : Witness P) (c : w.Safe) (small : w.SmallRanks)
    (stationary : w.HM ≤ w.D) : False := by
  -- The order bound on [P,W] avoids a split into the individual rank patterns.
  have hr : 1 ≤ w.r := by unfold Witness.SmallRanks Witness.Rank at small; omega
  obtain ⟨eh, ek⟩ := stationary_eq w stationary
  have ls : ∀ G, w.Intermediate G → Line w G := fun _ hg => lines w c hr ek hg
  obtain ⟨y, yn, out, le⟩ := triple w stationary eh ek ls
  have nz : commRule.inside w.N ≠ ⊥ := by sorry


















theorem split_N7 (w : Witness P) (small : w.SmallRanks) :
    w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1 := small

theorem split_N8 (w : Witness P) (c : w.Branch 2 2) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

namespace L8

omit [Finite P] in
private theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by sorry





private theorem span_line (w : Witness P) {G X : Subgroup P} (hg : w.Intermediate G)
    (hx : X ≤ G) (out : ¬ X ≤ w.N) : X ⊔ w.N = G := by sorry








-- A line with an extra central involution acts trivially on W. On any other
-- line the elementary centre equals its fixed space, so compare via overIso.
private theorem fixed_index (w : Witness P) (hd : w.d = 2) {G : Subgroup P}
    (hg : w.Intermediate G) : 4 ≤ (w.fixed G).relIndex w.W := by
  have ub : w.d ≤ Nat.log 2 ((w.fixed G).relIndex w.W) := by
    apply w.lineMax_le
    intro H hh
    by_cases inside : B H ≤ w.N
    · have hH : B H ≤ w.fixed H := by
        intro z hz
        obtain ⟨_, h2, hc⟩ := mem_B.mp hz
        exact ⟨mem_B.mpr ⟨inside hz, h2, Subgroup.centralizer_le hh.1.le hc⟩, hc⟩
      have hG : w.fixed G ≤ B G := by
        intro z hz
        obtain ⟨hn, h2, _⟩ := mem_B.mp hz.1
        exact mem_B.mpr ⟨hg.1.le hn, h2, hz.2⟩
      obtain ⟨e⟩ := w.overIso G H hg.1 hg.2 hh.1 hh.2
      have cmp := ((Subgroup.card_le_of_le hG).trans_eq (centerRule.card_inside e)).trans
        (Subgroup.card_le_of_le hH)
      apply Nat.log_mono_right
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := w.fixed G))
      exact ((Nat.mul_le_mul_right _ cmp).trans_eq
        (card_rel (show w.fixed H ≤ w.W from inf_le_left))).trans_eq
          (card_rel (show w.fixed G ≤ w.W from inf_le_left)).symm
    · have comm : w.W ≤ Subgroup.centralizer (H : Set P) := by sorry



































private def replaceIn (w : Witness P) (X : Subgroup P) := (w.N ⊓ X) ⊔ w.W

private def gain (w : Witness P) (X : Subgroup P) :=
  (w.N ⊓ X).relIndex (replaceIn w X)

-- An exterior coordinate costs two on restriction to N, but adjoining W
-- to the opposite coordinate gains at least four.
private theorem strict_gain (w : Witness P) (hd : w.d = 2) {G X Y : Subgroup P}
    (hg : w.Intermediate G) (hx : X ≤ G) (out : ¬ X ≤ w.N)
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    w.N.relIndex X < gain w Y := by
  have incl : (w.N ⊓ Y) ⊓ w.W ≤ w.fixed G := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    have h : G ≤ Subgroup.centralizer ({z} : Set P) := by sorry























private theorem improve (w : Witness P) (hd : w.d = 2) {G X Y : Subgroup P}
    (hg : w.Intermediate G) (hx : X ≤ G) (hy : Y ≤ G) (out : ¬ X ≤ w.N)
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    Nat.card X * Nat.card Y < Nat.card (replaceIn w X) * Nat.card (replaceIn w Y) := by
  have ix := strict_gain w hd hg hx out comm
  have iy : w.N.relIndex Y ≤ gain w X := by
    by_cases h : Y ≤ w.N
    · rw [Subgroup.relIndex_eq_one.mpr h]
      exact Nat.pos_of_ne_zero (rel_ne_zero _ _)
    exact (strict_gain w hd hg hy h (Subgroup.le_centralizer_iff.mp comm)).le
  have old (Z : Subgroup P) : Nat.card ↥(w.N ⊓ Z) * w.N.relIndex Z = Nat.card Z := by sorry






















private theorem bound (w : Witness P) {T : Subgroup w.M} (ht : CD.MaximalWeight T)
    {X Y : Subgroup P} (hx : X ≤ w.N) (hy : Y ≤ w.N)
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    Nat.card X * Nat.card Y ≤ CD.weight T := by
  have sub : Y.subgroupOf w.N ≤ Subgroup.centralizer (X.subgroupOf w.N : Set w.N) := by sorry














private theorem replacement_comm (w : Witness P) {X Y : Subgroup P}
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    replaceIn w Y ≤ Subgroup.centralizer (replaceIn w X : Set P) := by sorry













end L8

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.6 ¶1 via H2.1–H2.2. -/
theorem leaf_L8 (w : Witness P) (c : w.Branch 2 2)
    (line : w.Intermediate (w.HM ⊔ w.N)) : False := by
  apply c.moving
  refine le_inf (CD.topRule.inside_le _) ?_
  change (CD.greatest w.M).map w.M.subtype ≤ w.N
  rw [Subgroup.map_le_iff_le_comap]
  apply iSup_le
  intro T
  apply iSup_le
  intro ht
  rw [← Subgroup.map_le_iff_le_comap]
  by_contra out
  let S := Subgroup.centralizer (T : Set w.M)
  have hs : CD.MaximalWeight S := by
    have dual : T ≤ Subgroup.centralizer (S : Set w.M) :=
      Subgroup.le_centralizer_iff.mp (show S ≤ Subgroup.centralizer (T : Set w.M) from le_rfl)
    intro Z
    apply (ht Z).trans
    change Nat.card T * Nat.card S ≤ Nat.card S * _
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le dual)
  have le (V : Subgroup w.M) (hv : CD.MaximalWeight V) :
      V.map w.M.subtype ≤ w.HM ⊔ w.N := by
    have top : V ≤ CD.greatest w.M := le_iSup_of_le V (le_iSup_of_le hv le_rfl)
    exact (Subgroup.map_mono top).trans le_sup_left
  have comm : S.map w.M.subtype ≤ Subgroup.centralizer (T.map w.M.subtype : Set P) := by sorry




































theorem split_N9 (w : Witness P) (c : w.Branch 2 2) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

namespace CD

private theorem maximal_centralizer {X : Subgroup P} (hx : MaximalWeight X) :
    MaximalWeight (Subgroup.centralizer (X : Set P)) := by
  let C := Subgroup.centralizer (X : Set P)
  have h : X ≤ Subgroup.centralizer (C : Set P) := by sorry












private theorem into_cdH {N : Subgroup P} {X : Subgroup N} (hx : MaximalWeight X) :
    X.map N.subtype ≤ cdH N := by sorry





/-- If the greatest CD member of N lies in an isomorphic subgroup M, every
optimal pair of N is also a commuting pair of full weight in M. -/
private theorem cdH_eq_of_le_iso {M N : Subgroup P} (e : M ≃* N) (h : cdH N ≤ M) :
    cdH N = cdH M := by
  apply Subgroup.eq_of_le_of_card_ge _ (topRule.card_inside e).le
  change (greatest N).map N.subtype ≤ cdH M
  unfold greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro X
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hx
  let C := Subgroup.centralizer (X : Set N)
  let A := X.map N.subtype
  let B := C.map N.subtype
  have ha : A ≤ M := (into_cdH hx).trans h
  have hb : B ≤ M := (into_cdH (maximal_centralizer hx)).trans h
  have comm : B.subgroupOf M ≤ Subgroup.centralizer (A.subgroupOf M : Set M) := by
    intro y hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hX
    obtain ⟨u, hu, eu⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hX)
    obtain ⟨v, hv, ev⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hy)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← eu, ← ev]
    exact congrArg N.subtype (Subgroup.mem_centralizer_iff.mp hv u hu)
  have hmax : MaximalWeight (A.subgroupOf M) := by sorry









































end CD

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 application via H2.6. -/
theorem leaf_L9 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (trivial : w.HN ≤ w.D) : False := by sorry




namespace L10

open Subgroup

variable {X Y A T C E : Subgroup P} {m n : ℕ}

omit [Finite P] in
private theorem card_restrict (A X : Subgroup P) :
    Nat.card (A.subgroupOf X) = Nat.card ↥(A ⊓ X) := by sorry



omit [Finite P] in
private theorem card_cut (X A : Subgroup P) :
    Nat.card ↥(A ⊓ X) * X.relIndex A = Nat.card A := by sorry




private theorem card_join (A C : Subgroup P) :
    Nat.card A * Nat.card C ≤ Nat.card ↥(A ⊔ C) * Nat.card ↥(A ⊓ C) := by
  have h := relIndex_le_of_le_right (show A ≤ A ⊔ C from le_sup_left)
    (rel_ne_zero C _)
  calc
    _ = (Nat.card ↥(A ⊓ C) * C.relIndex A) * Nat.card C := by rw [card_cut]
    _ ≤ (Nat.card ↥(A ⊓ C) * C.relIndex (A ⊔ C)) * Nat.card C :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (Nat.card C * C.relIndex (A ⊔ C)) * Nat.card ↥(A ⊓ C) := by ac_rfl
    _ = _ := by sorry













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
    m * m = (Nat.card A * Nat.card C) * (Nat.card T * Nat.card E) := by sorry















private def send (e : X ≃* Y) (A : Subgroup P) : Subgroup P :=
  (A.subgroupOf X).map (Y.subtype.comp e.toMonoidHom)

omit [Finite P] in
private theorem send_card (e : X ≃* Y) (h : A ≤ X) :
    Nat.card (send e A) = Nat.card A := by sorry







omit [Finite P] in
private theorem Pair.send (h : Pair X A T) (e : X ≃* Y) :
    Pair Y (L10.send e A) (L10.send e T) := by sorry












omit [Finite P] in
private theorem Opt.send (h : Opt X m A T) (e : X ≃* Y) :
    Opt Y m (L10.send e A) (L10.send e T) := by sorry




private theorem abstract_bound {Z : Subgroup X} (h : CD.MaximalWeight Z) :
    Bound X (CD.weight Z) := by
  intro A T p
  have le : T.subgroupOf X ≤ centralizer (A.subgroupOf X : Set X) := by sorry













omit [Finite P] in
private theorem abstract_opt (Z : Subgroup X) :
    Opt X (CD.weight Z) (Z.map X.subtype) ((centralizer (Z : Set X)).map X.subtype) := by sorry









variable {w : Witness P}

private theorem fixed_large (c : w.Branch 2 2) {G : Subgroup P} (hg : w.Intermediate G) :
    4 ≤ (w.fixed G).relIndex w.W := by
  have ex : ∃ H, w.Intermediate H ∧ 4 ≤ (w.fixed H).relIndex w.W := by
    by_contra! hn
    have h : w.d ≤ 1 := by
      apply w.lineMax_le
      intro H hh
      have hi := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
        (rel_ne_zero (w.fixed H) w.W) (x := 2)).not.mpr (not_le.mpr (hn H hh))
      omega
    rw [c.rank.2] at h
    contradiction
  obtain ⟨H, hh, h4⟩ := ex
  have bh : B H ≤ w.fixed H := by
    have le : B H ≤ w.N := by
      by_contra out
      have hi : B H ⊔ w.N ≤ H := sup_le (centerRule.inside_le _) hh.1.le
      have e := relIndex_mul_relIndex w.N (B H ⊔ w.N) H le_sup_right hi
      rw [(w.index_line hh).1] at e
      have ne : w.N.relIndex (B H ⊔ w.N) ≠ 1 :=
        fun he => out (le_sup_left.trans (relIndex_eq_one.mp he))
      have eq : H ≤ B H ⊔ w.N := by
        apply relIndex_eq_one.mp
        have d : (B H ⊔ w.N).relIndex H ∣ 2 := ⟨_, e.symm.trans (mul_comm _ _)⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
        · exact h
        rw [h] at e
        omega
      have all : w.W ≤ w.fixed H := by
        intro z hz
        have zH := hh.1.le (centerRule.inside_le _ hz)
        refine ⟨hz, mem_centralizer_iff.mpr fun a ha => ?_⟩
        have la : B H ⊔ w.N ≤ centralizer ({z} : Set P) := by
          refine sup_le ?_ ?_
          · exact fun x hx => mem_centralizer_singleton_iff.mpr
              (mem_centralizer_iff.mp (mem_B.mp hx).2.2 z zH).symm
          · exact fun x hx => mem_centralizer_singleton_iff.mpr
              (mem_centralizer_iff.mp (mem_B.mp hz).2.2 x hx)
        exact mem_centralizer_singleton_iff.mp (la (eq ha))
      rw [relIndex_eq_one.mpr all] at h4
      contradiction
    intro z hz
    obtain ⟨_, hz2, hzH⟩ := mem_B.mp hz
    exact ⟨mem_B.mpr ⟨le hz, hz2, centralizer_le hh.1.le hzH⟩, hzH⟩
  have fg : w.fixed G ≤ B G := by sorry

























































private theorem gain (c : w.Branch 2 2) (out : ¬ A ≤ w.N)
    (comm : T ≤ centralizer (A : Set P)) : 4 ≤ T.relIndex w.W := by
  obtain ⟨G, hg, le⟩ : ∃ G, w.Intermediate G ∧ G ≤ w.N ⊔ A := by
    by_cases h : w.N ⊔ A = ⊤
    · obtain ⟨G, hg, _⟩ := w.covered 1
      exact ⟨G, hg, h ▸ le_top⟩
    exact ⟨_, ⟨⟨le_sup_left, fun hl => out (le_sup_right.trans hl)⟩,
      lt_top_iff_ne_top.mpr h⟩, le_rfl⟩
  have le' : T ⊓ w.W ≤ w.fixed G := by sorry




















private theorem u_inside (c : w.Branch 2 2) : w.U ≤ w.N := by sorry






private def cut (w : Witness P) (A : Subgroup P) := (A ⊓ w.N) ⊔ w.W

private def cost (w : Witness P) (A : Subgroup P) : ℕ := by
  classical
  exact if A ≤ w.N then 1 else 4

private theorem cost_pos (w : Witness P) (A : Subgroup P) : 0 < cost w A := by sorry



private theorem cut_lower (c : w.Branch 2 2) (p : Pair w.M A T) :
    Nat.card A * cost w T ≤ Nat.card (cut w A) * cost w A := by
  have loss : w.N.relIndex A ≤ cost w A := by
    unfold cost
    split
    · next h => exact (relIndex_eq_one.mpr h).le
    · have h := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero w.N _)
      rwa [relIndex_top_right, w.indexN] at h
  have extra : cost w T ≤ (A ⊓ w.N).relIndex w.W := by
    unfold cost
    split
    · exact Nat.pos_of_ne_zero (rel_ne_zero _ _)
    · next h => exact gain c h (le_centralizer_iff.mpr (p.cent.trans
        (centralizer_le inf_le_left)))
  have h : Nat.card ↥(A ⊓ w.N) * (A ⊓ w.N).relIndex w.W ≤ Nat.card (cut w A) := by sorry
























private theorem cut_pair (c : w.Branch 2 2) (p : Pair w.M A T) :
    Pair w.D (cut w A) (cut w T) := by sorry









private theorem cut_opt (c : w.Branch 2 2) (b : Bound w.M m) (p : Opt w.M m A T) :
    Opt w.D m (cut w A) (cut w T) ∧
      Nat.card A * cost w T = Nat.card (cut w A) * cost w A := by
  have q := cut_pair c p.toPair
  have up := b (A := cut w A) (T := cut w T)
    ⟨q.left.trans inf_le_left, q.right.trans inf_le_left, q.cent⟩
  have l := cut_lower c p.toPair
  have r := cut_lower c p.flip.toPair
  have le : (Nat.card (cut w A) * cost w A) * (Nat.card (cut w T) * cost w T) ≤
      (Nat.card A * cost w T) * (Nat.card T * cost w A) := by sorry
























/- A strict chain of optimal pairs. Cutting a chain down from M to D can
lose at most two steps: one when each coordinate crosses N. -/
private inductive Chain (X : Subgroup P) (m : ℕ) (A T : Subgroup P) :
    ℕ → Subgroup P → Subgroup P → Prop where
  | start (p : Opt X m A T) : Chain X m A T 0 A T
  | step {n C E Y Z} (s : Chain X m A T n C E) (p : Opt X m Y Z)
      (inc : C < Y) (dec : Z ≤ E) : Chain X m A T (n+1) Y Z

variable {Y' Z : Subgroup P}

omit [Finite P] in
private theorem Chain.ends (s : Chain X m A T n C E) : Opt X m A T ∧ Opt X m C E := by sorry




omit [Finite P] in
private theorem Chain.pre (s : Chain X m A T n C E) (p : Opt X m Y' Z)
    (i : Y' < A) (d : T ≤ Z) : Chain X m Y' Z (n+1) C E := by sorry





omit [Finite P] in
private theorem Chain.enlarge (s : Chain X m A T n C E) (l : X ≤ Y) :
    Chain Y m A T n C E := by sorry





private theorem Chain.length (s : Chain X m A T n C E) : n ≤ Nat.card C := by sorry




private theorem Chain.send (s : Chain X m A T n C E) (e : X ≃* Y) :
    Chain Y m (L10.send e A) (L10.send e T) n (L10.send e C) (L10.send e E) := by sorry











private def stage (w : Witness P) (A T : Subgroup P) : ℕ := by
  classical
  exact (if A ≤ w.N then 0 else 1) + (if T ≤ w.N then 1 else 0)

private theorem stage_le (w : Witness P) (A T : Subgroup P) : stage w A T ≤ 2 := by sorry



private theorem stage_step (i : A ≤ C) (d : E ≤ T) (w : Witness P) :
    stage w A T ≤ stage w C E ∧
    (stage w A T = stage w C E → cost w A = cost w C ∧ cost w T = cost w E) := by sorry








private theorem Chain.project (s : Chain w.M m A T n C E) (c : w.Branch 2 2)
    (b : Bound w.M m) :
    ∃ k, Chain w.D m (cut w A) (cut w T) k (cut w C) (cut w E) ∧
      n ≤ k + stage w C E := by
  induction s with
  | start p => exact ⟨0, .start (cut_opt c b p).1, Nat.zero_le _⟩
  | @step j C E Y Z s p i d ih =>
    obtain ⟨k, t, lk⟩ := ih
    obtain ⟨q, eq⟩ := cut_opt c b p
    have ia : cut w C ≤ cut w Y := sup_le_sup_right (inf_le_inf_right _ i.le) _
    have ib : cut w Z ≤ cut w E := sup_le_sup_right (inf_le_inf_right _ d) _
    obtain ⟨ls, hs⟩ := stage_step i.le d w
    rcases ia.eq_or_lt with he | lt
    · have hb : cut w Z = cut w E := by
        apply eq_of_le_of_card_ge ib
        have e := t.ends.2.eq.trans q.eq.symm
        rw [he] at e
        exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos e).le
      have hlt : stage w C E < stage w Y Z := by sorry




























/- The cyclic projection has an intermediate optimal pair. An element
of U moved by t but fixed by t² supplies the extra centralizer factor. -/
private def even (f : P →* Four) : Subgroup P where
  carrier := {x | f x ^ 2 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change f (x * y) ^ 2 = 1
    rw [map_mul, mul_pow, show f x ^ 2 = 1 from hx, show f y ^ 2 = 1 from hy, one_mul]
  inv_mem' := by
    intro x hx
    change f x⁻¹ ^ 2 = 1
    rw [map_inv, inv_pow, show f x ^ 2 = 1 from hx, inv_one]

private theorem odd_opt (c : w.Branch 2 2) (cyclic : w.HN ⊔ w.D = w.N)
    (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M) :
    ∃ m H K, Bound w.N m ∧ Opt w.N m H K ∧ ∃ t ∈ H, f t ^ 2 ≠ 1 := by
  by_contra hn
  have le : w.HN ≤ even f := by
    change (CD.greatest w.N).map w.N.subtype ≤ even f
    unfold CD.greatest
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro Z
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro hZ x hx
    exact (show f x ^ 2 = 1 from by
      by_contra odd
      exact hn ⟨_, _, _, abstract_bound hZ, abstract_opt Z, x, hx, odd⟩)
  have nle : w.N ≤ even f := by sorry





















private theorem moved (c : w.Branch 2 2) (f : P →* Four)
    (ker : ∀ x, f x = 1 ↔ x ∈ w.M) {t : P} (odd : f t ^ 2 ≠ 1) :
    ∃ u ∈ w.U, MulAut.conj t u ≠ u := by
  by_contra! h
  have uw : w.U ≤ w.W := by
    intro u hu
    obtain ⟨_, h2, hc⟩ := mem_B.mp hu
    let L := centralizer ({u} : Set P)
    have ml : w.M ≤ L := fun x hx =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hc x hx)
    have tl : t ∈ L := by
      apply mem_centralizer_singleton_iff.mpr
      have he := h u hu
      rw [MulAut.conj_apply] at he
      exact mul_inv_eq_iff_eq_mul.mp he
    refine mem_B.mpr ⟨u_inside c hu, h2, mem_centralizer_iff.mpr ?_⟩
    intro y _
    apply mem_centralizer_singleton_iff.mp
    have lift (z : P) (hz : z ∈ L) (he : f y = f z) : y ∈ L := by sorry



































private theorem moved_even (c : w.Branch 2 2) (f : P →* Four)
    (ker : ∀ x, f x = 1 ↔ x ∈ w.M) {t : P} (odd : f t ^ 2 ≠ 1) :
    ∃ u ∈ w.U, t * u ≠ u * t ∧ t ^ 2 * u = u * t ^ 2 := by
  let g := MulAut.conj t
  let δ := fun x : P => g x * x
  have norm := centerRule.inside_normal w.M
  have mem (x : P) (hx : x ∈ w.U) : δ x ∈ w.U :=
    w.U.mul_mem (norm.conj_mem x hx t) hx
  have sq (x : P) (hx : x ∈ w.U) : x * x = 1 := by
    rw [← pow_two]
    exact (mem_B.mp hx).2.1
  have twice (x : P) (hx : x ∈ w.U) :
      δ (δ x) = MulAut.conj (t ^ 2) x * x := by
    have gs : g x * g x = 1 := by rw [← map_mul, sq x hx, map_one]
    unfold δ g
    rw [map_mul, pow_two, map_mul, MulAut.mul_apply, mul_assoc, ← mul_assoc _ _ x, gs, one_mul]
  have four (x : P) (hx : x ∈ w.U) : δ (δ (δ (δ x))) = 1 := by
    have tm : (t ^ 2) ^ 2 ∈ w.M := (ker _).mp (by
      rw [map_pow, map_pow]
      exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _)
    have tc : MulAut.conj ((t ^ 2) ^ 2) x = x := by
      rw [MulAut.conj_apply]
      exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (mem_B.mp hx).2.2 _ tm)
    have gs : MulAut.conj (t ^ 2) x * MulAut.conj (t ^ 2) x = 1 := by
      rw [← map_mul, sq x hx, map_one]
    rw [twice _ (mem _ (mem _ hx)), twice x hx, map_mul, mul_assoc, ← mul_assoc _ _ x, gs,
      one_mul, ← MulAut.mul_apply, ← map_mul, ← pow_two, tc, sq x hx]
  by_contra! h
  have back (x : P) (hx : x ∈ w.U) (he : δ (δ x) = 1) : δ x = 1 := by sorry






































private theorem intermediate (c : w.Branch 2 2) (f : P →* Four)
    (ker : ∀ x, f x = 1 ↔ x ∈ w.M) (b : Bound w.N m) (p : Opt w.N m A T)
    {t : P} (ht : t ∈ A) (odd : f t ^ 2 ≠ 1) :
    ∃ S, Opt w.N m (A ⊓ even f) S ∧ T ≤ S := by
  obtain ⟨u, hu, moved, fixed⟩ := moved_even c f ker odd
  have central : u ∈ centralizer (↑(A ⊓ even f) : Set P) := by
    apply mem_centralizer_iff.mpr
    intro x hx
    have ev : f x ^ 2 = 1 := hx.2
    rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → b ^ 2 = 1 →
      b = 1 ∨ b = a ^ 2) (f t) (f x) odd ev with hx | hx
    · exact mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ ((ker _).mp hx)
    · let L := centralizer ({u} : Set P)
      have l : t ^ 2 ∈ L := mem_centralizer_singleton_iff.mpr fixed
      have xmem : x * (t ^ 2)⁻¹ ∈ w.M := (ker _).mp
        (by rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
      apply mem_centralizer_singleton_iff.mp
      exact (L.mul_mem_cancel_right (L.inv_mem l)).mp (mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ xmem))
  let S := w.N ⊓ centralizer (↑(A ⊓ even f) : Set P)
  have lt : T < S := by
    refine ⟨le_inf p.right (p.cent.trans (centralizer_le inf_le_left)), ?_⟩
    intro h
    exact moved (mem_centralizer_iff.mp (p.cent (h ⟨u_inside c hu, central⟩)) _ ht)
  have dbl : Nat.card T * 2 ≤ Nat.card S := by
    have nz := rel_ne_zero T S
    have ne : T.relIndex S ≠ 1 := fun h => lt.not_ge (relIndex_eq_one.mp h)
    have eq := card_cut T S
    rw [inf_eq_right.mpr lt.le] at eq
    exact (Nat.mul_le_mul_left _ (show 2 ≤ T.relIndex S by omega)).trans eq.le
  have half : Nat.card ↥(A ⊓ even f) * 2 = Nat.card A := by
    have idx : (even f).relIndex A = 2 := by sorry














































private theorem extend_chain (c : w.Branch 2 2) (f : P →* Four)
    (ker : ∀ x, f x = 1 ↔ x ∈ w.M) (b : Bound w.N m) (p : Opt w.N m Y Z)
    {t : P} (ht : t ∈ Y) (odd : f t ^ 2 ≠ 1) (s : Chain w.D m A T n C E) :
    ∃ A' T' C' E', Chain w.N m A' T' (n+3) C' E' := by
  have l : w.D ≤ w.N := inf_le_right
  have tn : t ^ 2 ∉ w.M := fun h => odd (by rw [← map_pow]; exact (ker _).mpr h)
  have tm : t ∉ w.M := fun h => tn (w.M.pow_mem h 2)
  have ss := s.enlarge l
  have low := (ss.ends.1.flip.join p b).flip
  have dec : A ⊓ Z < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have eq' := low.eq.trans ss.ends.1.eq.symm
    rw [eq] at eq'
    have lt : T < T ⊔ Y := ⟨le_sup_left, fun h =>
      tm (s.ends.1.right (h (mem_sup_right ht))).1⟩
    exact (card_strict lt).ne (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq').symm
  have high := ss.ends.2.join p b
  have ht' : t ∈ C ⊔ Y := mem_sup_right ht
  obtain ⟨S, mid, le⟩ := intermediate c f ker b high ht' odd
  have first : C < (C ⊔ Y) ⊓ even f := by
    refine ⟨le_inf le_sup_left (fun x hx => show f x ^ 2 = 1 by
      rw [(ker _).mpr (s.ends.2.left hx).1, one_pow]), ?_⟩
    intro h
    have even2 : t ^ 2 ∈ even f := by
      change f (t ^ 2) ^ 2 = 1
      rw [map_pow]
      exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _
    exact tn (s.ends.2.left (h ⟨(C ⊔ Y).pow_mem ht' 2, even2⟩)).1
  have last : (C ⊔ Y) ⊓ even f < C ⊔ Y :=
    ⟨inf_le_left, fun h => odd (h ht').2⟩
  have down : S ≤ E := by sorry







































private theorem contradiction_of_cyclic (c : w.Branch 2 2)
    (cyclic : w.HN ⊔ w.D = w.N) : False := by
  obtain ⟨f, _, ker⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨m, H, K, b, p, t, ht, odd⟩ := odd_opt c cyclic f ker
  let e := w.iso.some
  have bm : Bound w.M m := by
    intro A T q
    have h := b (q.send e)
    rwa [send_card e q.left, send_card e q.right] at h
  -- Transporting the three extra steps back to M and cutting loses at most two.
  have unbounded (j : ℕ) : ∃ n A T C E, Chain w.D m A T n C E ∧ j ≤ n := by sorry






















end L10

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 cover lemma via H2.6. -/
theorem leaf_L10 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (cyclic : w.HN ⊔ w.D = w.N) : False := by sorry



/-- [CLOSED-VERIFIED] L3/leaf_O1_draft.md §§1–4 and L3/leaf_O1_review.md: plane transport at r = 2. -/
theorem leaf_O1 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (middle : w.imageN = 2) : False := by sorry



theorem split_N10 (w : Witness P) : w.HP ≤ w.N ∨ ¬ w.HP ≤ w.N := Classical.em _

namespace CD

private theorem maximal_le_top_inside {A : Subgroup P} (hA : MaximalWeight A) :
    A ≤ cdH (⊤ : Subgroup P) := by sorry






private theorem weight_le_ambient (X : Subgroup P) (A : Subgroup X) :
    weight A ≤ weight (A.map X.subtype) := by sorry











private theorem weight_le_inside {A X : Subgroup P} (ha : A ≤ X)
    (hc : Subgroup.centralizer (A : Set P) ≤ X) :
    weight A ≤ weight (A.subgroupOf X) := by sorry













end CD

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6: H_P ≤ N forces H_M ≤ D. -/
theorem leaf_L11 (w : Witness P) (c : w.Branch 2 1) (stationary : w.HP ≤ w.N) :
    False := by sorry



























theorem split_N11 (w : Witness P) :
    w.HP ⊔ w.M ≠ ⊤ ∨ (w.HP ⊔ w.M = ⊤ ∧ w.HP < ⊤) ∨ w.HP = ⊤ := by sorry







/-- [OPEN] c3/test1/report.md H5.6: H_P has proper image in P/M. -/
theorem leaf_O2 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (proper : w.HP ⊔ w.M ≠ ⊤) : False := by sorry



namespace L12

private abbrev cent (A : Subgroup P) := Subgroup.centralizer (A : Set P)

omit [Finite P] in
private theorem card_rel (A B : Subgroup P) :
    Nat.card (A ⊓ B : Subgroup P) * A.relIndex B = Nat.card B := by sorry




private theorem card_join (A B : Subgroup P) :
    Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup P) * Nat.card (A ⊔ B : Subgroup P) := by sorry












omit [Finite P] in
private theorem cent_join {A B C : Subgroup P} (ha : A ≤ cent C) (hb : A ≤ cent B) :
    A ≤ cent (C ⊔ B) :=
  Subgroup.le_centralizer_iff.mpr (sup_le (Subgroup.le_centralizer_iff.mp ha)
    (Subgroup.le_centralizer_iff.mp hb))

private theorem max_join {A B : Subgroup P} (ha : CD.MaximalWeight A)
    (hb : CD.MaximalWeight B) : CD.MaximalWeight (A ⊔ B) := by
  have h₁ : cent A ⊓ cent B ≤ cent (A ⊔ B) := cent_join inf_le_left inf_le_right
  have h₂ : cent A ⊔ cent B ≤ cent (A ⊓ B) :=
    sup_le (Subgroup.centralizer_le (show (↑(A ⊓ B) : Set P) ⊆ A from fun _ h => h.1))
      (Subgroup.centralizer_le (show (↑(A ⊓ B) : Set P) ⊆ B from fun _ h => h.2))
  have h := Nat.mul_le_mul (card_join A B) ((card_join (cent A) (cent B)).trans
    (Nat.mul_le_mul (Subgroup.card_le_of_le h₁) (Subgroup.card_le_of_le h₂)))
  have prod : CD.weight A * CD.weight B ≤ CD.weight (A ⊔ B) * CD.weight (A ⊓ B) := by
    unfold CD.weight
    calc
      _ = (Nat.card A * Nat.card B) * (Nat.card (cent A) * Nat.card (cent B)) := by sorry



















private theorem greatest_max (T : Type) [Group T] [Finite T] :
    CD.MaximalWeight (CD.greatest T) := by
  obtain ⟨A, ha⟩ := Finite.exists_max (CD.weight (P := T))
  have : Nonempty {X : Subgroup T // CD.MaximalWeight X} := ⟨⟨A, ha⟩⟩
  obtain ⟨⟨B, hb⟩, hB⟩ := Finite.exists_max fun X : {X : Subgroup T // CD.MaximalWeight X} =>
    Nat.card X.val
  have eq : CD.greatest T = B := by sorry















private def mass (X : Subgroup P) := CD.weight (CD.greatest X)

private structure Pair (X A C : Subgroup P) : Prop where
  left : A ≤ X
  right : C ≤ X
  comm : C ≤ cent A

private theorem optimal (X : Subgroup P) :
    Pair X (cdH X) (cdK X) ∧ Nat.card (cdH X) * Nat.card (cdK X) = mass X := by sorry












private theorem pair_bound {X A C : Subgroup P} (h : Pair X A C) :
    Nat.card A * Nat.card C ≤ mass X ∧
      (mass X ≤ Nat.card A * Nat.card C → A ≤ cdH X) := by
  have hc : C.subgroupOf X ≤ cent (A.subgroupOf X) := by
    intro c hC
    apply Subgroup.mem_centralizer_iff.mpr
    intro a hA
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp
      (h.comm (Subgroup.mem_subgroupOf.mp hC)) _ (Subgroup.mem_subgroupOf.mp hA))
  have bd : Nat.card A * Nat.card C ≤ CD.weight (A.subgroupOf X) := by sorry





















private theorem mass_inclusion {X Y : Subgroup P} (h : Y ≤ X) :
    mass Y ≤ mass X ∧ (mass X ≤ mass Y → cdH Y ≤ cdH X) := by sorry






omit [Finite P] in
private theorem fills {Y X A : Subgroup P} (hy : Y ≤ X)
    (hi : Y.relIndex X = 2) (ha : A ≤ X) (out : ¬ A ≤ Y) : A ⊔ Y = X := by sorry









-- Across an index-two inclusion Y ≤ X, any central subgroup Z of Y moved
-- by X compensates on the opposite side of a commuting pair for leaving Y.
private theorem wall {X Y Z : Subgroup P} [Y.Normal] (hy : Y ≤ X)
    (hi : Y.relIndex X = 2) (hz : Z ≤ Y) (hc : Z ≤ cent Y) (hm : ¬ Z ≤ cent X) :
    mass X = mass Y ∧ cdH X ⊓ Y = cdH Y := by
  have cost {A C : Subgroup P} (ha : A ≤ X) (comm : C ≤ cent A) :
      Y.relIndex A ≤ (Y ⊓ C).relIndex ((Y ⊓ C) ⊔ Z) := by
    have nz := rel_ne_zero (Y ⊓ C) ((Y ⊓ C) ⊔ Z)
    by_cases h : A ≤ Y
    · rw [Subgroup.relIndex_eq_one.mpr h]
      omega
    have ne : (Y ⊓ C).relIndex ((Y ⊓ C) ⊔ Z) ≠ 1 := by
      intro e
      have le : Z ≤ C := le_sup_right.trans ((Subgroup.relIndex_eq_one.mp e).trans inf_le_right)
      apply hm
      rw [← fills hy hi ha h]
      exact cent_join (le.trans comm) hc
    have ub := Subgroup.relIndex_le_of_le_right ha (rel_ne_zero Y X)
    omega
  have gain (A : Subgroup P) :
      Nat.card (Y ⊓ A : Subgroup P) * (Y ⊓ A).relIndex ((Y ⊓ A) ⊔ Z) =
        Nat.card ((Y ⊓ A) ⊔ Z : Subgroup P) := by
    simpa only [inf_eq_left.mpr (show Y ⊓ A ≤ (Y ⊓ A) ⊔ Z from le_sup_left)] using
      card_rel (Y ⊓ A) ((Y ⊓ A) ⊔ Z)
  obtain ⟨⟨ha, hb, comm⟩, he⟩ := optimal X
  let A := cdH X
  let C := cdK X
  have rev : A ≤ cent C := Subgroup.le_centralizer_iff.mp comm
  have hpair : Pair Y ((Y ⊓ A) ⊔ Z) ((Y ⊓ C) ⊔ Z) := by
    refine ⟨sup_le inf_le_left hz, sup_le inf_le_left hz, sup_le ?_ ?_⟩
    · apply cent_join
      · exact (inf_le_right.trans comm).trans
          (Subgroup.centralizer_le (show (↑(Y ⊓ A) : Set P) ⊆ A from fun _ h => h.2))
      · exact inf_le_left.trans (Subgroup.le_centralizer_iff.mp hc)
    · exact hc.trans (Subgroup.centralizer_le
        (show (↑((Y ⊓ A) ⊔ Z) : Set P) ⊆ Y from sup_le inf_le_left hz))
  have ge : mass X ≤ Nat.card ((Y ⊓ A) ⊔ Z : Subgroup P) *
      Nat.card ((Y ⊓ C) ⊔ Z : Subgroup P) := by
    calc
      _ = (Nat.card (Y ⊓ A : Subgroup P) * Nat.card (Y ⊓ C : Subgroup P)) *
          (Y.relIndex C * Y.relIndex A) := by sorry

















































private theorem restrict_lines (w : Witness P) (rank : w.Rank 2 1)
    {G : Subgroup P} (hg : w.Intermediate G) :
    mass (⊤ : Subgroup P) = mass G ∧ w.HP ⊓ G = cdH G := by sorry















private theorem restrict_kernel (w : Witness P) (rank : w.Rank 2 1) :
    mass (⊤ : Subgroup P) = mass w.N ∧ w.HP ⊓ w.N = w.HN := by
  have ex : ∃ G, w.Intermediate G ∧ ¬ w.W ≤ cent G := by
    by_contra! h
    have hd : w.d ≤ 0 := by sorry



















private theorem plane (w : Witness P) (rank : w.Rank 2 1) (moves : ¬ w.HP ≤ w.N) :
    w.HP ⊔ w.N = ⊤ := by sorry




















private theorem restrict_M (w : Witness P) (rank : w.Rank 2 1)
    (onto : w.HP ⊔ w.M = ⊤) (full : w.HP ⊔ w.N = ⊤) : w.HP ⊓ w.M = w.HM := by
  obtain ⟨m, e⟩ := restrict_kernel w rank
  have hm : mass w.M = mass w.N := by sorry



















private def cutEquiv {X G : Subgroup P} (h : X ⊓ G = cdH G) :
    G.subgroupOf X ≃* CD.topRule.obj G := by
  have eq : (G.subgroupOf X).map X.subtype = cdH G := by
    rw [Subgroup.subgroupOf_map_subtype, inf_comm, h]
  exact ((G.subgroupOf X).equivMapOfInjective X.subtype X.subtype_injective).trans
    ((MulEquiv.subgroupCongr eq).trans
      ((CD.topRule.obj G).equivMapOfInjective G.subtype G.subtype_injective).symm)

private theorem cut_iso {X G H : Subgroup P} (hg : X ⊓ G = cdH G)
    (hh : X ⊓ H = cdH H) (e : G ≃* H) :
    Nonempty (G.subgroupOf X ≃* H.subgroupOf X) := by sorry






omit [Finite P] in
private def quotientCut (X Y : Subgroup P) [Y.Normal] (full : X ⊔ Y = ⊤) :
    X ⧸ Y.subgroupOf X ≃* P ⧸ Y := by
  let f := (QuotientGroup.mk' Y).comp X.subtype
  have ker : f.ker = Y.subgroupOf X := by
    ext x
    exact QuotientGroup.eq_one_iff (x : P)
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Y q
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x ∈ X ⊔ Y by rw [full]; exact Subgroup.mem_top _)
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [map_mul, show (QuotientGroup.mk' Y) b = 1 from (QuotientGroup.eq_one_iff b).mpr hb,
      mul_one]
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ onto)

private theorem lift_line (w : Witness P) {X : Subgroup P} {T : Subgroup X}
    (lo : w.N.subgroupOf X < T) (hi : T < ⊤) :
    ∃ G, w.Intermediate G ∧ G.subgroupOf X = T := by
  let G := T.map X.subtype ⊔ w.N
  have eq : G.subgroupOf X = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩ :=
        Subgroup.mem_sup_of_normal_right.mp (Subgroup.mem_subgroupOf.mp hx)
      have k : a⁻¹ * x ∈ w.N.subgroupOf X := by sorry

























end L12

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6, proper sub-witness on H_P. -/
theorem leaf_L12 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (onto : w.HP ⊔ w.M = ⊤) (proper : w.HP < ⊤) : False := by
  have full := L12.plane w c.rank moves
  have m := L12.restrict_M w c.rank onto full
  have n := (L12.restrict_kernel w c.rank).2
  have smaller : Nat.card w.HP < Nat.card P := by sorry























/-! ### O3: transport of the common intersection (L2/leaf_O3_draft.md, O3.7) -/

def Witness.transportedJoin (w : Witness P) (f : w.M ≃* w.N) : Subgroup P :=
  w.D ⊔ (w.D.subgroupOf w.M).map (w.N.subtype.comp f.toMonoidHom)

def Witness.abelianD (w : Witness P) : Prop := ∀ x y : w.D, x * y = y * x

/-- For a fixed kernel isomorphism, D f(D) is N or the middle subgroup of N/D.
It cannot be D, since squares of M lie in D whereas some square of N does not. -/
theorem split_O3 (w : Witness P) (c : w.Branch 2 1) (f : w.M ≃* w.N) :
    (w.transportedJoin f = w.N ∧ w.abelianD) ∨
    (w.transportedJoin f = w.N ∧ ¬ w.abelianD) ∨
    (w.D < w.transportedJoin f ∧ w.transportedJoin f < w.N ∧ w.abelianD) ∨
    (w.D < w.transportedJoin f ∧ w.transportedJoin f < w.N ∧ ¬ w.abelianD) := by
  have upper : w.transportedJoin f ≤ w.N := by
    refine sup_le inf_le_right ?_
    rintro _ ⟨y, _, rfl⟩
    exact (f y).property
  have lower : w.D < w.transportedJoin f := by
    refine ⟨le_sup_left, fun le => ?_⟩
    obtain ⟨x, hx, hx2⟩ := w.square_outside c.full
    obtain ⟨y, hy⟩ := f.surjective ⟨x, hx⟩
    obtain ⟨g, _, hk⟩ := quotient_map w.N w.klein.some
    have hd : y ^ 2 ∈ w.D.subgroupOf w.M := by
      refine ⟨(y ^ 2 : w.M).property, (hk _).mp ?_⟩
      rw [map_pow, map_pow]
      exact (by decide : ∀ z : Klein, z ^ 2 = 1) _
    apply hx2
    have hmem : x ^ 2 ∈ w.transportedJoin f := by sorry





























-- Adjoining W to the bottom CD subgroup of M gains the whole index [M : D].
-- Thus the resulting subgroup already exhausts the ambient centralizer of D.
private theorem O3_I_cent (w : Witness P) (c : w.Branch 2 1) (hm : w.HM = w.M) :
    L12.cent w.D = cdK w.M ⊔ w.W := by
  have km := (L12.optimal w.M).1.comm
  have mass := (L12.optimal w.M).2
  change cdH w.M = w.M at hm
  rw [hm] at km mass
  have wn : w.W ≤ L12.cent w.N := fun _ hz => (mem_B.mp hz).2.2
  have meet : cdK w.M ⊓ w.W ≤ w.R := by
    have h : cdK w.M ⊓ w.W ≤ L12.cent (w.M ⊔ w.N) :=
      L12.cent_join (inf_le_left.trans km) (inf_le_right.trans wn)
    rw [c.full] at h
    exact fun _ hz => mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.2).2.1, h hz⟩
  have gain : 4 ≤ (cdK w.M).relIndex (cdK w.M ⊔ w.W) := by
    have i := Subgroup.relIndex_le_of_le_left meet (rel_ne_zero _ w.W)
    rw [rel_inf_of_le le_rfl] at i
    have j := Nat.pow_log_le_self 2 (rel_ne_zero w.R w.W)
    rw [show Nat.log 2 (w.R.relIndex w.W) = 2 from c.rank.1] at j
    exact (j.trans i).trans (Subgroup.relIndex_le_of_le_right le_sup_right (rel_ne_zero _ _))
  have cost : Nat.card w.D * 4 = Nat.card w.M := by
    have i : w.N.relIndex w.M = 4 := by
      rw [← Subgroup.relIndex_sup_right, c.full, Subgroup.relIndex_top_right, w.indexN]
    rw [← i, Witness.D, inf_comm, L12.card_rel]
  have le : cdK w.M ⊔ w.W ≤ L12.cent w.D :=
    sup_le (km.trans (Subgroup.centralizer_le (show w.D ≤ w.M from inf_le_left)))
      (wn.trans (Subgroup.centralizer_le (show w.D ≤ w.N from inf_le_right)))
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge le
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := w.D))
  calc
    _ ≤ L12.mass (⊤ : Subgroup P) :=
      (L12.pair_bound (X := ⊤) (A := w.D) (C := L12.cent w.D) ⟨le_top, le_top, le_rfl⟩).1
    _ = L12.mass w.N := (L12.restrict_kernel w c.rank).1
    _ = L12.mass w.M := by
      rw [← (L12.optimal w.N).2, ← (L12.optimal w.M).2]
      exact congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some.symm)
        (CD.bottomRule.card_inside w.iso.some.symm)
    _ = Nat.card w.D * (Nat.card (cdK w.M) * 4) := by
      rw [← mass, mul_comm (Nat.card (cdK w.M)) 4, ← mul_assoc, cost]
    _ ≤ _ := by sorry









































/-- [CLOSED-VERIFIED] L2/leaf_O3_draft.md O3.I.ab; L2/leaf_O3_review.md. -/
theorem leaf_O3_I_ab (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (full : w.transportedJoin f = w.N)
    (ab : w.abelianD) : False := by
  have hm := L12.restrict_M w c.rank (by rw [allP, top_sup_eq]) (L12.plane w c.rank moves)
  have hn := (L12.restrict_kernel w c.rank).2
  rw [allP, top_inf_eq] at hm hn
  have cent := O3_I_cent w c hm.symm
  have kn : cdK w.N ≤ w.M := by
    have h := (L12.optimal w.N).1.comm
    rw [show cdH w.N = w.N from hn.symm] at h
    apply (h.trans (Subgroup.centralizer_le (show w.D ≤ w.N from inf_le_right))).trans
    exact cent.le.trans (sup_le (CD.bottomRule.inside_le _) (c.safe.trans inf_le_left))
  -- Only the squares of D need to be central in M, not necessarily trivial.
  have sqD : ∀ x ∈ w.D, x ^ 2 ∈ cdK w.M := by
    intro x hx
    have h : x ∈ L12.cent w.D := Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg w.D.subtype (ab ⟨y, hy⟩ ⟨x, hx⟩)
    rw [cent] at h
    have : w.W.Normal := centerRule.inside_normal _
    obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h
    have comm : Commute k z := congrArg w.D.subtype
      (ab ⟨k, (w.D.mul_mem_cancel_right (c.safe hz)).mp hx⟩ ⟨z, c.safe hz⟩)
    rw [comm.mul_pow, (mem_B.mp hz).2.1, mul_one]
    exact (cdK w.M).pow_mem hk _
  obtain ⟨x, hx, hsq⟩ := w.square_outside c.full
  rw [← full] at hx
  unfold Witness.transportedJoin at hx
  obtain ⟨d, hd, _, ⟨y, hy, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have fy : (f y : P) ^ 2 ∈ w.M := by sorry







































/-- [CLOSED-VERIFIED] L3/leaf_O3_I_na_draft.md §§1–5 and L3/leaf_O3_I_na_review.md: local induction. -/
theorem leaf_O3_I_na (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (full : w.transportedJoin f = w.N)
    (na : ¬ w.abelianD) : False := by sorry




namespace O3II

open Subgroup
open scoped commutatorElement

variable {w : Witness P}

private theorem bottom_inclusion {X : Subgroup P} (allP : w.HP = ⊤)
    (cut : w.HP ⊓ X = cdH X) (mass : L12.mass (⊤ : Subgroup P) = L12.mass X) :
    cdK (⊤ : Subgroup P) ≤ cdK X := by
  have h := (L12.optimal X).1.comm
  have eq := (L12.optimal X).2
  rw [allP, top_inf_eq] at cut
  rw [← cut] at h eq
  have le : cdK X ≤ centralizer (X : Set P) := h
  have same : cdK X = centralizer (X : Set P) := by sorry



















-- The bottom of N is generated by the ambient centre and W. All its
-- squares therefore occur in every bottom, forcing them to vanish.
private theorem elementary_bottom (c : w.Branch 2 1) (allP : w.HP = ⊤) :
    cdK w.N = w.W := by
  let K := cdK (⊤ : Subgroup P)
  have hr : 1 ≤ w.r := by rw [c.rank.1]; decide
  obtain ⟨mn, hn⟩ := L12.restrict_kernel w c.rank
  have kn : K ≤ cdK w.N := bottom_inclusion allP hn mn
  have km : K ≤ cdK w.M := by
    apply bottom_inclusion allP (L12.restrict_M w c.rank (by rw [allP, top_sup_eq])
      (by rw [allP, top_sup_eq]))
    rw [mn, ← (L12.optimal w.N).2, ← (L12.optimal w.M).2]
    exact (congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some)
      (CD.bottomRule.card_inside w.iso.some)).symm
  have central : K ≤ centralizer (↑(⊤ : Subgroup P) : Set P) := by
    rw [← allP]
    exact Stationary.kcomm _
  have idx : 4 ≤ K.relIndex w.W := by
    have le : K ⊓ w.W ≤ w.R := fun _ h =>
      mem_B.mpr ⟨mem_top _, (mem_B.mp h.2).2.1, central h.1⟩
    have cmp := relIndex_le_of_le_left le (rel_ne_zero _ w.W)
    rw [rel_inf_of_le le_rfl] at cmp
    have r := c.rank.1
    unfold Witness.r at r
    exact (show 4 ≤ w.R.relIndex w.W by
      simpa only [r] using Nat.pow_log_le_self 2 (rel_ne_zero w.R w.W)).trans cmp
  have span : K ⊔ w.W = cdK w.N := by
    apply eq_of_le_of_card_ge (sup_le kn (Stationary.centerK _))
    have eq := ((L12.optimal (⊤ : Subgroup P)).2.trans mn).trans (L12.optimal w.N).2.symm
    rw [allP, top_inf_eq] at hn
    change Nat.card w.HP * Nat.card K = Nat.card w.HN * Nat.card (cdK w.N) at eq
    rw [allP, card_top, ← hn, ← w.N.card_mul_index, w.indexN, mul_assoc] at eq
    have : K.Normal := CD.bottomRule.inside_normal _
    rw [← Stationary.card_idx (show K ≤ K ⊔ w.W from le_sup_left), relIndex_sup_left,
      ← Nat.eq_of_mul_eq_mul_left Nat.card_pos eq, mul_comm 4]
    exact Nat.mul_le_mul_left _ idx
  let A := Escape.squareOn CD.bottomRule
  have incl {X : Subgroup P} (h : K ≤ cdK X) : A.inside w.N ≤ A.inside X := by
    apply (Escape.squareOn_le _).mpr
    intro z hz
    change z ∈ cdK w.N at hz
    rw [← span] at hz
    have : w.W.Normal := centerRule.inside_normal _
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hz
    have comm : Commute y x := mem_centralizer_iff.mp (central hx) y (mem_top _)
    rw [comm.symm.mul_pow, (mem_B.mp hy).2.1, mul_one]
    exact (Escape.squareOn_le CD.bottomRule).mp le_rfl x (h hx)
  have zero : A.inside w.N = ⊥ := by sorry






























































private theorem span_D (c : w.Branch 2 1) (allP : w.HP = ⊤) (ab : w.abelianD) :
    w.U ⊔ w.W = w.D := by
  have hr : 1 ≤ w.r := by rw [c.rank.1]; decide
  have ud : w.U ≤ w.D := by
    refine le_inf (centerRule.inside_le _) ?_
    intro x hx
    obtain ⟨G, hg, xg⟩ := w.covered x
    have com : w.U ≤ centralizer (w.W : Set P) :=
      fun _ hu => centralizer_le (c.safe.trans inf_le_left) (mem_B.mp hu).2.2
    exact Stationary.fixed_only w c.toSafe hr hg (show G ⊓ w.U ≤ G from inf_le_left)
      (le_centralizer_iff.mp (inf_le_right.trans com)) ⟨xg, hx⟩
  apply eq_of_le_of_card_ge (sup_le ud c.safe)
  have comm : w.D ≤ centralizer (w.D : Set P) := fun z hz =>
    mem_centralizer_iff.mpr fun x hx => congrArg w.D.subtype (ab ⟨x,hx⟩ ⟨z,hz⟩)
  have bound := (L12.pair_bound (X := w.N) (A := w.D) (C := w.D)
    ⟨inf_le_right, inf_le_right, comm⟩).1
  have hn := (L12.restrict_kernel w c.rank).2
  rw [allP, top_inf_eq] at hn
  change w.N = cdH w.N at hn
  have size : Nat.card w.N = Nat.card w.D * 4 := by
    rw [← Stationary.card_idx (show w.D ≤ w.N from inf_le_right),
      rel_inf_of_le le_rfl, ← relIndex_sup_left, c.full, relIndex_top_right, w.indexM]
  rw [← (L12.optimal w.N).2, ← hn, elementary_bottom c allP, size, mul_assoc] at bound
  have upper := Nat.le_of_mul_le_mul_left bound Nat.card_pos
  have meet : w.U ⊓ w.W ≤ w.R := by sorry









































private theorem small_central {H : Subgroup P} [H.Normal] (size : Nat.card H ≤ 2) :
    H ≤ centralizer (↑(⊤ : Subgroup P) : Set P) := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at size
  have small : (Finset.univ.erase (1 : H)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  intro z hz
  apply mem_centralizer_iff.mpr
  intro x _
  by_cases e : z = 1
  · simp [e]
  have ne : x * z * x⁻¹ ≠ 1 := by sorry





















private theorem line (c : w.Branch 2 1) (allP : w.HP = ⊤)
    {G : Subgroup P} (hg : w.Intermediate G) : Stationary.Line w G := by
  have hr : 1 ≤ w.r := by rw [c.rank.1]; decide
  obtain ⟨eq, he, kl, span⟩ := Stationary.line_eq w c.toSafe hr hg
  have cut := (L12.restrict_lines w c.rank hg).2
  rw [allP, top_inf_eq] at cut
  have out : ¬ cdH G ≤ w.N := by rw [← cut]; exact hg.1.not_ge
  refine ⟨hg, he, kl, span, ?_, out, Stationary.line_gen w hg (CD.topRule.inside_le _) out⟩
  have card : Nat.card w.HN * w.N.relIndex (cdH G) = Nat.card (cdH G) := by sorry















private theorem central_D (c : w.Branch 2 1) (allP : w.HP = ⊤)
    (span : w.U ⊔ w.W = w.D) :
    Escape.El w.D ∧ ∀ g : P, ∀ z ∈ w.D, ⁅g,z⁆ ∈ w.U := by sorry
























private theorem exterior (w : Witness P) {a : P} (an : a ∈ w.N)
    (am : a ∉ w.M) (a2 : a ^ 2 = 1) {G : Subgroup P} (hg : w.Intermediate G) :
    ∃ g ∈ G, g ∉ w.N ∧ g ^ 2 = 1 := by sorry









-- Every line has an exterior involution. Correcting its cyclic coordinate
-- by t² preserves its order modulo U, as does changing the lift by D.
private theorem square_in_U (w : Witness P) (el : Escape.El w.D)
    (central : ∀ g : P, ∀ z ∈ w.D, ⁅g,z⁆ ∈ w.U)
    {t : P} (tn : t ∈ w.N) (am : t ^ 2 ∉ w.M) (a2 : (t ^ 2) ^ 2 = 1)
    {x : P} (xm : x ∈ w.M) : x ^ 2 ∈ w.U := by
  have : w.U.Normal := centerRule.inside_normal _
  let π := QuotientGroup.mk' w.U
  have ker (y : P) : π y = 1 ↔ y ∈ w.U := QuotientGroup.eq_one_iff _
  have comm (g z : P) (hz : z ∈ w.D) : Commute (π g) (π z) :=
    commutatorElement_eq_one_iff_mul_comm.mp (by
      rw [← map_commutatorElement]; exact (ker _).mpr (central g z hz))
  have commA (g : P) : Commute (π g) (π (t ^ 2)) := by
    have h := Escape.old w g t
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement, sq t, Escape.bracket_mul, map_mul, map_mul, map_mul,
      map_inv, (comm t _ h).mul_inv_cancel, ← sq, ← map_pow, el _ h, map_one]
  by_cases xn : x ∈ w.N
  · rw [el _ ⟨xm,xn⟩]
    exact w.U.one_mem
  obtain ⟨G, hg, xg⟩ := w.covered x
  have an := w.N.pow_mem tn 2
  obtain ⟨g, gg, gn, g2⟩ := exterior w an am a2 hg
  have n := Escape.pair_line hg xg gg xn gn
  have lift : ∃ b : P, x * b ∈ w.D ∧ π b ^ 2 = 1 := by
    rcases Escape.even_part am a2 (show g ^ 2 ∈ w.M by rw [g2]; exact w.M.one_mem) with m | m
    · exact ⟨g, ⟨w.M.mul_mem xm m, n⟩, by rw [← map_pow, g2, map_one]⟩
    · refine ⟨g * t ^ 2, ⟨w.M.mul_mem xm m, by rw [← mul_assoc]; exact w.N.mul_mem n an⟩, ?_⟩
      rw [map_mul, (commA g).mul_pow, ← map_pow, ← map_pow, g2, a2, map_one, one_mul]
  obtain ⟨b, hb, b2⟩ := lift
  apply (ker _).mp
  calc
    π (x ^ 2) = π ((x * b) * b⁻¹) ^ 2 := by rw [mul_inv_cancel_right, map_pow]
    _ = 1 := by sorry


































end O3II

/-- [CLOSED-VERIFIED] L2/leaf_O3_review.md, additional closure O3.II.ab. -/
theorem leaf_O3_II_ab (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (ab : w.abelianD) : False := by
  obtain ⟨el, central⟩ := O3II.central_D c allP (O3II.span_D c allP ab)
  obtain ⟨t, tn, am⟩ := w.square_outside c.full
  obtain ⟨y, hy⟩ := f.surjective ⟨t, tn⟩
  obtain ⟨k, _, hk⟩ := quotient_map w.N w.klein.some
  have hd : (y : P) ^ 2 ∈ w.D := by
    refine ⟨w.M.pow_mem y.property 2, (hk _).mp ?_⟩
    rw [map_pow]
    exact (by decide : ∀ z : Klein, z ^ 2 = 1) _
  have eq : (f (y ^ 2) : P) = t ^ 2 := by rw [map_pow, hy, Subgroup.coe_pow]
  have a2 : (t ^ 2) ^ 2 = 1 := by sorry




















def Witness.transportCore (w : Witness P) (f : w.M ≃* w.N) : Subgroup P :=
  w.D ⊓ (w.D.subgroupOf w.N).map (w.M.subtype.comp f.symm.toMonoidHom)

/-- L3/leaf_O3_II_na_draft.md: normality of D ∩ f⁻¹(D) in P, not just in M. -/
theorem split_O3_II_na (w : Witness P) (f : w.M ≃* w.N) :
    (w.transportCore f).Normal ∨ ¬ (w.transportCore f).Normal := Classical.em _

namespace O3II

open Subgroup
open scoped commutatorElement

variable {w : Witness P}

-- Without an exterior involution on this line, all elementary subgroups
-- of P lie in both kernels. Their maximum-order intersection then descends.
private theorem exterior_min (c : w.Safe) {G : Subgroup P} (hg : w.Intermediate G) :
    ∃ g ∈ G, g ∉ w.N ∧ g ^ 2 = 1 := by
  by_contra! bad
  have inn (x : P) (hx : x ^ 2 = 1) : x ∈ w.N := by
    by_contra xn
    have xg : x ∉ G := fun h => bad x h xn hx
    obtain ⟨H, hh, xh⟩ := w.covered x
    obtain ⟨z, zg, zh, z2⟩ := transfer_power (w.overIso H G hh.1 hh.2 hg.1 hg.2).some xh xg hx
    exact bad z zg (fun zn => zh (hh.1.le zn)) z2
  have inm (x : P) (hx : x ^ 2 = 1) : x ∈ w.M := by
    by_contra xm
    obtain ⟨z, _, zn, z2⟩ := transfer_power w.iso.some.symm (inn x hx) xm hx
    exact zn (inn z z2)
  have common (X : Subgroup P) (sub : ∀ x : P, x ^ 2 = 1 → x ∈ X) :
      Escape.core.inside X = Escape.L (⊤ : Subgroup P) := by sorry
































private theorem core_mem (f : w.M ≃* w.N) (x : w.M) :
    (x : P) ∈ w.transportCore f ↔ (x : P) ∈ w.N ∧ (f x : P) ∈ w.M := by sorry










-- The cyclic coordinate of f on D has order at most two. Conjugation
-- preserves its kernel, hence fixes this coordinate.
private theorem core_central (f : w.M ≃* w.N) (hi : w.transportedJoin f < w.N)
    (h : (w.transportCore f).Normal) :
    ∀ x ∈ w.D, x ^ 2 ∈ w.transportCore f ∧ ∀ g : P, ⁅g,x⁆ ∈ w.transportCore f := by
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  let b := a.comp (w.N.subtype.comp f.toMonoidHom)
  have mem (x : w.M) (xn : (x : P) ∈ w.N) : (x : P) ∈ w.transportCore f ↔ b x = 1 :=
    (core_mem f x).trans ((and_iff_right xn).trans (ka _).symm)
  have even (x : w.M) (xn : (x : P) ∈ w.N) : b x ^ 2 = 1 := by
    by_contra odd
    obtain ⟨z, zn, out⟩ := SetLike.exists_of_lt hi
    obtain ⟨i, eq⟩ := (by decide : ∀ u v : Four, v ^ 2 ≠ 1 →
      ∃ i : Fin 4, u = v ^ (i : ℕ)) (a z) (b x) odd
    have fx : (f x : P) ∈ w.transportedJoin f := mem_sup_right ⟨x, ⟨x.property, xn⟩, rfl⟩
    have d : z * ((f x : P) ^ (i : ℕ))⁻¹ ∈ w.D := by
      refine ⟨(ka _).mp ?_, w.N.mul_mem zn (w.N.inv_mem (w.N.pow_mem (f x).property _))⟩
      change a z = a (f x) ^ (i : ℕ) at eq
      rw [map_mul, map_inv, map_pow, eq, mul_inv_cancel]
    exact out (((w.transportedJoin f).mul_mem_cancel_right
      ((w.transportedJoin f).inv_mem ((w.transportedJoin f).pow_mem fx (i : ℕ)))).mp
        (mem_sup_left d))
  intro x xd
  let u : w.M := ⟨x, xd.1⟩
  constructor
  · exact (mem (u ^ 2) (w.N.pow_mem xd.2 2)).mpr (by rw [map_pow, even u xd.2])
  intro g
  by_cases hx : x ∈ w.transportCore f
  · exact Escape.norm_bracket _ hx g
  have yd := (inferInstance : w.D.Normal).conj_mem x xd g
  let v : w.M := ⟨g * x * g⁻¹, yd.1⟩
  have hy : (v : P) ∉ w.transportCore f := by sorry






































-- All exterior directions in M have the same square modulo J. If an
-- involution is already in M, transfer gives one in the even coset of N.
private theorem uniform_square (c : w.Safe) (J : Subgroup P) [J.Normal]
    (central : ∀ x ∈ w.D, x ^ 2 ∈ J ∧ ∀ g : P, ⁅g,x⁆ ∈ J)
    {t : P} (tn : t ∈ w.N) (tm : t ^ 2 ∉ w.M) {x : P} (xm : x ∈ w.M) (xn : x ∉ w.N) :
    QuotientGroup.mk' J x ^ 2 = (QuotientGroup.mk' J (t ^ 2) ^ 2)⁻¹ := by
  let π := QuotientGroup.mk' J
  have ker (z : P) : π z = 1 ↔ z ∈ J := QuotientGroup.eq_one_iff _
  have sqD (z : P) (hz : z ∈ w.D) : π z ^ 2 = 1 := by
    rw [← map_pow]; exact (ker _).mpr (central _ hz).1
  have comm (g z : P) (hz : z ∈ w.D) : Commute (π g) (π z) :=
    commutatorElement_eq_one_iff_mul_comm.mp (by
      rw [← map_commutatorElement]; exact (ker _).mpr ((central _ hz).2 g))
  have commA (g : P) : Commute (π g) (π (t ^ 2)) := by
    have d := Escape.old w g t
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement, sq t, Escape.bracket_mul, map_mul, map_mul, map_mul,
      map_inv, (comm t _ d).mul_inv_cancel, ← sq, sqD _ d]
  have cancel (b : P) (hb : x * b ∈ w.D) : π x ^ 2 = (π b ^ 2)⁻¹ := by
    calc
      π x ^ 2 = π ((x * b) * b⁻¹) ^ 2 := by rw [mul_inv_cancel_right]
      _ = _ := by
        rw [map_mul, map_inv, (comm b _ hb).symm.inv_right.mul_pow, inv_pow, sqD _ hb, one_mul]
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  have even (g : P) (gm : g ∉ w.M) (g2 : g ^ 2 = 1) : g * t ^ 2 ∈ w.M := by sorry







































end O3II

/-- [CLOSED-VERIFIED] L3/leaf_O3_II_na_draft.md, Key Lemma; L3/leaf_O3_II_na_review.md. -/
theorem leaf_O3_II_na_normal_D0 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) (h : (w.transportCore f).Normal) :
    False := by
  obtain ⟨t, tn, tm⟩ := w.square_outside c.full
  obtain ⟨x, fx⟩ := f.surjective ⟨t, tn⟩
  let J := w.transportCore f
  let π := QuotientGroup.mk' J
  have ker (z : P) : π z = 1 ↔ z ∈ J := QuotientGroup.eq_one_iff _
  have central := O3II.core_central f hi h
  have nonzero : π x ^ 2 ≠ 1 := by
    intro eq
    rw [← map_pow, ← Subgroup.coe_pow] at eq
    have p := ((O3II.core_mem f (x ^ 2)).mp ((ker _).mp eq)).2
    rw [map_pow, fx, Subgroup.coe_pow] at p
    exact tm p
  have xn : (x : P) ∉ w.N := by
    intro hx
    apply nonzero
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (central _ ⟨x.property, hx⟩).1
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨k, _, kk⟩ := quotient_map w.N w.klein.some
  let b := a.comp (w.N.subtype.comp f.toMonoidHom)
  have odd (y : w.M) (yn : (y : P) ∉ w.N) : b y ^ 2 ≠ 1 := by sorry



















































namespace MiddleTransport

open Subgroup Escape
open scoped commutatorElement
set_option linter.unusedSectionVars false

variable {w : Witness P} {X Y A H G : Subgroup P} {x y z : P}

private abbrev S (w : Witness P) := w.U ⊔ w.W

private structure Data (w : Witness P) : Prop where
  c : w.Branch 2 1
  cu : ∀ x : P, Fix x w.U ↔ x ∈ w.M
  cw : ∀ x : P, Fix x w.W ↔ x ∈ w.N
  sub : S w ≤ w.SD

private theorem setup (c : w.Branch 2 1) (allP : w.HP = ⊤) : Data w := by
  have hn := (L12.restrict_kernel w c.rank).2
  rw [allP, top_inf_eq] at hn
  have mass := (L12.optimal w.N).2.trans (L12.restrict_kernel w c.rank).1.symm
  change w.N = cdH w.N at hn
  rw [← hn, O3II.elementary_bottom c allP] at mass
  have cp (X : Subgroup P) (e : Nat.card X * Nat.card (B X) = L12.mass (⊤ : Subgroup P))
      (x : P) : Fix x (B X) ↔ x ∈ X := by
    have le : X ≤ L12.cent (B X) :=
      le_centralizer_iff.mp (show B X ≤ L12.cent X from fun _ h => (mem_B.mp h).2.2)
    have eq : X = L12.cent (B X) := by sorry





























private theorem Data.sl (d : Data w) : S w ≤ L w.D :=
  fun _ h => central_L (mem_B.mp (d.sub h)).1 (mem_B.mp (d.sub h)).2.1
    (fun _ ha _ => mem_centralizer_iff.mp (mem_B.mp (d.sub h)).2.2 _ ha)

private theorem Data.sd (d : Data w) : S w ≤ w.D := d.sl.trans (Lle _)

private theorem Data.cs (d : Data w) (x : P) : Fix x (S w) ↔ x ∈ w.D := by sorry




private def Off (w : Witness P) (G : Subgroup P) :=
  w.Intermediate G ∧ ∀ x ∈ G, x ^ 2 = 1 → x ∈ w.M → x ∈ w.N

-- The parity pulled back from C₄ is trivial on D, and nontrivial on M.
private theorem two_off (c : w.Branch 2 1) (f : w.M ≃* w.N)
    (hi : w.transportedJoin f < w.N) :
    ∃ G H, Off w G ∧ Off w H ∧ ∃ b ∈ H, b ∉ G := by
  obtain ⟨k, _, hk⟩ := quotient_map w.M w.cyclic.some
  let p := (k.comp (w.N.subtype.comp f.toMonoidHom))
  have even (x : w.M) (h : (x : P) ∈ w.N) : p x ^ 2 = 1 := by
    by_contra odd
    have mem : (f x : P) ∈ w.transportedJoin f :=
      mem_sup_right ⟨x, show (x : P) ∈ w.D from ⟨x.property,h⟩,rfl⟩
    apply hi.not_ge
    intro y hy
    have move (n : ℕ) (e : k y = p x ^ n) : y ∈ w.transportedJoin f := by
      have h₁ : y * ((f x : P) ^ n)⁻¹ ∈ w.M := (hk _).mp (by
        rw [map_mul,map_inv,map_pow,e]; exact mul_inv_cancel _)
      exact ((w.transportedJoin f).mul_mem_cancel_right
        ((w.transportedJoin f).inv_mem ((w.transportedJoin f).pow_mem mem n))).mp
        (mem_sup_left (show y * ((f x : P) ^ n)⁻¹ ∈ w.D from
          ⟨h₁,w.N.mul_mem hy (w.N.inv_mem (w.N.pow_mem (f x).property _))⟩))
    obtain ⟨n, e⟩ := (by decide : ∀ i j : Four, i ^ 2 ≠ 1 → ∃ n : Fin 4, j = i ^ n.val)
      (p x) (k y) odd
    exact move _ e
  have line (x : w.M) (odd : p x ^ 2 ≠ 1) :
      ∃ G, Off w G ∧ (x : P) ∈ G := by
    obtain ⟨G,hg,xg⟩ := w.covered x
    refine ⟨G, ⟨hg, ?_⟩, xg⟩
    intro y yg y2 ym
    by_contra yn
    let u : w.M := ⟨y,ym⟩
    have e := even (u*x) (pair_line hg yg xg yn (fun h => odd (even x h)))
    rw [map_mul, mul_pow, ← map_pow p u, (sq_sub (a := u)).mpr y2, map_one, one_mul] at e
    exact odd e
  obtain ⟨t,tn,t2⟩ := w.square_outside c.full
  obtain ⟨x,hx⟩ := f.surjective ⟨t,tn⟩
  have odd : p x ^ 2 ≠ 1 := by
    change k (f x) ^ 2 ≠ 1
    rw [hx, ← map_pow]
    exact mt (hk _).mp t2
  obtain ⟨G,hg,xg⟩ := line x odd
  obtain ⟨m,hm,out⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.M ≤ G from
    fun h => hg.1.2.not_ge (c.full.ge.trans (sup_le h hg.1.1.le)))
  let u : w.M := ⟨m,hm⟩
  have ex : ∃ y : w.M, p y ^ 2 ≠ 1 ∧ (y : P) ∉ G := by sorry

















































private theorem Off.thin (h : Off w G) : Thin w G := by sorry






private theorem thinN (w : Witness P) : Thin w w.N :=
  fun A ha e x hx xd y hy yd => ⟨product_D w (fun h => xd ⟨h,ha hx⟩)
    (fun h => yd ⟨h,ha hy⟩) (e _ hx) (e _ hy),ha (A.mul_mem hx hy)⟩

private def EqualMax (w : Witness P) (X : Subgroup P) :=
  w.D ≤ X ∧ ∀ A, Best w.D A → Best X A

private theorem EqualMax.cut (e : EqualMax w X) : L X ≤ L w.D :=
  fun _ h => memL.mpr (fun A ha => memL.mp h A (e.2 A ha))

private theorem EqualMax.iso (e : EqualMax w X) (le : w.D ≤ Y) (i : X ≃* Y) :
    EqualMax w Y := by sorry





private theorem EqualMax.small (e : EqualMax w X) (ha : Best X A) (le : A ≤ w.D) :
    Best w.D A := ⟨le,ha.2.1,fun _ h => ha.2.2 _ (h.trans e.1)⟩

private theorem enlarge (d : Data w) (ha : El A) (hs : y ∈ S w)
    (hy : y ∉ A) :
    ∃ T : Subgroup P, T ≤ w.D ∧ El T ∧ Nat.card T = 2 * Nat.card ↥(A ⊓ w.D) ∧
      ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*y ∈ A ⊓ w.D := by sorry









private theorem equalMax (d : Data w) (t : Thin w X) (le : w.D ≤ X) :
    EqualMax w X := by sorry









private theorem EqualMax.no_exit (e : EqualMax w X)
    (h : ∀ A, Best X A → A ≤ w.D) : L X = L w.D :=
  le_antisymm e.cut fun _ hl =>
    memL.mpr fun A ha => memL.mp hl A (e.small ha (h A ha))

private theorem EqualMax.exit (e : EqualMax w X) (h : L X ≠ L w.D) :
    ∃ A, Best X A ∧ ∃ x ∈ A, x ∉ w.D := by sorry




private theorem EqualMax.hit (d : Data w) (e : EqualMax w G) (off : Off w G)
    (en : EqualMax w w.N) (em : EqualMax w w.M) :
    ∃ A, Best G A ∧ ∃ a ∈ A, a ∉ w.N := by
  by_contra! no
  have hg := off.1
  have cut {H : Subgroup P} (hh : w.Intermediate H) : L H ≤ L w.N := by
    have eh := e.iso (inf_le_right.trans hh.1.le) (w.overIso G H hg.1 hg.2 hh.1 hh.2).some
    obtain ⟨T,ht⟩ := exists_best w.D
    intro a ha
    apply memL.mpr
    intro A h
    exact memL.mp ha _ ⟨h.1.trans hh.1.le,h.2.1,fun K hk ek =>
      ((eh.2 T ht).2.2 K hk ek).trans (h.2.2 T (en.2 T ht).1 ht.2.1)⟩
  have rev : L w.N ≤ L G := by
    intro a ha
    apply memL.mpr
    intro A h
    exact memL.mp ha _ ⟨fun _ hx => no A h _ hx,h.2.1,
      fun K hk ek => h.2.2 K (hk.trans hg.1.le) ek⟩
  have common (H : Subgroup P) (hh : w.Intermediate H) : L H = L w.N :=
    eq_of_le_of_card_ge (cut hh) ((card_le_of_le rev).trans_eq
      (Lcard (w.overIso G H hg.1 hg.2 hh.1 hh.2).some))
  have wl : w.W ≤ L w.N := fun _ h => central_L (mem_B.mp h).1 (mem_B.mp h).2.1
    (fun _ hx _ => mem_centralizer_iff.mp (mem_B.mp h).2.2 _ hx)
  have me := em.no_exit (by
    intro A ha a aa
    refine ⟨ha.1 aa, (d.cw _).mp ?_⟩
    by_cases an : a ∈ w.N
    · exact (d.cw _).mpr an
    obtain ⟨H,hh,ah⟩ := w.covered a
    have ax : A ≤ H := by sorry














































private def Single (z x : P) (A : Subgroup P) := ∀ a ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,a⁆ = z

private theorem Single.mul (hz : z ∈ w.R) (h : Single z x A) (k : Single z y A) :
    Single z (x*y) A := by sorry











private theorem single_fix (z : P) (h : Fix x A) : Single z x A :=
  fun _ ha => Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (h _ ha).symm)

private theorem moved (h : ¬ Fix x A) : ∃ a ∈ A, ⁅x,a⁆ ≠ 1 := by sorry



private theorem replace (d : Data w) (t : Thin w X) (e : EqualMax w X)
    (ha : Best X A) (hs : y ∈ S w) (out : y ∉ A) :
    ∃ T, Best w.D T ∧ ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*y ∈ A ⊓ w.D := by sorry






private theorem action (d : Data w) (t : Thin w X) (e : EqualMax w X)
    (ha : Best X A) (hx : x ∈ A) (hs : y ∈ S w) (ne : ⁅x,y⁆ ≠ 1) :
    Single ⁅x,y⁆ x (L w.D) := by sorry














private theorem square_fix (h : OneImage x A) [A.Normal] (el : El A) : Fix (x^2) A := by
  intro a ha
  by_cases he : ⁅x,a⁆ = 1
  · exact (show Commute x a from commutatorElement_eq_one_iff_mul_comm.mp he).symm.pow_right _
  have ne : ⁅x,x*a*x⁻¹⁆ ≠ 1 := by
    intro k
    have j := commutatorElement_eq_one_iff_mul_comm.mp k
    apply he
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    simpa [mul_assoc] using congrArg (fun y => x⁻¹*y*x) j
  have eq := ((h _ ha _ (Normal.conj_mem (inferInstance : A.Normal) _ ha x)).resolve_left he).resolve_left ne
  have eq' : x * ⁅x,a⁆ * x⁻¹ = ⁅x,a⁆ := by sorry



















private structure Mixed (w : Witness P) (a : P) : Prop where
  am : a ∉ w.M
  an : a ∉ w.N
  sq : a ^ 2 = 1
  single : ∀ u ∈ w.U, ⁅a,u⁆ ≠ 1 → Single ⁅a,u⁆ a (L w.D)

private theorem mixed (d : Data w) (off : Off w G) (en : EqualMax w w.N)
    (em : EqualMax w w.M) : ∃ a ∈ G, Mixed w a := by sorry






private structure Scalar (w : Witness P) (z : P) : Prop where
  nontriv : z ≠ 1
  central : z ∈ w.R
  eu : ∀ x : P, x ^ 2 ∈ w.M → Single z x w.U
  ew : ∀ x : P, Single z x w.W

variable {a b : P}

private theorem scalar (d : Data w) (hg : w.Intermediate G) (ag : a ∈ G) (ma : Mixed w a)
    (bg : b ∉ G) (mb : Mixed w b) :
    ∃ z, Scalar w z ∧ Single z a (L w.D) ∧ Single z b (L w.D) := by
  obtain ⟨u,hu,ne⟩ := moved (mt (d.cu a).mp ma.am)
  let z := ⁅a,u⁆
  have sa := ma.single u hu ne
  have eu (x : P) (h : x^2 ∈ w.M) : Single z x w.U := by
    rcases even_part ma.am ma.sq h with m | m
    · exact single_fix _ ((d.cu _).mpr m)
    have k : Fix (a*x) w.U := (d.cu _).mpr (by
      simpa [mul_assoc] using w.normalM.conj_mem _ m a)
    intro l hl
    have e := sa l (d.sl (mem_sup_left hl))
    rw [← fix_shift k a _ hl,← mul_assoc,← sq,ma.sq,one_mul] at e
    exact e
  have sb : Single z b (L w.D) := by
    obtain ⟨v,hv,h⟩ := moved (mt (d.cu b).mp mb.am)
    rw [← (eu b (by rw [mb.sq]; exact w.M.one_mem) v hv).resolve_left h]
    exact mb.single _ hv h
  have cr : z ∈ w.R := by
    have : w.U.Normal := centerRule.inside_normal _
    have : w.W.Normal := centerRule.inside_normal _
    have zu : z ∈ w.U := norm_bracket _ hu a
    obtain ⟨v,hv,h⟩ := moved (mt (d.cw a).mp ma.an)
    have zw : z ∈ w.W := by
      have eq : ⁅a,v⁆ = z := (sa v (d.sl (mem_sup_right hv))).resolve_left h
      rw [← eq]
      exact norm_bracket _ hv a
    have cent := L12.cent_join
      (show w.U ⊓ w.W ≤ L12.cent w.M from fun _ k => (mem_B.mp k.1).2.2)
      (show w.U ⊓ w.W ≤ L12.cent w.N from fun _ k => (mem_B.mp k.2).2.2)
    rw [d.c.full] at cent
    exact mem_B.mpr ⟨mem_top _, (mem_B.mp zu).2.1, cent ⟨zu,zw⟩⟩
  have line (x : P) (hx : x ∈ G) : Single z x w.W := by sorry
















































private theorem Scalar.es (r : Scalar w z) (h : x ^ 2 ∈ w.M) : Single z x (S w) := by sorry












-- If both kernels have only internal maxima, translate every exterior
-- rank-one element of N by a. This misses a*b in the corresponding set in M.
private theorem mixed_only (d : Data w) (r : Scalar w z) (ma : Mixed w a)
    (mb : Mixed w b) (sa : Single z a (L w.D)) (sb : Single z b (L w.D))
    (ab : a*b ∉ w.N) (lm : L w.M = L w.D) (ln : L w.N = L w.D) : False := by
  let T := {x : w.M // OneImage (x : P) (L w.D)}
  let f := w.iso.some
  let F : T → P := fun t => f t.val
  have fn (t : T) : F t ∈ w.N := (f t.val).property
  have fo (t : T) : OneImage (F t) (L w.D) := by
    have h := oneMap core f t.val (by rw [core_eq,lm]; exact t.property)
    rwa [core_eq,ln] at h
  have fi : Function.Injective F :=
    fun _ _ he => Subtype.ext (f.injective (Subtype.ext he))
  have ex (t : T) : ∃ u : T, (u.val : P) = F t ∨ (u.val : P) = a * F t := by
    by_cases m : F t ∈ w.M
    · exact ⟨⟨⟨_,m⟩,fo t⟩,Or.inl rfl⟩
    have : w.U.Normal := centerRule.inside_normal _
    have ul : w.U ≤ L w.D := le_sup_left.trans d.sl
    have ev := (d.cu _).mp (square_fix ((fo t).restrict ul)
      (fun _ h => (mem_B.mp h).2.1))
    obtain ⟨y,hy,ne⟩ := moved (mt (d.cu _).mp m)
    have j := (r.eu _ ev _ hy).resolve_left ne
    have ft : Single z (F t) (L w.D) := fun l hl =>
      ((fo t) l hl y (ul hy)).imp_right (fun h => (h.resolve_left ne).trans j)
    have mem : a * F t ∈ w.M := by
      have h := (even_part ma.am ma.sq ev).resolve_left m
      simpa [mul_assoc] using w.normalM.conj_mem _ h a
    exact ⟨⟨⟨_,mem⟩,oneImage_of_two _ _ (sa.mul r.central ft)⟩,Or.inr rfl⟩
  choose g hg using ex
  have off (t : T) : a * F t ∉ w.N := fun h => ma.an ((w.N.mul_mem_cancel_right (fn t)).mp h)
  have inj : Function.Injective g := by sorry












































-- Package the centralizer squares and the rank-one labels in one rule.
private def Qual (x : P) (A : Subgroup P) :=
  OneImage x A ∧ (x ^ 2 = 1 ∨ Fix x A)

private theorem qual_map {Q : Type} [Group Q] [Finite Q] (f : P →* Q)
    (hf : Function.Injective f) : Qual (f x) (A.map f) ↔ Qual x A := by sorry













private def labelSet (P : Type) [Group P] [Finite P] : Set P :=
  {v | ∃ A, Best ⊤ A ∧ ∃ x : P, Qual x A ∧ (x^2 = v ∨ ∃ y ∈ A, ⁅x,y⁆ = v)}

private theorem label_iso {Q : Type} [Group Q] [Finite Q] (f : P ≃* Q)
    (h : x ∈ labelSet P) : f x ∈ labelSet Q := by sorry







private def labels : Rule where
  obj G _ _ := closure (labelSet G)
  transport := by
    intro G H _ _ _ _ f
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_,h,rfl⟩
      exact label_iso f h
    · exact fun h => ⟨f.symm y,label_iso f.symm h,f.apply_symm_apply y⟩

private theorem labels_le : labels.inside X ≤ Y ↔ ∀ A, Best X A → ∀ x ∈ X, Qual x A →
    x ^ 2 ∈ Y ∧ ∀ y ∈ A, ⁅x,y⁆ ∈ Y := by sorry


























private theorem labels_mono (e : EqualMax w X) : labels.inside w.D ≤ labels.inside X :=
  labels_le.mpr fun A ha _ hx q => labels_le.mp le_rfl A (e.2 A ha) _ (e.1 hx) q

private theorem flip_single (h : ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = z) (zz : z ^ 2 = 1) :
    ⁅y,x⁆ = 1 ∨ ⁅y,x⁆ = z := by sorry






private theorem lower (d : Data w) (r : Scalar w z) (e : EqualMax w X)
    (out : L X ≠ L w.D) : z ∈ labels.inside X := by sorry











private theorem max_mem (ha : Best X A) (hx : x ∈ X) (sqx : x^2 = 1) (fx : Fix x A) :
    x ∈ A := by sorry









private theorem same_comm (h : y⁻¹*b ∈ A) (f : Fix x A) :
    ⁅x,b⁆ = ⁅x,y⁆ := by sorry





private structure Cut (w : Witness P) (A T : Subgroup P) (s : P) : Prop where
  best : Best w.D T
  hs : s ∈ S w
  out : s ∉ A
  mem : ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*s ∈ A ⊓ w.D

variable {T : Subgroup P} {s : P}

private theorem Cut.reduce (c : Cut w A T s) (d : Data w) (fx : Fix x (A ⊓ S w)) :
    Single ⁅x,s⁆ x (S w) := by sorry









private theorem Cut.correct (c : Cut w A T s) (d : Data w) (r : Scalar w z)
    (ha : Best X A) (e : EqualMax w X) (fx : Fix x (A ⊓ S w)) :
    ∃ a ∈ A, x*a ∈ w.D := by
  by_cases xd : x ∈ w.D
  · exact ⟨1,A.one_mem,by rwa [mul_one]⟩
  have : w.U.Normal := centerRule.inside_normal _
  have sx := c.reduce d fx
  have ev := (d.cu _).mp (square_fix ((oneImage_of_two _ _ sx).restrict
    (show w.U ≤ S w from le_sup_left)) (fun _ h => (mem_B.mp h).2.1))
  have ne : ⁅x,s⁆ ≠ 1 := by
    intro h
    exact xd ((d.cs _).mp (fun _ hl => (commutatorElement_eq_one_iff_mul_comm.mp
      ((sx _ hl).elim id (fun k => k.trans h))).symm))
  have ex : ∃ a ∈ A, ⁅a,s⁆ ≠ 1 := by
    by_contra! no
    exact c.out (max_mem ha (e.1 (d.sd c.hs)) (Lel _ _ (d.sl c.hs))
      (fun _ h => commutatorElement_eq_one_iff_mul_comm.mp (no _ h)))
  obtain ⟨a,aa,na⟩ := ex
  have az := (r.es (x := a) (by rw [ha.2.1 _ aa]; exact w.M.one_mem) _ c.hs).resolve_left na
  have xz := (r.es ev _ c.hs).resolve_left ne
  have fix : Fix (x*a) (A ⊓ S w) := fx.mul (fun _ h => ha.2.1.comm h.1 aa)
  have one : ⁅x*a,s⁆ = 1 := by sorry


























private theorem Cut.restrict (c : Cut w A T s) (d : Data w) (ha : Best X A)
    (aa : a ∈ A) (m : x*a ∈ w.D) (y : P) (hy : y ∈ T) :
    ∃ b ∈ A ⊓ w.D, ⁅x*a,y⁆ = ⁅x,b⁆ := by sorry











private theorem Cut.rule (c : Cut w A T s) (d : Data w) (ha : Best X A)
    (aa : a ∈ A) (m : x*a ∈ w.D) (o : OneImage x A)
    (h : (x*a)^2 = 1 ∨ Fix x (A ⊓ w.D)) :
    (x*a)^2 ∈ labels.inside w.D ∧ ∀ b ∈ A ⊓ w.D, ⁅x,b⁆ ∈ labels.inside w.D := by
  have q : Qual (x*a) T := by sorry




















private theorem commute_diff (ab : Commute a b) (h : ⁅x,a⁆ = ⁅x,b⁆) : Commute x (a*b⁻¹) := by
  have e : a*x⁻¹*a⁻¹ = b*x⁻¹*b⁻¹ := by
    simpa [commutatorElement_def,mul_assoc] using congrArg (x⁻¹ * ·) h
  have j : Commute x⁻¹ (b⁻¹*a) := by sorry








private theorem via_image (o : OneImage x A) (ha : a ∈ A) (ne : ⁅x,a⁆ ≠ 1)
    (mem : ⁅x,a⁆ ∈ Y) : ∀ y ∈ A, ⁅x,y⁆ ∈ Y := by sorry







private theorem Cut.involution (c : Cut w A T s) (d : Data w) (r : Scalar w z)
    (ha : Best X A) (aa : a ∈ A) (m : x*a ∈ w.D) (o : OneImage x A)
    (x2 : x^2 = 1) (sub : labels.inside w.D ≤ Y) (zy : z ∈ Y) :
    ∀ y ∈ A, ⁅x,y⁆ ∈ Y := by
  have inv (t : P) (ht : t ∈ A) : t⁻¹ = t := inv_eq_of_mul_eq_one_right
    (by rw [← sq]; exact ha.2.1 _ ht)
  by_cases fx : Fix x (A ⊓ w.D)
  · have k := c.rule d ha aa m o (Or.inr fx)
    by_cases ne : ⁅x,a⁆ = 1
    · have sqt : (x*a)^2 = 1 := by
        rw [(show Commute x a from commutatorElement_eq_one_iff_mul_comm.mp ne).mul_pow,
          x2,ha.2.1 _ aa,mul_one]
      have h : x*a ∈ T := by
        apply max_mem c.best m sqt
        intro y hy
        obtain ⟨b,hb,e⟩ := c.restrict d ha aa m y hy
        exact (commutatorElement_eq_one_iff_mul_comm.mp
          (e.trans (commutatorElement_eq_one_iff_mul_comm.mpr (fx _ hb).symm))).symm
      intro y hy
      have eq := fix_shift (show Fix a A from fun _ l => ha.2.1.comm l aa) x y hy
      rw [← eq]
      rcases (c.mem _).mp h with h | h
      · rw [commutatorElement_eq_one_iff_mul_comm.mpr (ha.2.1.comm h.1 hy)]
        exact Y.one_mem
      have k' : ⁅y,x*a⁆ = ⁅y,s⁆ := by
        have t : s⁻¹*(x*a) ∈ A := by
          rw [inv_eq_of_mul_eq_one_right (show s*s = 1 by rw [← sq]; exact Lel _ _ (d.sl c.hs)),
            (d.cs _).mpr m _ c.hs]
          exact h.1
        exact same_comm t (fun _ l => ha.2.1.comm l hy)
      have one := r.es (x := y) (by rw [ha.2.1 _ hy]; exact w.M.one_mem) _ c.hs
      rw [← k'] at one
      exact (flip_single one (mem_B.mp r.central).2.1).elim
        (fun e => e.symm ▸ Y.one_mem) (fun e => e.symm ▸ zy)
    apply via_image o aa ne
    rw [commutatorElement_def, inv_eq_of_mul_eq_one_right (show x*x = 1 by rw [← sq,x2]),
      inv a aa, mul_assoc (x*a), ← sq]
    exact sub k.1
  obtain ⟨b,hb,nb⟩ := moved fx
  apply via_image o hb.1 nb
  by_cases ne : ⁅x,a⁆ = 1
  · have sqt : (x*a)^2 = 1 := by sorry



















































private theorem upper (d : Data w) (r : Scalar w z) (t : Thin w X) (e : EqualMax w X)
    (sub : labels.inside w.D ≤ Y) (zy : z ∈ Y) : labels.inside X ≤ Y := by sorry























private theorem close (d : Data w) (f : w.M ≃* w.N) (hi : w.transportedJoin f < w.N) :
    False := by
  obtain ⟨G,H,hg,hh,l,lh,lg⟩ := two_off d.c f hi
  have en := equalMax d (thinN w) inf_le_right
  have em := en.iso inf_le_left f.symm
  have eg := equalMax d hg.thin (inf_le_right.trans hg.1.1.le)
  obtain ⟨a,ag,ma⟩ := mixed d hg en em
  obtain ⟨b,bh,mb⟩ := mixed d hh en em
  have bg : b ∉ G := by
    intro bg
    have n := pair_line hh.1 lh bh (fun h => lg (hg.1.1.le h)) mb.an
    exact lg ((G.mul_mem_cancel_right bg).mp (hg.1.1.le n))
  obtain ⟨z,r,sa,sb⟩ := scalar d hg.1 ag ma bg mb
  have lm : L w.M ≠ L w.D := by
    intro lm
    have ln := eq_of_le_of_card_ge en.cut ((congrArg (fun X : Subgroup P => Nat.card X)
      lm.symm).trans (Lcard f)).le
    exact mixed_only d r ma mb sa sb (fun h =>
      bg ((G.mul_mem_cancel_left ag).mp (hg.1.1.le h))) lm ln
  have zm := lower d r em lm
  have inc := upper d r (thinN w) en (labels_mono em) zm
  have eq := eq_of_le_of_card_ge inc (labels.card_inside f).le
  have zn := eq.ge zm
  have sub (X : Subgroup P) (hx : w.Intermediate X) :
      labels.inside w.N ≤ labels.inside X := by sorry






































end MiddleTransport

/-- [CLOSED-VERIFIED] L3/leaf_O3_I_na_draft.md §§1–5 and L3/leaf_O3_I_na_review.md §4:
the local induction does not assume full transport. -/
theorem leaf_O3_II_na_non_normal_D0 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) (h : ¬ (w.transportCore f).Normal) :
    False := by sorry





/-- [CLOSED-VERIFIED] L3/leaf_O3_II_na_review.md and L3/leaf_O3_I_na_review.md. -/
theorem leaf_O3_II_na (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) : False := by sorry






/-- O3 assembly, retaining the original branch statement. -/
theorem leaf_O3 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) : False := by sorry








namespace N12

open CD

omit [Finite P] in
private theorem index_card {A X : Subgroup P} (h : A ≤ X) :
    A.relIndex X * Nat.card A = Nat.card X := by sorry




omit [Finite P] in
private theorem index_card_inf (A X : Subgroup P) :
    A.relIndex X * Nat.card ↥(A ⊓ X) = Nat.card X := by sorry




private theorem card_sup_inf (A C : Subgroup P) :
    Nat.card A * Nat.card C ≤ Nat.card ↥(A ⊔ C) * Nat.card ↥(A ⊓ C) := by sorry








private theorem weight_sup_inf (A C : Subgroup P) :
    weight A * weight C ≤ weight (A ⊔ C) * weight (A ⊓ C) := by
  let Z (T : Subgroup P) := Subgroup.centralizer (T : Set P)
  have hi : Z A ⊓ Z C ≤ Z (A ⊔ C) := by
    apply Subgroup.le_centralizer_iff.mpr
    exact sup_le (Subgroup.le_centralizer_iff.mp inf_le_left)
      (Subgroup.le_centralizer_iff.mp inf_le_right)
  have hs : Z A ⊔ Z C ≤ Z (A ⊓ C) :=
    sup_le (Subgroup.centralizer_le (show A ⊓ C ≤ A from inf_le_left))
      (Subgroup.centralizer_le (show A ⊓ C ≤ C from inf_le_right))
  have hc : Nat.card (Z A) * Nat.card (Z C) ≤ Nat.card (Z (A ⊔ C)) * Nat.card (Z (A ⊓ C)) := by sorry

















-- A largest-order maximizer contains every maximizer, by joining the two.
private theorem greatest_max (G : Type) [Group G] [Finite G] :
    MaximalWeight (greatest G) := by
  obtain ⟨Y, hY⟩ := Finite.exists_max (weight (P := G))
  let _ : Nonempty {A : Subgroup G // MaximalWeight A} := ⟨⟨Y, hY⟩⟩
  obtain ⟨⟨A, hA⟩, h⟩ := Finite.exists_max fun X : {A : Subgroup G // MaximalWeight A} =>
    Nat.card X.val
  suffices greatest G = A by rwa [this]
  refine le_antisymm (iSup_le fun C => iSup_le fun hC => ?_)
    (le_iSup_of_le A (le_iSup_of_le hA le_rfl))
  have hsup : MaximalWeight (A ⊔ C) := by sorry

















private theorem commute_HK (X : Subgroup P) :
    cdK X ≤ Subgroup.centralizer (cdH X : Set P) := by sorry







private theorem pair_bound {A C X : Subgroup P} (ha : A ≤ X) (hc : C ≤ X)
    (comm : C ≤ Subgroup.centralizer (A : Set P)) :
    Nat.card A * Nat.card C ≤ Nat.card (cdH X) * Nat.card (cdK X) ∧
    (Nat.card (cdH X) * Nat.card (cdK X) ≤ Nat.card A * Nat.card C → A ≤ cdH X) := by
  have cent : C.subgroupOf X ≤ Subgroup.centralizer (A.subgroupOf X : Set X) := by
    intro b hb
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha'
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (comm hb) _ ha')
  have le : Nat.card A * Nat.card C ≤ weight (A.subgroupOf X) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe ha).toEquiv,
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hc).toEquiv]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le cent)
  have eq : Nat.card (cdH X) * Nat.card (cdK X) = weight (greatest X) := by sorry

























private theorem replacement (w : Witness P) {G : Subgroup P} (hg : w.Intermediate G)
    (move : ¬ w.W ≤ Subgroup.centralizer (G : Set P)) :
    Nat.card (cdH G) * Nat.card (cdK G) ≤ Nat.card w.HN * Nat.card (cdK w.N) ∧
    Nat.card (cdH G) ≤ 2 * Nat.card w.HN := by
  let F (A : Subgroup P) := (w.N ⊓ A) ⊔ w.W
  have sub (A) : F A ≤ w.N := sup_le inf_le_left (centerRule.inside_le _)
  have central : w.W ≤ Subgroup.centralizer (w.N : Set P) :=
    fun _ hz => (mem_B.mp hz).2.2
  have comm : F (cdK G) ≤ Subgroup.centralizer (F (cdH G) : Set P) := by
    refine sup_le (Subgroup.le_centralizer_iff.mpr ?_) (central.trans (Subgroup.centralizer_le (sub _)))
    apply sup_le
    · exact inf_le_right.trans ((Subgroup.le_centralizer_iff.mp (commute_HK G)).trans
        (Subgroup.centralizer_le (show w.N ⊓ cdK G ≤ cdK G from inf_le_right)))
    · exact central.trans (Subgroup.centralizer_le (show w.N ⊓ cdK G ≤ w.N from inf_le_left))
  -- Each loss from intersecting one side is paid for by adjoining W to the other.
  have cost {A C : Subgroup P} (ha : A ≤ G) (hc : C ≤ Subgroup.centralizer (A : Set P)) :
      w.N.relIndex A ≤ (w.N ⊓ C).relIndex (F C) := by
    by_cases hn : A ≤ w.N
    · rw [Subgroup.relIndex_eq_one.mpr hn]
      exact Nat.one_le_iff_ne_zero.mpr (rel_ne_zero _ _)
    have eq : w.N ⊔ A = G := by
      have hi := sup_le hg.1.le ha
      have lo : w.N < w.N ⊔ A := ⟨le_sup_left, fun h => hn (le_sup_right.trans h)⟩
      have i := (w.index_line (G := w.N ⊔ A) ⟨lo, hi.trans_lt hg.2⟩).2
      have p := Subgroup.relIndex_mul_index hi
      rw [i, (w.index_line hg).2] at p
      exact le_antisymm hi (Subgroup.relIndex_eq_one.mp (by omega))
    have ne : (w.N ⊓ C).relIndex (F C) ≠ 1 := by
      intro h
      have wc : w.W ≤ C := le_sup_right.trans ((Subgroup.relIndex_eq_one.mp h).trans inf_le_right)
      apply move
      rw [← eq]
      exact Subgroup.le_centralizer_iff.mpr (sup_le (Subgroup.le_centralizer_iff.mp central)
        (Subgroup.le_centralizer_iff.mp (wc.trans hc)))
    have nz := rel_ne_zero (w.N ⊓ C) (F C)
    have i := Subgroup.relIndex_le_of_le_right ha (rel_ne_zero w.N G)
    rw [(w.index_line hg).1] at i
    omega
  have gain : Nat.card (cdH G) * Nat.card (cdK G) ≤
      Nat.card (F (cdH G)) * Nat.card (F (cdK G)) := by sorry






















































end N12

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.7, replacement in each overgroup. -/
theorem split_N12 (w : Witness P) (c : w.Branch 1 1) : w.b = 1 ∨ w.b = 2 := by
  have moves : ∃ G, w.Intermediate G ∧ ¬ w.W ≤ Subgroup.centralizer (G : Set P) := by
    by_contra! h
    have hd : w.d ≤ 0 := by
      apply w.lineMax_le
      intro G hg
      have he : (w.fixed G).relIndex w.W = 1 :=
        Subgroup.relIndex_eq_one.mpr (le_inf le_rfl (h G hg))
      rw [he, Nat.log_one_right]
    exact (by omega : ¬ (1 : ℕ) ≤ 0) (c.rank.2 ▸ hd)
  obtain ⟨G, hg, move⟩ := moves
  obtain ⟨bound, size⟩ := N12.replacement w hg move
  have upper : w.b ≤ 2 := by
    apply w.lineMax_le
    intro H hh
    obtain ⟨e⟩ := w.overIso H G hh.1 hh.2 hg.1 hg.2
    have inc : w.HN ≤ cdH H := by sorry




























theorem split_N13 (w : Witness P) (c : w.Branch 1 1) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

private theorem L13_max_le {X : Subgroup P} {A : Subgroup X} (ha : CD.MaximalWeight A) :
    A.map X.subtype ≤ cdH X := by sorry





-- Both members of a maximizing pair lie in the greatest subgroup.
-- If it lies in Y, we can realize the same pair inside Y.
private theorem L13_transfer {X Y : Subgroup P} (h : cdH X ≤ Y)
    {A : Subgroup X} (ha : CD.MaximalWeight A) :
    ∃ A' : Subgroup Y, A'.map Y.subtype = A.map X.subtype ∧ CD.weight A ≤ CD.weight A' := by
  let C := Subgroup.centralizer (A : Set X)
  have hc : CD.MaximalWeight C := by
    have hd : A ≤ Subgroup.centralizer (C : Set X) := by
      intro a ha'
      exact Subgroup.mem_centralizer_iff.mpr fun c hc' =>
        (Subgroup.mem_centralizer_iff.mp hc' a ha').symm
    intro T
    apply (ha T).trans
    change Nat.card A * Nat.card C ≤ Nat.card C * _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hd)
  let A' := (A.map X.subtype).subgroupOf Y
  have he : A'.map Y.subtype = A.map X.subtype := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hy
      exact ⟨⟨a, h (L13_max_le ha hy)⟩, hy, rfl⟩
  have hle : C.map X.subtype ≤ (Subgroup.centralizer (A' : Set Y)).map Y.subtype := by sorry






































/-- [CLOSED-VERIFIED] c4/test1/report.md H2.2, ambient CD equality. -/
theorem leaf_L13 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (line : w.Intermediate (w.HM ⊔ w.N)) : False := by
  classical
  let G := w.HM ⊔ w.N
  have hi : w.HN.relIndex (cdH G) ≤ 1 :=
    (w.le_lineMax (fun T => w.HN.relIndex (cdH T)) line).trans hb.le
  have hg : cdH G ≤ w.N := by
    have hn := rel_ne_zero w.HN (cdH G)
    exact (Subgroup.relIndex_eq_one.mp (show w.HN.relIndex (cdH G) = 1 by omega)).trans
      (CD.topRule.inside_le w.N)
  have hm : w.HM ≤ w.N := by
    change (CD.greatest w.M).map w.M.subtype ≤ w.N
    unfold CD.greatest
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro A
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro ha
    obtain ⟨A', he, hle⟩ := L13_transfer (Y := G) (X := w.M) le_sup_left ha
    have ha' : CD.MaximalWeight A' := by sorry


































theorem split_N14 (w : Witness P) (c : w.Branch 1 1) : w.s = 1 ∨ 2 ≤ w.s := by sorry




/-! ### O4: weight and index split (L2/leaf_O4_draft.md, equations (1)–(2)
and "Exhaustive residual split"). Here j is `w.imageN`; a is not `w.q`. -/

namespace O4

variable (w : Witness P)

def measure (X : Subgroup P) := sSup (Set.range (fun A : Subgroup X => CD.weight A))
def equalWeight := measure (⊤ : Subgroup P) = measure w.D
def strictWeight := measure (⊤ : Subgroup P) = 4 * measure w.D
def e := w.HM.relIndex w.M
def a := (w.HM ⊓ w.HN).relIndex (w.HM ⊓ w.D)
def I := cdK w.M ⊓ cdK w.N

def fixedRestriction : Prop :=
  cdK w.N ⊓ Subgroup.centralizer (↑(w.HM ⊓ w.D) : Set P) = I w ⊔ w.W ∧
  cdK w.M ⊓ Subgroup.centralizer (↑(w.HN ⊓ w.D) : Set P) =
    (if w.imageN = 2 then I w else I w ⊔ w.U)

def centerD := w.D ⊓ Subgroup.centralizer (w.D : Set P)

def equalSmall : Prop := equalWeight w ∧ e w ≤ 2
def equalMixedTwo : Prop := equalWeight w ∧ w.imageN = 4 ∧ a w = 2
def strictTwo : Prop := strictWeight w ∧ e w = 2
def strictMixedSmall : Prop := strictWeight w ∧ w.imageN = 4 ∧ a w < 4
def strictFour : Prop :=
  strictWeight w ∧ e w = 4 ∧
    ((w.imageN = 2 ∧ (a w = 1 ∨ a w = 2)) ∨ (w.imageN = 4 ∧ a w = 4))

def equalEven : Prop :=
  equalWeight w ∧ 4 ≤ e w ∧ w.imageN = 2 ∧ 1 ≤ a w ∧ (1 < a w → fixedRestriction w)
def equalMixed : Prop :=
  equalWeight w ∧ 4 ≤ e w ∧ w.imageN = 4 ∧ 4 ≤ a w ∧ fixedRestriction w
def strictEven : Prop :=
  strictWeight w ∧ 8 ≤ e w ∧ w.imageN = 2 ∧ 1 ≤ a w ∧ 2 * a w ≤ e w ∧
    (2 * a w = e w → I w = w.U ∧ centerD w = w.U ⊔ w.W)
def strictMixed : Prop :=
  strictWeight w ∧ 8 ≤ e w ∧ w.imageN = 4 ∧ 4 ≤ a w ∧ a w ≤ e w ∧
    (a w = e w → 4 ≤ (I w).relIndex (cdK w.M ⊓ w.HN) ∧ I w = w.R ∧ centerD w = w.U ⊔ w.W)

open Subgroup L10
open scoped commutatorElement
variable {w : Witness P} {X Y A T V E : Subgroup P}

private abbrev cent (A : Subgroup P) := centralizer (A : Set P)
private abbrev mass (X : Subgroup P) := Stationary.val X
private abbrev F (w : Witness P) := w.HM ⊓ w.D
private abbrev L (w : Witness P) := w.HN ⊓ w.D
private abbrev X₀ (w : Witness P) := w.HM ⊓ w.HN

private theorem meas (X : Subgroup P) : measure X = mass X := by sorry





private theorem best (X : Subgroup P) : Opt X (mass X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, Stationary.kcomm _⟩, rfl⟩

private theorem bound (X : Subgroup P) : Bound X (mass X) :=
  fun _ _ p => (Stationary.pair p.left p.right p.cent).1

private theorem mono (l : X ≤ Y) : mass X ≤ mass Y :=
  bound Y ((best X).enlarge l).toPair

private theorem upper (o : Opt X (mass X) A T) : A ≤ cdH X :=
  ((Stationary.pair o.left o.right o.cent).2 o.eq.ge).1

private theorem fullCent (o : Opt X (mass X) A T) (l : V ≤ X) (h : V ≤ cent T) :
    V ≤ A := by sorry






private theorem lower (o : Opt X (mass X) A T) : cdK X ≤ A :=
  fullCent o (best X).right ((best X).cent.trans (centralizer_le (upper o.flip)))

private theorem mIso (w : Witness P) : mass w.M = mass w.N :=
  congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some) (CD.bottomRule.card_inside w.iso.some)

private theorem powIdx (w : Witness P) (X Y : Subgroup P) :
    ∃ n : ℕ, X.relIndex Y = 2 ^ n :=
  (w.two.to_subgroup Y).index (X.subgroupOf Y)

private theorem gap (w : Witness P) (h : Nat.card A * Nat.card T < mass X) :
    2 * (Nat.card A * Nat.card T) ≤ mass X := by
  have pow (Y Z : Subgroup P) : ∃ n : ℕ, Nat.card Y * Nat.card Z = 2 ^ n := by sorry













private theorem combine_le (A T V E : Subgroup P) :
    (Nat.card A * Nat.card T) * (Nat.card V * Nat.card E) ≤
    (Nat.card ↥(A ⊔ V) * Nat.card ↥(T ⊓ E)) *
    (Nat.card ↥(T ⊔ E) * Nat.card ↥(A ⊓ V)) := by sorry






private theorem lineTop (hb : w.b = 1) (hg : w.Intermediate X) : cdH X ≤ w.HN := by sorry





private theorem lineLoss (c : w.Branch 1 1) (hb : w.b = 1)
    (hg : w.Intermediate X) (p : Pair X A T) (out : ¬ A ≤ w.N) :
    2 * (Nat.card A * Nat.card T) ≤ mass w.N := by sorry







-- First bound commuting pairs with a coordinate in N, then combine with (J,C).
private theorem oneSide (c : w.Branch 1 1) (hb : w.b = 1)
    (p : Pair ⊤ A T) (inN : T ≤ w.N) :
    Nat.card A * Nat.card T ≤ mass w.N ∧
      (mass w.N ≤ Nat.card A * Nat.card T → A ≤ w.N ∨ A ⊔ w.N = ⊤) := by
  by_cases sub : A ≤ w.N
  · exact ⟨bound _ ⟨sub, inN, p.cent⟩, fun _ => Or.inl sub⟩
  by_cases gen : A ⊔ w.N = ⊤
  · obtain ⟨G, hg, _⟩ := w.covered 1
    have out : ¬ A ⊓ G ≤ w.N := by sorry




























private theorem ambient (c : w.Branch 1 1) (hb : w.b = 1) :
    mass (⊤ : Subgroup P) = mass w.N := by sorry









private theorem projection (c : w.Branch 1 1) (hb : w.b = 1)
    (p : Opt ⊤ (mass w.N) A T) : A ≤ w.N ∨ A ⊔ w.N = ⊤ := by sorry








private theorem inM (w : Witness P) : Opt ⊤ (mass w.N) w.HM (cdK w.M) :=
  ⟨((best w.M).enlarge le_top).toPair, mIso w⟩

private theorem inN (w : Witness P) : Opt ⊤ (mass w.N) w.HN (cdK w.N) :=
  (best w.N).enlarge le_top

private theorem extBound (c : w.Branch 1 1) (hb : w.b = 1) : Bound (⊤ : Subgroup P) (mass w.N) := by sorry



private theorem meetOpt (c : w.Branch 1 1) (hb : w.b = 1) :
    Opt ⊤ (mass w.N) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
  ((inM w).flip.join (inN w).flip (extBound c hb)).flip

private theorem joinOpt (c : w.Branch 1 1) (hb : w.b = 1) :
    Opt ⊤ (mass w.N) (w.HM ⊔ w.HN) (I w) :=
  (inM w).join (inN w) (extBound c hb)

private theorem idx4 (plane : A ⊔ w.N = ⊤) (h : A ≤ w.M) : w.D.relIndex A = 4 := by sorry



private theorem iN (c : w.Branch 1 1) : w.D.relIndex w.N = 4 := by sorry


private theorem projN (w : Witness P) : w.D.relIndex w.HN = w.imageN := by sorry


private theorem xD (w : Witness P) : X₀ w ≤ w.D :=
  inf_le_inf (best w.M).left (best w.N).left

private theorem q4 (plane : w.HM ⊔ w.N = ⊤) : (X₀ w).relIndex w.HM = 4 * a w := by sorry




private theorem q4N (plane : w.HM ⊔ w.N = ⊤) : (X₀ w).relIndex w.HN = 4 * a w := by sorry






private theorem qB (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤) :
    (I w).relIndex (cdK w.M) = 4 * a w := by
  have : w.HM.Normal := CD.topRule.inside_normal _
  have h : w.HM.relIndex (w.HM ⊔ w.HN) = 4 * a w := by sorry












private theorem qC (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤) :
    (I w).relIndex (cdK w.N) = 4 * a w := by sorry







private theorem images (c : w.Branch 1 1) : w.imageN = 2 ∨ w.imageN = 4 := by sorry










private theorem sat (c : w.Branch 1 1) (plane : w.HM ⊔ w.N = ⊤) :
    4 * a w ≤ e w * w.imageN ∧
    (4 * a w = e w * w.imageN → w.M ≤ w.HM ⊔ w.HN) := by
  have : w.HM.Normal := CD.topRule.inside_normal _
  let Y := w.HM ⊔ w.HN
  have h : w.HM.relIndex Y = 4 * a w := by
    rw [← q4N plane, inf_relIndex_right, relIndex_sup_left]
  have k : w.M.relIndex Y = w.imageN := by sorry






















private theorem movedW (c : w.Branch 1 1) (out : ¬ A ≤ w.N) : ¬ w.W ≤ cent A := by sorry






private theorem twice (h : ¬ T ≤ A) : 2 * Nat.card A ≤ Nat.card ↥(A ⊔ T) := by sorry





private theorem cdCut (h : Pair X A T) (k : V ≤ Y) (z : V ≤ cent Y) :
    Pair Y ((A ⊓ Y) ⊔ V) ((T ⊓ Y) ⊔ V) :=
  ⟨sup_le inf_le_right k, sup_le inf_le_right k,
    sup_le (L12.cent_join (inf_le_left.trans (h.cent.trans (centralizer_le inf_le_left)))
      (inf_le_right.trans (le_centralizer_iff.mp z)))
      (z.trans (centralizer_le (sup_le inf_le_right k)))⟩

private theorem equalIf (c : w.Branch 1 1) (hb : w.b = 1)
    (h : cdK w.M ≤ w.D ∨ cdK w.N ≤ w.D) : mass w.N = mass w.D := by
  have p := meetOpt c hb
  have both : cdK w.M ⊔ cdK w.N ≤ w.D := by sorry













-- If B escapes, neither output of the join/meet inequality with D
-- can optimize in M: each has one coordinate contained in D.
private theorem strictRatio (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (ne : mass w.N ≠ mass w.D) :
    mass w.N = 4 * mass w.D ∧ cdK w.M ⊔ w.N = ⊤ ∧ 1 < e w := by
  have out : ¬ cdK w.M ≤ w.N := fun h => ne (equalIf c hb
    (Or.inl (le_inf (best w.M).right h)))
  have gen := (projection c hb (inM w).flip).resolve_left out
  have miss : ¬ w.W ≤ w.HM := fun l => movedW c out (l.trans (best w.M).flip.cent)
  have missB : ¬ w.W ≤ cdK w.M := fun l => miss (l.trans (Stationary.val_pair _))
  have nz := rel_ne_zero w.HM w.M
  have en : e w ≠ 1 := fun h => miss ((c.safe.trans inf_le_left).trans (relIndex_eq_one.mp h))
  refine ⟨?_, gen, by unfold e at *; omega⟩
  rw [← mIso]
  have h := best w.M
  have d := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  apply le_antisymm
  · have p := cdCut h.toPair c.safe (show w.W ≤ cent w.D from fun _ hz =>
      centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2)
    have a1 := twice (show ¬ w.W ≤ w.HM ⊓ w.D from fun l => miss (l.trans inf_le_left))
    have a2 := twice (show ¬ w.W ≤ cdK w.M ⊓ w.D from fun l => missB (l.trans inf_le_left))
    have b := (Nat.mul_le_mul a1 a2).trans (bound _ p)
    rw [← h.eq, ← card_cut w.D (cdH w.M), ← card_cut w.D (cdK w.M),
      idx4 plane h.left, idx4 gen h.right]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left 4 b)
  · have loss {A T : Subgroup P} (p : Pair w.M A T) (l : T ≤ w.D) :
        2 * (Nat.card A * Nat.card T) ≤ mass w.M := by sorry



































private theorem movedU (c : w.Branch 1 1) : ¬ w.U ≤ cent w.N := by
  intro h
  have l : w.U ≤ w.N := by sorry










private theorem ud (c : w.Branch 1 1) : w.U ≤ w.D := by sorry






private theorem cyclicN (c : w.Branch 1 1) (j : w.imageN = 4) : w.HN ⊔ w.D = w.N := by sorry






private theorem uOut (c : w.Branch 1 1) (j : w.imageN = 4) : ¬ w.U ≤ cdK w.N := by sorry






private theorem globalCent (c : w.Branch 1 1) (hb : w.b = 1) :
    cent ⊤ ≤ I w := by sorry







private theorem rLe (c : w.Branch 1 1) (hb : w.b = 1) : w.R ≤ w.U ∧ w.R ≤ w.W := by sorry







private theorem rIdx (c : w.Branch 1 1) (hb : w.b = 1) : w.R.relIndex w.U = 2 := by sorry









private theorem conjU (c : w.Branch 1 1) (hb : w.b = 1) (x : P) {u : P} (hu : u ∈ w.U) :
    ⁅x,u⁆ ∈ w.R := by
  have n := centerRule.inside_normal w.M
  by_cases hr : u ∈ w.R
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_B.mp hr).2.2 x (mem_top _))]
    exact w.R.one_mem
  have g := n.conj_mem u hu x
  have out : x * u * x⁻¹ ∉ w.R := by sorry
















private theorem evenCost (c : w.Branch 1 1) (hb : w.b = 1) :
    (cent w.U).relIndex w.N ≤ 2 := by
  have le : w.D ≤ w.N ⊓ cent w.U := le_inf inf_le_right
    (le_centralizer_iff.mpr fun _ hu => centralizer_le
      (show w.D ≤ w.M from inf_le_left) (mem_B.mp hu).2.2)
  obtain ⟨t, ht, ho⟩ := w.square_outside c.full
  have h2 : t ^ 2 ∈ cent w.U := by
    apply mem_centralizer_iff.mpr
    intro u hu
    have z := mem_B.mp (conjU c hb t hu)
    have comm := mem_centralizer_iff.mp z.2.2 t (mem_top _)
    have h : t ^ 2 * u * (t ^ 2)⁻¹ = ⁅t,u⁆ ^ 2 * u := by sorry

























private theorem evenK (c : w.Branch 1 1) (hb : w.b = 1) :
    cdK w.N ≤ cent w.U := by
  by_contra out
  let Y := w.N ⊓ cent w.U
  have uy : w.U ≤ Y := le_inf ((ud c).trans inf_le_right)
    (fun _ hu => centralizer_le (centerRule.inside_le _) (mem_B.mp hu).2.2)
  have p := cdCut (best w.N).toPair uy (le_centralizer_iff.mp
    (show Y ≤ cent w.U from inf_le_right))
  have g {A : Subgroup P} (h : A ≤ w.N) (l : A ≤ w.HN) :
      Nat.card A ≤ Nat.card ↥((A ⊓ Y) ⊔ w.U) := by sorry






















private theorem equalData (c : w.Branch 1 1) (hb : w.b = 1) (eq : mass w.N = mass w.D) :
    cdK w.M ≤ cdK w.D ∧ cdK w.N ≤ cdK w.D ∧ w.HD = X₀ w ∧
      cdK w.D = cdK w.M ⊔ cdK w.N := by sorry













private theorem lossFix (w : Witness P) (eq : mass X = mass w.D)
    (k : cdK X ≤ w.D) (l : A ≤ w.D) (h : A ≤ cdH X) (out : ¬ A ≤ w.HD)
    (z : T ≤ w.D) (comm : T ≤ cent A) :
    2 * (cdK X).relIndex T ≤ A.relIndex (cdH X) := by sorry
















private theorem fixed (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (eq : mass w.N = mass w.D) (ha : 1 < a w) : fixedRestriction w := by
  obtain ⟨b, k, x, _⟩ := equalData c hb eq
  have fd : ¬ F w ≤ w.HD := fun l =>
    ha.ne' (relIndex_eq_one.mpr (l.trans x.le))
  have ld : ¬ L w ≤ w.HD := by
    intro l
    have le := relIndex_le_of_le_left (l.trans x.le) (rel_ne_zero _ w.HN)
    rw [q4N plane, inf_relIndex_left, projN] at le
    rcases images c with j|j <;> omega
  have i : I w ≤ cent (F w) := inf_le_left.trans ((best w.M).cent.trans (centralizer_le inf_le_left))
  have i' : I w ≤ cent (L w) := inf_le_right.trans ((best w.N).cent.trans (centralizer_le inf_le_left))
  have cap {A V : Subgroup P} (av : A ≤ V) (l : I w ≤ A)
      (lo : 2 * Nat.card (I w) ≤ Nat.card A) (hi : (I w).relIndex V ≤ 2) : V = A := by
    symm
    apply eq_of_le_of_card_ge av
    rw [← N12.index_card (l.trans av)]
    exact (Nat.mul_le_mul_right _ hi).trans lo
  constructor
  · let Y := cdK w.N ⊓ cent (F w)
    have l : I w ⊔ w.W ≤ Y := sup_le (le_inf inf_le_right i)
      (le_inf (Stationary.centerK _) (fun _ h => centralizer_le
        (show F w ≤ w.N from inf_le_right.trans inf_le_right) (mem_B.mp h).2.2))
    have hi := lossFix w ((mIso w).trans eq) (b.trans (best w.D).right)
      (show F w ≤ w.D from inf_le_right) inf_le_left fd
      (show Y ≤ w.D from inf_le_left.trans (k.trans (best w.D).right)) inf_le_right
    rw [inf_relIndex_left, idx4 plane (best w.M).left] at hi
    have ho : ¬ w.W ≤ I w := fun s => movedW c
      (A := w.HM) (fun h => c.moving (le_inf (best w.M).left h))
      ((s.trans inf_le_left).trans (best w.M).cent)
    apply cap l le_sup_left (twice ho)
    rw [I, rel_inf_of_le (show Y ≤ cdK w.N from inf_le_left)]
    omega
  · let Y := cdK w.M ⊓ cent (L w)
    have il : I w ≤ Y := le_inf inf_le_left i'
    have hi := lossFix w eq (k.trans (best w.D).right)
      (show L w ≤ w.D from inf_le_right) inf_le_left ld
      (show Y ≤ w.D from inf_le_left.trans (b.trans (best w.D).right)) inf_le_right
    rw [inf_relIndex_left, projN] at hi
    have idx : (I w).relIndex Y = (cdK w.N).relIndex Y := by sorry




















































private theorem middle (c : w.Branch 1 1) (hb : w.b = 1) (j : w.imageN = 4) :
    ∃ Y Z, Opt w.N (mass w.N) Y Z ∧ Y < w.HN ∧ L w < Y ∧ cdK w.N < Z := by
  let Y := w.HN ⊓ cent w.U
  let Z := cdK w.N ⊔ w.U
  have p : Pair w.N Y Z :=
    ⟨inf_le_left.trans (best w.N).left, sup_le (best w.N).right ((ud c).trans inf_le_right),
      sup_le ((best w.N).cent.trans (centralizer_le inf_le_left))
        (le_centralizer_iff.mpr inf_le_right)⟩
  have y : Y < w.HN := by
    refine ⟨inf_le_left, fun h => uOut c j (Stationary.intoK ((ud c).trans inf_le_right) ?_)⟩
    exact le_centralizer_iff.mp (h.trans inf_le_right)
  have cost : Y.relIndex w.HN ≤ 2 := by
    rw [inf_relIndex_left]
    exact (relIndex_le_of_le_right (best w.N).left (rel_ne_zero _ _)).trans (evenCost c hb)
  have l : L w < Y := by sorry

























private abbrev clamp (w : Witness P) (A : Subgroup P) := (A ⊔ cdK w.D) ⊓ w.HD

private theorem cutChain (c : w.Branch 1 1) (hb : w.b = 1)
    (eq : mass w.N = mass w.D) (ha : a w = 1)
    {n : ℕ} (s : Chain w.M (mass w.N) A T n V E) :
    ∃ k, Chain w.D (mass w.N) (clamp w A) (clamp w T) k (clamp w V) (clamp w E) ∧
      n ≤ k + stage w V E := by
  have b : Bound w.M (mass w.N) := by rw [← mIso]; exact bound _
  have d := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  rw [← eq] at d
  have xd := (equalData c hb eq).2.2.1
  have r {Y Z : Subgroup P} (p : Opt w.M (mass w.N) Y Z) :
      Nat.card ↥(Y ⊓ w.HD) * cost w Y = Nat.card Y := by
    have u := p
    rw [← mIso] at u
    have e : Y ⊓ w.HD = Y ⊓ w.D := by
      apply le_antisymm (inf_le_inf_left _ (best w.D).left)
      exact le_inf inf_le_left ((inf_le_inf_right _ (upper u)).trans
        ((relIndex_eq_one.mp ha).trans xd.ge))
    rw [e, ← card_cut w.D Y]
    congr 1
    unfold cost
    split
    · next h => exact (relIndex_eq_one.mpr (le_inf p.left h)).symm
    · next h => exact (idx4 ((projection c hb (p.enlarge le_top)).resolve_left h) p.left).symm
  have cut {Y Z : Subgroup P} (p : Opt w.M (mass w.N) Y Z) :
      Opt w.D (mass w.N) (clamp w Y) (clamp w Z) ∧
      Nat.card ↥(clamp w Y) * cost w Y = Nat.card Y * cost w Z := by
    have t := p.join d.flip b
    have g := (t.flip.join d.flip b).flip
    have f : (Z ⊓ w.HD) ⊔ cdK w.D = clamp w Z := by
      have : (cdK w.D).Normal := CD.bottomRule.inside_normal _
      apply le_antisymm (sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
        (le_inf le_sup_right (Stationary.val_pair _)))
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp hz.1
      exact mul_mem (mem_sup_left ⟨hx,(w.HD.mul_mem_cancel_right
        (Stationary.val_pair _ hy)).mp hz.2⟩) (mem_sup_right hy)
    rw [f] at g
    refine ⟨⟨⟨inf_le_right.trans (best w.D).left, inf_le_right.trans (best w.D).left,
      g.cent⟩,g.eq⟩, ?_⟩
    have h : cost w (Y ⊔ cdK w.D) = cost w Y := by
      have k := (best w.D).right.trans (show w.D ≤ w.N from inf_le_right)
      unfold cost
      by_cases a : Y ≤ w.N
      · rw [if_pos a, if_pos (sup_le a k)]
      · rw [if_neg a, if_neg (fun l => a (le_sup_left.trans l))]
    have l := r t
    rw [h] at l
    refine l.trans ?_
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(Z ⊓ w.HD)))
    rw [t.eq, mul_assoc, mul_comm (cost w Z), r p.flip, p.eq]
  induction s with
  | start p => exact ⟨0, .start (cut p).1, Nat.zero_le _⟩
  | @step n V E Y Z s p i d' ih =>
    obtain ⟨k,t,hk⟩ := ih
    have ia : clamp w V ≤ clamp w Y := inf_le_inf_right _ (sup_le_sup_right i.le _)
    have ib : clamp w Z ≤ clamp w E := inf_le_inf_right _ (sup_le_sup_right d' _)
    obtain ⟨le,he⟩ := stage_step i.le d' w
    rcases ia.eq_or_lt with same|lt
    · have same' : clamp w Z = clamp w E := by
        apply eq_of_le_of_card_ge ib
        have h := t.ends.2.eq.trans (cut p).1.eq.symm
        rw [same] at h
        exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).le
      have lt : stage w V E < stage w Y Z := by sorry









































































private theorem mixedNeOne (c : w.Branch 1 1) (hb : w.b = 1)
    (eq : mass w.N = mass w.D) (j : w.imageN = 4) : a w ≠ 1 := by
  intro ha
  obtain ⟨Y,Z,p,y,l,z⟩ := middle c hb j
  have inc {A T : Subgroup P} (q : Opt w.D (mass w.N) A T) : A < Y ∧ cdK w.N < A := by
    have n := q.enlarge (show w.D ≤ w.N from inf_le_right)
    have q' := q
    rw [eq] at q'
    have u : w.U ≤ w.SD := fun _ hu => mem_B.mpr ⟨ud c hu, (mem_B.mp hu).2.1,
      centralizer_le inf_le_left (mem_B.mp hu).2.2⟩
    exact ⟨lt_of_le_of_lt (le_inf (upper n) q.left) l,
      ⟨lower n, fun h => uOut c j (u.trans (((Stationary.centerK w.D).trans (lower q')).trans h))⟩⟩
  have rev {A T V E : Subgroup P} (p : Opt w.N (mass w.N) A T)
      (q : Opt w.N (mass w.N) V E) (l : A ≤ V) : E ≤ T :=
    fullCent p.flip q.right (q.cent.trans (centralizer_le l))
  have unbounded (i : ℕ) : ∃ n A T V E, Chain w.D (mass w.N) A T n V E ∧ i ≤ n := by sorry
































private theorem iLe (w : Witness P) : I w ≤ w.D :=
  inf_le_inf (best w.M).right (best w.N).right

private theorem iCentral (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (fill : 4 * a w = e w * w.imageN) : I w ≤ cent w.M :=
  (joinOpt c hb).cent.trans (centralizer_le ((sat c plane).2 fill))

private theorem zBound (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN) :
    mass w.D = Nat.card w.D * (w.imageN * Nat.card ↥(I w)) := by sorry











private theorem saturatedCenter (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (strict : mass w.N = 4 * mass w.D)
    (fill : 4 * a w = e w * w.imageN) :
    centerD w = (I w ⊔ w.U) ⊔ w.W ∧
    Nat.card w.D * Nat.card ↥(centerD w) = mass w.D ∧
    (w.imageN = 2 → w.U ≤ I w) := by
  let S := I w ⊔ w.U
  have ic := iCentral c hb plane fill
  have z : S ⊔ w.W ≤ centerD w := sup_le (sup_le
    (le_inf (iLe w) (ic.trans (centralizer_le inf_le_left)))
    (le_inf (ud c) (fun _ hu => centralizer_le inf_le_left (mem_B.mp hu).2.2)))
    (le_inf c.safe (fun _ hw => centralizer_le inf_le_right (mem_B.mp hw).2.2))
  have sb : S ≤ cdK w.M := sup_le inf_le_left (Stationary.centerK _)
  have miss : ¬ w.W ≤ S := fun l => movedW c
    (A := w.HM) (fun h => c.moving (le_inf (best w.M).left h))
    ((l.trans sb).trans (best w.M).cent)
  have lo := twice miss
  have si := card_le_of_le (show I w ≤ S from le_sup_left)
  have k : w.imageN * Nat.card ↥(I w) ≤ Nat.card ↥(S ⊔ w.W) := by sorry





































private def allRule : Rule where
  obj _ _ _ := ⊤
  transport e := map_top_of_surjective _ e.surjective

private abbrev zRule := Escape.centralRule allRule

private theorem zMem {x : P} : x ∈ zRule.inside X ↔ x ∈ X ∧ x ∈ cent X := by sorry









private theorem znD (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) : zRule.inside w.N ≤ w.D := by
  by_contra out
  let Z := zRule.inside w.N
  have notZ : ¬ Z ≤ centerD w := fun h => out (h.trans inf_le_left)
  have zn : Z ≤ w.N := zRule.inside_le _
  have zc : Z ≤ cent w.N := fun _ h => (zMem.mp h).2
  have dn : w.D ⊔ Z ≤ w.N := sup_le inf_le_right zn
  have p : Pair w.N (w.D ⊔ Z) (centerD w ⊔ Z) := ⟨dn,
    sup_le (inf_le_left.trans inf_le_right) zn, sup_le
    (L12.cent_join inf_le_right ((inf_le_left.trans inf_le_right).trans
      (le_centralizer_iff.mp zc))) (zc.trans (centralizer_le dn))⟩
  have lo := Nat.mul_le_mul (twice out) (twice notZ)
  rw [mul_mul_mul_comm, (saturatedCenter c hb plane strict fill).2.1] at lo
  have h : w.D ≤ w.HN := le_sup_left.trans (upper (show Opt w.N (mass w.N) _ _ from
    ⟨p, le_antisymm (bound _ p) (strict.le.trans lo)⟩))
  have idx := (relIndex_le_of_le_left h (rel_ne_zero _ w.N)).trans (iN c).le
  have eq : e w = w.HN.relIndex w.N := by sorry
























private theorem znIW (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) : zRule.inside w.N ≤ I w ⊔ w.W := by sorry




















private theorem elementaryM (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) : I w ≤ w.U := by
  let S := Escape.squareOn zRule
  have : w.W.Normal := centerRule.inside_normal _
  have incl {Y : Subgroup P} (y : cent ⊤ ≤ Y) : S.inside w.N ≤ S.inside Y := by
    apply (Escape.squareOn_le _).mpr
    intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_sup_of_normal_right.mp (znIW c hb plane strict fill big hx)
    have ic : i ∈ cent ⊤ := by
      rw [← c.full]
      have z : u ∈ cent w.N := (mem_B.mp hu).2.2
      have n := ((cent w.N).mul_mem_cancel_right z).mp (zMem.mp hx).2
      exact L12.cent_join (A := cent w.M ⊓ cent w.N) inf_le_left inf_le_right
        ⟨iCentral c hb plane fill hi,n⟩
    have co : Commute i u := (mem_centralizer_iff.mp ic u (mem_top _)).symm
    rw [co.mul_pow,(mem_B.mp hu).2.1,mul_one]
    exact (Escape.squareOn_le zRule).mp le_rfl i (zMem.mpr ⟨y ic,centralizer_le le_top ic⟩)
  have g (G : Subgroup P) (hg : w.Intermediate G) : S.inside G = S.inside w.N := by sorry





































private theorem saturated (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) :
    centerD w = w.U ⊔ w.W ∧ (w.imageN = 2 → I w = w.U) ∧
    (w.imageN = 4 → I w = w.R) := by
  obtain ⟨h,_,k⟩ := saturatedCenter c hb plane strict fill
  have iu := elementaryM c hb plane strict fill big
  rw [sup_eq_right.mpr iu] at h
  refine ⟨h, fun j => le_antisymm iu (k j), fun j => ?_⟩
  have ih : I w ≤ cent w.N := by sorry

















private theorem twoCoset {A X : Subgroup P} (h : A.relIndex X = 2)
    {x y : P} (hx : x ∈ X) (hy : y ∈ X) (a : x ∉ A) (b : y ∉ A) : x * y⁻¹ ∈ A := by sorry






private def diff (w : Witness P) (x : P) : cdK w.M →* P where
  toFun b := ⁅x, (b : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro a b
    have hb := (CD.bottomRule.inside_normal w.M).conj_mem b b.property x
    have h : Commute (a : P)⁻¹ ⁅x, (b : P)⁆ :=
      mem_centralizer_iff.mp ((best _).cent ((cdK w.M).mul_mem hb ((cdK w.M).inv_mem b.property)))
        _ (Stationary.val_pair _ ((cdK w.M).inv_mem a.property))
    change ⁅x, (a : P) * b⁆ = ⁅x, (a : P)⁆ * ⁅x, (b : P)⁆
    rw [commutatorElement_def x (a : P), mul_assoc _ (a : P)⁻¹, h.eq]
    simp only [commutatorElement_def]
    group

private theorem smallKernel (c : w.Branch 1 1) (hb : w.b = 1)
    (act : ⁅(⊤ : Subgroup P),cdK w.M⁆ ≤ w.U) (x : P) :
    ∃ A ≤ cdK w.M, A.relIndex (cdK w.M) ≤ 2 ∧ ∀ b ∈ A, ⁅x,b⁆ ∈ w.R := by
  let A := (w.R.comap (diff w x)).map (cdK w.M).subtype
  have mem (b : P) (h : b ∈ cdK w.M) : b ∈ A ↔ ⁅x,b⁆ ∈ w.R := by sorry





























private theorem conjDiff (x b : P) : MulAut.conj x b = ⁅x,b⁆ * b := by sorry


-- When [P,B] lies in U, the actions of M and P on B commute: their
-- discrepancy fixes the kernel of a character, so greatestness applies.
private theorem centralDiff (c : w.Branch 1 1) (hb : w.b = 1)
    (act : ⁅(⊤ : Subgroup P),cdK w.M⁆ ≤ w.U) :
    ⁅w.M,cdK w.M⁆ ≤ w.R := by
  apply commutator_le.mpr
  intro d hd b hB
  have u := act (commutator_mem_commutator (mem_top d) hB)
  refine mem_B.mpr ⟨mem_top _,(mem_B.mp u).2.1,mem_centralizer_iff.mpr ?_⟩
  intro t _
  let v := (d * t)⁻¹ * (t * d)
  have vm : v ∈ w.M := by
    have h := w.normalM.conj_mem _ (w.M.inv_mem hd) t⁻¹
    simpa [v,mul_inv_rev,mul_assoc] using w.M.mul_mem h hd
  have eq (a : P) (ha : a ∈ cdK w.M) :
      MulAut.conj (t * d) a = MulAut.conj (d * t) a ↔
      MulAut.conj t ⁅d,a⁆ = ⁅d,a⁆ := by
    have k := act (commutator_mem_commutator (mem_top t) ha)
    have l := act (commutator_mem_commutator (mem_top d) ha)
    have dt : MulAut.conj d ⁅t,a⁆ = ⁅t,a⁆ := by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
      exact mem_centralizer_iff.mp (mem_B.mp k).2.2 _ hd
    have co := mem_centralizer_iff.mp (mem_B.mp l).2.2 _ (mem_B.mp k).1
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, conjDiff d a, conjDiff t a,
      map_mul, map_mul, dt, conjDiff t a, conjDiff d a, ← mul_assoc, ← mul_assoc,
      co, mul_left_inj, mul_left_inj]
  have vfix (a : P) : a ∈ centralizer ({v} : Set P) ↔
      MulAut.conj (t * d) a = MulAut.conj (d * t) a := by sorry








































private theorem generateOdd (w : Witness P) {t : P} (ht : t ^ 2 ∉ w.M) :
    w.M ⊔ zpowers t = ⊤ := by
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := fun h => ht ((ker _).mp (by rw [map_pow,h]))
  apply top_unique
  intro y _
  have lift (k : ℕ) (e : f y = f t ^ k) : y ∈ w.M ⊔ zpowers t := by sorry
















private theorem exterior (c : w.Branch 1 1) (hb : w.b = 1)
    (gen : cdK w.M ⊔ w.N = ⊤) (act : ⁅(⊤ : Subgroup P),cdK w.M⁆ ≤ w.U) :
    ∃ A : Subgroup P, ¬ A ≤ w.N ∧ ⁅(⊤ : Subgroup P),A⁆ ≤ w.R := by
  obtain ⟨t,_,ht⟩ := w.square_outside c.full
  obtain ⟨A,l,idx,k⟩ := smallKernel c hb act t
  refine ⟨A,fun s => ?_,?_⟩
  · have b := (relIndex_le_of_le_left s (rel_ne_zero _ (cdK w.M))).trans idx
    rw [← relIndex_sup_right, gen, relIndex_top_right, w.indexN] at b
    contradiction
  have : w.R.Normal := centerRule.inside_normal _
  have h : ⁅zpowers t,A⁆ ≤ w.R := by sorry























private abbrev third := Escape.bracketRule allRule (Escape.bracketRule allRule allRule)

private theorem third_eq (X : Subgroup P) : third.inside X = ⁅X,⁅X,X⁆⁆ := by sorry



private theorem center_second (l : ⁅(⊤ : Subgroup P),A⁆ ≤ cent ⊤) :
    ⁅(⊤ : Subgroup P),⊤⁆ ≤ cent A := by
  apply commutator_le.mpr
  intro x _ y _
  apply mem_centralizer_iff.mpr
  intro a ha
  have h (t s : P) : MulAut.conj (t * s) a = ⁅s,a⁆ * (⁅t,a⁆ * a) := by
    have z := mem_centralizer_iff.mp (l (commutator_mem_commutator (mem_top s) ha)) t (mem_top _)
    have fix : MulAut.conj t ⁅s,a⁆ = ⁅s,a⁆ := by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]; exact z
    rw [map_mul,MulAut.mul_apply,conjDiff s a,map_mul,fix,conjDiff t a]
  have eq : MulAut.conj (x⁻¹ * y⁻¹) a = MulAut.conj (y⁻¹ * x⁻¹) a := by sorry




















-- Adjoining second-central elements does not change the third term.
private theorem third_join (w : Witness P) [X.Normal] (l : ⁅(⊤ : Subgroup P),A⁆ ≤ w.R) :
    third.inside (X ⊔ A) = third.inside X := by
  have : w.R.Normal := centerRule.inside_normal _
  have z : w.R ≤ cent ⊤ := fun _ hr => (mem_B.mp hr).2.2
  have k : ⁅X ⊔ A,X ⊔ A⁆ ≤ ⁅X,X⁆ ⊔ w.R := by sorry




















private theorem forbidExterior (c : w.Branch 1 1) (hb : w.b = 1) (ir : I w = w.R)
    (out : ¬ A ≤ w.N) (l : ⁅(⊤ : Subgroup P),A⁆ ≤ w.R) : False := by
  have g : third.inside (⊤ : Subgroup P) = third.inside w.N := by
    by_cases h : A ⊔ w.N = ⊤
    · rw [← h,sup_comm]
      exact third_join w l
    have hg : w.Intermediate (A ⊔ w.N) :=
      ⟨⟨le_sup_right, fun k => out (le_sup_left.trans k)⟩,lt_top_iff_ne_top.mpr h⟩
    obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt hg.2
    obtain ⟨G,hG,hxG⟩ := w.covered x
    have : G.Normal := normal_of_index_eq_two (w.index_line hG).2
    have gen : G ⊔ A = ⊤ := by
      have b := L12.fills (show A ⊔ w.N ≤ ⊤ from le_top) (by
        rw [relIndex_top_right,(w.index_line hg).2]) (show G ≤ ⊤ from le_top)
        (fun k => hx (k hxG))
      rwa [sup_comm A w.N, ← sup_assoc, sup_eq_left.mpr hG.1.le] at b
    have i : third.inside w.N ≤ third.inside G := by
      rw [third_eq,third_eq]
      exact commutator_mono hG.1.le (commutator_mono hG.1.le hG.1.le)
    have e : third.inside (A ⊔ w.N) = third.inside w.N := by
      rw [sup_comm]; exact third_join w l
    have comp := third.card_inside (w.overIso G _ hG.1 hG.2 hg.1 hg.2).some
    rw [e] at comp
    rw [← gen,third_join w l]
    exact (eq_of_le_of_card_ge i comp.le).symm
  have sub {Y : Subgroup P} : third.inside Y ≤ third.inside w.N := by
    rw [← g, third_eq, third_eq]
    exact commutator_mono le_top (commutator_mono le_top le_top)
  have bot := Escape.common_zero w c.minimal third (fun G hg => le_antisymm sub (by
    rw [third_eq,third_eq]
    exact commutator_mono hg.1.le (commutator_mono hg.1.le hg.1.le))) (Or.inl sub)
  have cc := g.trans bot
  rw [third_eq,commutator_eq_bot_iff_le_centralizer] at cc
  have z := (le_centralizer_iff.mp cc).trans ((globalCent c hb).trans ir.le)
  obtain ⟨x,_,xo⟩ := w.square_outside c.full
  apply xo
  apply (globalCent c hb).trans ((iLe w).trans (show w.D ≤ w.M from inf_le_left))
  apply mem_centralizer_iff.mpr
  intro y _
  have h := mem_B.mp (z (commutator_mem_commutator (mem_top x) (mem_top y)))
  have fix : MulAut.conj x ⁅x,y⁆ = ⁅x,y⁆ := by
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
    exact mem_centralizer_iff.mp h.2.2 _ (mem_top _)
  have eq : MulAut.conj (x^2) y = y := by sorry
















































private theorem nextFour (w : Witness P) {Y Z : Subgroup P} (h : Y.relIndex Z < 4) :
    Y.relIndex Z = 1 ∨ Y.relIndex Z = 2 := by sorry






private theorem mixedIndex (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (gen : cdK w.M ⊔ w.N = ⊤) (j : w.imageN = 4)
    (fill : 4 * a w = e w * w.imageN) (ir : I w = w.R) :
    4 ≤ (I w).relIndex (cdK w.M ⊓ w.HN) := by
  by_contra! small
  have idx : (I w).relIndex (cdK w.M ⊓ w.HN) ≤ 2 := by
    rcases nextFour w small with h|h <;> omega
  have u : w.U ≤ cdK w.M ⊓ w.HN :=
    le_inf (Stationary.centerK _) (fullCent (best w.N) ((ud c).trans inf_le_right)
      (le_centralizer_iff.mp (evenK c hb)))
  have k : cdK w.M ⊓ w.HN ≤ w.U := by
    apply (eq_of_le_of_card_ge u ?_).ge
    rw [ir] at idx
    rw [← Stationary.card_idx ((rLe c hb).1.trans u), ← Stationary.card_idx (rLe c hb).1,
      rIdx c hb]
    exact Nat.mul_le_mul_left _ idx
  have all : w.HM ⊔ w.HN = ⊤ := by
    have l := (sat c plane).2 fill
    have n : w.N ≤ w.HM ⊔ w.HN := by
      rw [← cyclicN c j]
      exact sup_le le_sup_right (inf_le_left.trans l)
    exact top_unique (c.full.ge.trans (sup_le l n))
  have : (cdK w.M).Normal := CD.bottomRule.inside_normal _
  have : w.HN.Normal := CD.topRule.inside_normal _
  have : w.U.Normal := centerRule.inside_normal _
  have act : ⁅(⊤ : Subgroup P),cdK w.M⁆ ≤ w.U := by sorry

































end O4

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, setup, (1)–(2), D = FL and residual
split; L2/leaf_O4_review.md §§3–5. The strict mixed small-a case precedes e = 4. -/
theorem split_O4 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) :
    O4.equalSmall w ∨ O4.equalMixedTwo w ∨ O4.strictTwo w ∨ O4.strictMixedSmall w ∨
    O4.strictFour w ∨ O4.equalEven w ∨ O4.equalMixed w ∨ O4.strictEven w ∨ O4.strictMixed w := by
  have pos : 1 ≤ O4.a w := Nat.pos_of_ne_zero (rel_ne_zero _ _)
  have four : O4.e w ≤ 2 ∨ 4 ≤ O4.e w := by
    by_cases h : O4.e w < 4
    · have h' : O4.e w = 1 ∨ O4.e w = 2 := O4.nextFour w h
      omega
    · omega
  by_cases eq : O4.mass w.N = O4.mass w.D
  · have he : O4.equalWeight w := by
      rw [O4.equalWeight, O4.meas, O4.meas, O4.ambient c hb, eq]
    rcases four with h|h
    · exact Or.inl ⟨he,h⟩
    right
    rcases O4.images c with j|j
    · right; right; right; right; left
      exact ⟨he,h,j,pos,O4.fixed c hb plane eq⟩
    · by_cases h2 : O4.a w = 2
      · exact Or.inl ⟨he,j,h2⟩
      right; right; right; right; right; left
      have large : 4 ≤ O4.a w := by
        by_contra! small
        exact h2 ((O4.nextFour w small).resolve_left (O4.mixedNeOne c hb eq j))
      exact ⟨he,h,j,large,O4.fixed c hb plane eq (by omega)⟩
  obtain ⟨ratio,gen,en⟩ := O4.strictRatio c hb plane eq
  have st : O4.strictWeight w := by
    rw [O4.strictWeight,O4.meas,O4.meas,O4.ambient c hb,ratio]
  right; right
  rcases four with h|h
  · exact Or.inl ⟨st,by omega⟩
  right
  by_cases small : w.imageN = 4 ∧ O4.a w < 4
  · exact Or.inl ⟨st,small⟩
  right
  have bound := (O4.sat c plane).1
  by_cases h4 : O4.e w = 4
  · left
    refine ⟨st,h4,?_⟩
    rcases O4.images c with j|j
    · rw [j] at bound
      exact Or.inl ⟨j,by omega⟩
    · rw [j] at bound
      exact Or.inr ⟨j,by omega⟩
  have big : 8 ≤ O4.e w := by
    obtain ⟨n,hn⟩ := O4.powIdx w w.HM w.M
    change O4.e w = 2^n at hn
    rw [hn]
    have k : 3 ≤ n := by sorry



































































namespace O4.Small

open Subgroup L10
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {w : Witness P} {A T X Y Z' S : Subgroup P} {m : ℕ}

private abbrev cen (A : Subgroup P) := centralizer (A : Set P)
private abbrev V (A : Subgroup P) := A ⊓ cen A

private theorem mass (X : Subgroup P) : measure X = Stationary.val X := by
  have h := Stationary.greatest_max (P := X)
  have he : measure X = CD.weight (CD.greatest X) := by sorry







private theorem best (X : Subgroup P) : Opt X (measure X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, Stationary.kcomm X⟩, (mass X).symm⟩

private theorem bound (X : Subgroup P) : Bound X (measure X) := by sorry




private theorem OptTop (h : Opt X (measure X) A T) : A ≤ cdH X :=
  ((Stationary.pair h.left h.right h.cent).2 ((mass X).ge.trans h.eq.ge)).1

private theorem reverse (h : Opt X m A T) (k : Opt X m Y Z') (b : Bound X m)
    (le : A ≤ Y) : Z' ≤ T := by sorry






private theorem step (l : A < T) : 2 * Nat.card A ≤ Nat.card T := by sorry





private theorem product (A T : Subgroup P) [T.Normal] :
    Nat.card ↥(A ⊔ T) * Nat.card ↥(A ⊓ T) = Nat.card A * Nat.card T := by sorry




private theorem rest (h : Opt X m A T) (a : A ≤ Y) (t : T ≤ Y) : Opt Y m A T :=
  ⟨⟨a,t,h.cent⟩,h.eq⟩

private structure Data (w : Witness P) : Prop where
  br : w.Branch 1 1
  hb : w.b = 1
  plane : w.HM ⊔ w.N = ⊤
  hs : w.s = 1
  small : w.HM.relIndex w.M ≤ 2
  bd : Bound (⊤ : Subgroup P) (measure w.D)
  hm : measure w.M = measure w.D
  hn : measure w.N = measure w.D
  meet : w.HD = w.HM ⊓ w.HN
  join : cdK w.D = cdK w.M ⊔ cdK w.N

private theorem setup (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : equalSmall w) : Data w := by
  have bd : Bound (⊤ : Subgroup P) (measure w.D) := h.1 ▸ bound ⊤
  have eq {Y : Subgroup P} (l : w.D ≤ Y) : measure Y = measure w.D :=
    le_antisymm ((best Y).eq.ge.trans (bd ((best Y).enlarge le_top).toPair))
      ((best w.D).eq.ge.trans (bound Y ((best w.D).enlarge l).toPair))
  have inc {Y : Subgroup P} (l : w.D ≤ Y) : w.HD ≤ cdH Y ∧ cdK Y ≤ cdK w.D := by sorry

























variable (d : Data w)
include d

private theorem mb : Bound w.M (measure w.D) := d.hm ▸ bound w.M
private theorem nb : Bound w.N (measure w.D) := d.hn ▸ bound w.N
private theorem Mopt : Opt w.M (measure w.D) w.HM (cdK w.M) := d.hm ▸ best w.M
private theorem Nopt : Opt w.N (measure w.D) w.HN (cdK w.N) := d.hn ▸ best w.N

private theorem lower : cdK w.M ≤ cdK w.D ∧ cdK w.N ≤ cdK w.D := by sorry


private theorem upper : w.HD ≤ w.HM ∧ w.HD ≤ w.HN := by sorry


private theorem proj (p : Opt w.M (measure w.D) A T) : A ≤ w.HD ∨ A ⊔ w.N = ⊤ := by
  have k := p.join ((best w.D).enlarge inf_le_left) (mb d)
  by_cases h : A ⊔ w.N = ⊤
  · exact Or.inr h
  left
  have a : A ≤ w.N := by sorry























private theorem cardHN : Nat.card w.HN = Nat.card w.HM :=
  (CD.topRule.card_inside w.iso.some).symm

private theorem smallN : Nat.card w.N ≤ 2 * Nat.card w.HN := by sorry



private theorem maxQ : Nat.card w.HM ≤ 8 * Nat.card w.HD := by sorry







private def width (w : Witness P) := if Nat.card w.HM ≤ 4 * Nat.card w.HD then 1 else 2

private def level (w : Witness P) (A : Subgroup P) : ℕ := by
  classical
  exact if A ≤ w.HD then 0 else if w.HM ≤ A ⊔ w.HD then width w else 1

private theorem four (p : Opt w.M (measure w.D) A T) (h : ¬ A ≤ w.HD) :
    4 * Nat.card w.HD ≤ Nat.card ↥(A ⊔ w.HD) := by
  have z := (proj d p).resolve_left h
  have j : (A ⊔ w.HD) ⊔ w.N = ⊤ :=
    top_unique (z.ge.trans (sup_le_sup_right le_sup_left _))
  have i : w.N.relIndex (A ⊔ w.HD) = 4 := by sorry












private theorem level_le (_p : Opt w.M (measure w.D) A T) : level w A ≤ width w := by sorry



private theorem level_mono (p : Opt w.M (measure w.D) A T) (q : Opt w.M (measure w.D) Y Z')
    (l : A ≤ Y) : level w A ≤ level w Y ∧
      (level w A = level w Y → A ⊔ w.HD = Y ⊔ w.HD) := by
  have inc := sup_le_sup_right l w.HD
  have hi : Y ⊔ w.HD ≤ w.HM :=
    sup_le (by apply OptTop; rw [d.hm]; exact q) (upper d).1
  have k : ¬ A ≤ w.HD → ¬ w.HM ≤ Y ⊔ w.HD → A ⊔ w.HD = Y ⊔ w.HD := by
    intro a y
    by_contra ne
    have h := step (lt_of_le_of_ne inc ne)
    have h' := step (show Y ⊔ w.HD < w.HM from ⟨hi,y⟩)
    have := four d p a
    have := maxQ d
    have : 0 < Nat.card w.HD := Nat.card_pos
    omega
  unfold level
  have pos : 0 < width w := by unfold width; split <;> decide
  by_cases a : A ≤ w.HD
  · rw [if_pos a]
    by_cases b : Y ≤ w.HD
    · rw [if_pos b,sup_eq_right.mpr a,sup_eq_right.mpr b]; simp
    · rw [if_neg b]; split <;> constructor <;> omega
  rw [if_neg a,if_neg (show ¬ Y ≤ w.HD from fun b => a (l.trans b))]
  by_cases b : w.HM ≤ A ⊔ w.HD
  · rw [if_pos b,if_pos (b.trans inc)]
    exact ⟨le_rfl,fun _ => le_antisymm inc (hi.trans b)⟩
  rw [if_neg b]
  split
  · refine ⟨pos,fun e => ?_⟩
    have u := four d p a
    have v : Nat.card w.HM ≤ 4 * Nat.card w.HD := by sorry



































omit d in
private theorem determine [X.Normal] (l : A ≤ T)
    (i : A ⊓ X = T ⊓ X) (s : A ⊔ X = T ⊔ X) : A = T := by sorry





private def middle (w : Witness P) (A : Subgroup P) := (A ⊓ w.HD) ⊔ cdK w.D

private theorem midopt (p : Opt w.M (measure w.D) A T) :
    Opt w.D (measure w.D) (middle w A) ((T ⊔ cdK w.D) ⊓ w.HD) := by sorry






private theorem detect (p : Opt w.M (measure w.D) A T) (q : Opt w.M (measure w.D) Y Z')
    (l : A ≤ Y) (hi : A ⊔ w.HD = Y ⊔ w.HD) (lo : T ⊔ w.HD = Z' ⊔ w.HD)
    (me : middle w A = middle w Y) : A = Y := by sorry












-- Cutting a CD pair to D loses at most one or two steps on each side:
-- every nontrivial projection on the M side already has order four.
private def Ranked (Y : Subgroup P) (m n : ℕ) :=
  ∃ f : Subgroup P → ℕ, (∀ A T, Opt Y m A T → f A ≤ n) ∧
    ∀ A T X S, Opt Y m A T → Opt Y m X S → A < X → f A < f X

private theorem rankM {n : ℕ} (r : Ranked w.D (measure w.D) n) :
    Ranked w.M (measure w.D) (n + 2 * width w) := by
  obtain ⟨f,hf,strict⟩ := r
  let dual (A : Subgroup P) := w.M ⊓ cen A
  have eq {A T} (p : Opt w.M (measure w.D) A T) : dual A = T := by sorry




























-- Transport the labels to N. Either this labelling or its order dual
-- bounds the length above HD by half the total possible loss.
private theorem capacity :
    ∃ r : Subgroup P → ℕ, (∀ A T X S, Opt w.N (measure w.D) A T →
      Opt w.N (measure w.D) X S → A < X → r A < r X) ∧
      r w.HN ≤ r w.HD + width w := by
  classical
  have ex : ∃ n, Ranked w.D (measure w.D) n :=
    ⟨Nat.card w.D, fun A => Nat.card A, fun _ _ p => card_le_of_le p.left,
      fun _ _ _ _ _ _ l => card_strict l⟩
  let n := Nat.find ex
  obtain ⟨f,b,s⟩ := rankM d (Nat.find_spec ex)
  let e := w.iso.some.symm
  let g := fun A => f (send e A)
  have inc {A T Y S} (p : Opt w.N (measure w.D) A T) (q : Opt w.N (measure w.D) Y S)
      (l : A < Y) : g A < g Y := by
    apply s _ _ _ _ (p.send e) (q.send e)
    refine ⟨map_mono (subgroupOf_mono _ l.le), fun h => ?_⟩
    have k := card_le_of_le h
    rw [send_card e q.left, send_card e p.left] at k
    exact (card_strict l).not_ge k
  let k := n + 2 * width w
  have lim {A T} (p : Opt w.N (measure w.D) A T) : g A ≤ k := b _ _ (p.send e)
  let rev := fun A : Subgroup P => w.N ⊓ cen A
  have eq {A T} (p : Opt w.N (measure w.D) A T) : rev A = T := by
    have l : T ≤ rev A := le_inf p.right p.cent
    have t := nb d (A := A) (T := rev A) ⟨p.left, inf_le_left, inf_le_right⟩
    exact (eq_of_le_of_card_ge l (Nat.le_of_mul_le_mul_left (t.trans p.eq.ge) Nat.card_pos)).symm
  have dec {A T Y S} (p : Opt w.N (measure w.D) A T) (q : Opt w.N (measure w.D) Y S)
      (l : A < Y) : g S < g T := by
    apply inc q.flip p.flip
    exact ⟨reverse p q (nb d) l.le, fun h => l.not_ge (reverse p.flip q.flip (nb d) h)⟩
  have hd := (best w.D).enlarge (show w.D ≤ w.N from inf_le_right)
  have cut : n ≤ g w.HD - g (cdK w.D) := by sorry































































private theorem um : w.U ≤ w.D :=
  (Stationary.centerK _).trans ((lower d).1.trans (best w.D).right)

omit d in
private theorem same {x y : P} (idx : A.relIndex T = 2)
    (hx : x ∈ T) (hy : y ∈ T) (a : x ∉ A) (b : y ∉ A) : x * y⁻¹ ∈ A := by sorry






omit d in
private theorem two_log (w : Witness P) (h : Nat.log 2 (A.relIndex T) = 1) :
    A.relIndex T = 2 := by sorry






private theorem uid : w.R.relIndex w.U = 2 := by
  have h : w.R ⊓ w.U = w.R ⊓ w.W := by sorry














private theorem splitSD {x : P} (hx : x ∈ w.SD) : ∃ u ∈ w.U, ∃ z ∈ w.W, x = u * z := by
  by_cases h : x ∈ w.U
  · exact ⟨x,h,1,w.W.one_mem,(mul_one x).symm⟩
  have ne : ¬ w.W ≤ w.U := by
    intro le
    have a : w.W ≤ w.R := by sorry






















open scoped commutatorElement

private theorem transv (t : P) {x : P} (hx : x ∈ w.U) : ⁅t,x⁆ ∈ w.R := by sorry








private theorem fixesU (t : P) {x : P} (hx : x ∈ w.U) : Commute (t ^ 2) x := by
  have k := mem_B.mp (transv d t hx)
  have l : Commute t ⁅t,x⁆ := mem_centralizer_iff.mp k.2.2 t (mem_top _)
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    t ^ 2 * x * (t ^ 2)⁻¹ = t * ⁅t,x⁆ * t⁻¹ * ⁅t,x⁆ * x := by sorry









omit d in
private theorem move {t : P} (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M)
    (odd : f t ^ 2 ≠ 1) {x : P} (hx : x ∈ cen w.M) (ht : Commute t x) :
    x ∈ cen (⊤ : Subgroup P) := by
  apply mem_centralizer_iff.mpr
  intro y _
  have g (k : ℕ) (eq : f y = f t ^ k) : y * x = x * y := by sorry
















private theorem parity (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M)
    {t : P} (odd : f t ^ 2 ≠ 1) :
    ∃ u ∈ w.U, ¬ Commute t u ∧ ∀ y ∈ even f, Commute y u := by
  have ne : ¬ w.U ≤ w.R := by sorry



















private theorem minQ : 4 * Nat.card w.HD ≤ Nat.card w.HN := by sorry



private theorem mid (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M) :
    ∃ t ∈ w.N, f t ^ 2 ≠ 1 ∧
      ∃ Y T, Opt w.N (measure w.D) Y T ∧ Y ≤ w.HN ∧ Y ≤ even f ∧
        t ^ 2 ∈ Y ∧ cdK w.N ≤ T ∧ w.HD ≤ Y ∧
        ((Y = w.HN ∧ Nat.card w.HN ≤ 4 * Nat.card w.HD) ∨
          (Y < w.HN ∧ 2 * Nat.card Y = Nat.card w.HN ∧ t ∈ w.HN)) := by
  by_cases h : w.HN ≤ even f
  · obtain ⟨t,ht,ho⟩ := w.square_outside d.br.full
    have odd : f t ^ 2 ≠ 1 := fun a => ho ((ker _).mp (by rw [map_pow]; exact a))
    have out : t ∉ w.HN := fun a => odd (h a)
    have idx : w.HN.relIndex w.N = 2 := by
      have k := Escape.card_index (Nopt d).left
      have b := Nat.le_of_mul_le_mul_right (k.le.trans (smallN d)) Nat.card_pos
      have nz := rel_ne_zero w.HN w.N
      have ne : w.HN.relIndex w.N ≠ 1 := fun e => out (relIndex_eq_one.mp e ht)
      omega
    have all {x} (hx : x ∈ w.N) (he : x ∈ even f) : x ∈ w.HN := by
      by_contra no
      exact out (by
        have r := h (same idx ht hx out no)
        exact False.elim (odd (((even f).mul_mem_cancel_right ((even f).inv_mem he)).mp r)))
    have dl : w.D ≤ w.HN := fun x hx => all hx.2
      (show f x ^ 2 = 1 by rw [(ker _).mpr hx.1, one_pow])
    have eq : w.HM ⊓ w.N = w.HD := by
      rw [d.meet]
      exact le_antisymm (le_inf inf_le_left
        ((inf_le_inf_right _ (Mopt d).left).trans dl)) (inf_le_inf_left _ (Nopt d).left)
    have q := L10.card_cut w.N w.HM
    rw [eq, ← relIndex_sup_right, d.plane, relIndex_top_right, w.indexN] at q
    exact ⟨t,ht,odd,_,_,Nopt d,le_rfl,h,all (w.N.pow_mem ht 2)
      (show f (t ^ 2) ^ 2 = 1 by
        rw [map_pow]
        exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _),
      le_rfl,(upper d).2,Or.inl ⟨rfl, by rw [cardHN d,← q,mul_comm]⟩⟩
  obtain ⟨t,ht,odd⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨u,hu,moved,fix⟩ := parity d f ker (t := t) odd
  let Y := w.HN ⊓ even f
  let T := w.N ⊓ cen Y
  have le : cdK w.N ≤ T :=
    le_inf (Nopt d).right ((Nopt d).cent.trans (centralizer_le (show Y ≤ w.HN from inf_le_left)))
  have lt : cdK w.N < T := by
    refine ⟨le,fun k => moved ?_⟩
    exact mem_centralizer_iff.mp ((Nopt d).cent (k ⟨(um d hu).2,
      mem_centralizer_iff.mpr fun y hy => fix y hy.2⟩)) _ ht
  have idx : (even f).relIndex w.HN = 2 := by
    apply relIndex_eq_two_iff.mpr
    refine ⟨t,ht,fun x _ => ?_⟩
    change Xor (f (x * t) ^ 2 = 1) (f x ^ 2 = 1)
    rw [map_mul]
    exact (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
      Xor ((b * a) ^ 2 = 1) (b ^ 2 = 1)) _ _ odd
  have size : 2 * Nat.card Y = Nat.card w.HN := by
    rw [mul_comm, ← idx]; exact L10.card_cut _ _
  have p : Pair w.N Y T := ⟨inf_le_left.trans (Nopt d).left,inf_le_left,inf_le_right⟩
  have o : Opt w.N (measure w.D) Y T := by sorry
































































private structure Slice (w : Witness P) (t : P) (Y T : Subgroup P) : Prop where
  opt : Opt w.N (measure w.D) Y T
  yj : Y ≤ w.HN
  ct : cdK w.N ≤ T
  xy : w.HD ≤ Y
  st : t ^ 2 ∈ Y
  size : Nat.card Y = 4 * Nat.card w.HD
  alt : Y = w.HN ∨ (2 * Nat.card Y = Nat.card w.HN ∧ t ∈ w.HN)
  cover : ∀ {A S}, Opt w.N (measure w.D) A S → w.HD < A → A ≤ Y → Y ≤ A
  ell : ∃ l ∈ Y, l ∈ w.M ∧ l ∉ w.HM

private theorem slice (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M) :
    ∃ t ∈ w.N, f t ^ 2 ≠ 1 ∧ ∃ Y T, Slice w t Y T := by
  obtain ⟨t,tn,o,Y,T,p,yj,ev,st,ct,xy,alt⟩ := mid d f ker
  have out : t ^ 2 ∉ w.M := fun a => o (by rw [← map_pow]; exact (ker _).mpr a)
  have lt : w.HD < Y := ⟨xy,fun a => out ((best w.D).left (a st)).1⟩
  have ox := (best w.D).enlarge (show w.D ≤ w.N from inf_le_right)
  obtain ⟨r,mono,lim⟩ := capacity d
  have ra : r w.HD < r Y := mono _ _ _ _ ox p lt
  have ri : r Y ≤ r w.HD + 1 ∧ Nat.card Y = 4 * Nat.card w.HD := by
    have z := minQ d
    have u := maxQ d
    rw [cardHN d] at z
    rcases alt with ⟨e,h⟩|⟨l,h⟩
    · rw [cardHN d] at h
      rw [width, if_pos h] at lim
      rw [e,cardHN d]
      exact ⟨lim,by omega⟩
    · obtain ⟨h,_⟩ := h
      have rb := mono _ _ _ _ p (Nopt d) l
      have gt : ¬ Nat.card w.HM ≤ 4 * Nat.card w.HD := by
        intro a
        rw [width,if_pos a] at lim
        omega
      rw [width,if_neg gt] at lim
      rw [cardHN d] at h
      have idx := Escape.card_index (upper d).1
      have div : w.HD.relIndex w.HM ∣ 8 := by
        obtain ⟨k,hk⟩ := (w.two.to_subgroup w.HM).index (w.HD.subgroupOf w.HM)
        change w.HD.relIndex w.HM = 2 ^ k at hk
        rw [hk] at idx ⊢
        have n := Nat.le_of_mul_le_mul_right (idx.le.trans u) Nat.card_pos
        exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          (show 2 ^ k ≤ 2 ^ 3 from n))
      have k : w.HD.relIndex w.HM = 8 := by
        have g : 4 < w.HD.relIndex w.HM := Nat.lt_of_mul_lt_mul_right
          (by rw [idx]; exact lt_of_not_ge gt)
        have hh := Nat.le_of_dvd (by decide : 0 < 8) div
        interval_cases w.HD.relIndex w.HM <;> first | rfl | contradiction
      rw [k] at idx
      omega
  have cov : ∀ {A S}, Opt w.N (measure w.D) A S → w.HD < A → A ≤ Y → Y ≤ A := by
    intro A S q a l
    by_contra b
    have k : r w.HD < r A := mono _ _ _ _ ox q a
    have g := mono _ _ _ _ q p ⟨l,b⟩
    omega
  have eidx : w.M.relIndex Y = 2 := by sorry




























































variable {t l x y : P}

-- Every direction of the even index-four cover has exactly the same
-- fixed subgroup; a larger fixed group would give an intermediate optimum.
private theorem fixed (s : Slice w t Y T) (hy : y ∈ Y) (out : y ∉ w.HD)
    (hx : x ∈ cdK w.D) (com : Commute y x) : x ∈ T := by
  let K := cdK w.D ⊓ centralizer ({y} : Set P)
  let A := Y ⊓ cen K
  have tk : T ≤ K := le_inf (reverse ((best w.D).enlarge inf_le_right)
    s.opt (nb d) s.xy) (fun z hz => mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (s.opt.cent hz) _ hy).symm)
  have xk : x ∈ K := ⟨hx,mem_centralizer_singleton_iff.mpr com.symm⟩
  by_contra no
  have lt : w.HD < A := by
    refine ⟨le_inf s.xy (le_centralizer_iff.mp
      (inf_le_left.trans (best w.D).cent)),fun a => out (a ⟨hy,?_⟩)⟩
    exact mem_centralizer_iff.mpr fun z hz => mem_centralizer_singleton_iff.mp hz.2
  have k : 2 * Nat.card T ≤ Nat.card K := step ⟨tk,fun h => no (h xk)⟩
  have p : Pair w.N A K := ⟨inf_le_left.trans s.opt.left,
    inf_le_left.trans ((best w.D).right.trans inf_le_right),
    le_centralizer_iff.mp (show A ≤ cen K from inf_le_right)⟩
  have q : Opt w.N (measure w.D) A K := by sorry























omit d in
private theorem centerK (X : Subgroup P) : V X ≤ cdK X :=
  Stationary.intoK inf_le_left
    (inf_le_right.trans (centralizer_le (best X).left))

private theorem generate (_s : Slice w t Y T) (lm : l ∈ w.M) (lo : l ∉ w.HM)
    (hx : x ∈ cdK w.M) (co : Commute l x) : x ∈ V w.M := by
  have idx : w.HM.relIndex w.M = 2 := by sorry













private theorem kernel (s : Slice w t Y T) : cdK w.M ⊓ T = V w.M := by sorry







private theorem kerfix (s : Slice w t Y T) (hy : y ∈ Y) (out : y ∉ w.HD)
    (hx : x ∈ cdK w.M) : Commute y x ↔ x ∈ V w.M :=
  ⟨fun h => (kernel d s).le ⟨hx,fixed d s hy out ((lower d).1 hx) h⟩,
    fun h => mem_centralizer_iff.mp (s.opt.cent ((kernel d s).ge h).2) _ hy⟩

private theorem vsize (s : Slice w t Y T) : Nat.card (cdK w.M) = 4 * Nat.card (V w.M) := by
  have k := (best w.D).eq.trans s.opt.eq.symm
  rw [s.size,mul_comm 4,mul_assoc] at k
  have e := Nat.eq_of_mul_eq_mul_left Nat.card_pos k
  have u : cdK w.M ⊔ T = cdK w.D := by sorry













omit d in
private def delta (M : Subgroup P) [M.Normal] (g : P) : cdK M →* P where
  toFun a := ⁅g, (a : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro a b
    have hb := (CD.bottomRule.inside_normal M).conj_mem b b.property g
    have h : Commute (a : P)⁻¹ ⁅g, (b : P)⁆ :=
      mem_centralizer_iff.mp ((best M).cent ((cdK M).mul_mem hb ((cdK M).inv_mem b.property)))
        _ (Stationary.val_pair M ((cdK M).inv_mem a.property))
    change ⁅g, (a : P) * b⁆ = ⁅g, (a : P)⁆ * ⁅g, (b : P)⁆
    rw [commutatorElement_def g (a : P), mul_assoc _ (a : P)⁻¹, h.eq]
    simp only [commutatorElement_def]
    group

omit d in
private theorem delta_mem (M : Subgroup P) [M.Normal] (g : P) (hx : x ∈ cdK M) :
    ⁅g,x⁆ ∈ cdK M :=
  mul_mem ((CD.bottomRule.inside_normal M).conj_mem _ hx g) (inv_mem hx)

private theorem range_size (s : Slice w t Y T) (hy : y ∈ Y) (out : y ∉ w.HD) :
    Nat.card (delta w.M y).range = 4 := by
  have eq : (delta w.M y).ker = (V w.M).subgroupOf (cdK w.M) := by sorry










omit d in
private theorem small_orbit (S : Subgroup P) (n : Nat.card S = 4)
    (g : P ≃* P) (m : ∀ z ∈ S, g z ∈ S)
    (eight : ∀ z ∈ S, g (g (g (g (g (g (g (g z))))))) = z)
    (hx : x ∈ S) : g (g x) = x := by
  by_contra h
  have h0 : x ≠ 1 := by intro a; simp [a] at h
  have h1 : g x ≠ x := fun a => h (by rw [a,a])
  have h3 : g (g (g x)) ≠ x := by
    intro a
    have k := eight x hx
    rw [a,a] at k
    exact h k
  let f : Fin 5 → S := ![⟨1,S.one_mem⟩,⟨x,hx⟩,⟨g x,m _ hx⟩,
    ⟨g (g x),m _ (m _ hx)⟩,⟨g (g (g x)),m _ (m _ (m _ hx))⟩]
  have inj : Function.Injective f := by sorry



























omit d in
private theorem compat {g : P ≃* P} (k : g (MulAut.conj y x) = MulAut.conj y (g x)) :
    g ⁅y,x⁆ = ⁅y,g x⁆ := by sorry




omit d in
private theorem compat' (a : Commute ⁅t,l⁆ (MulAut.conj l (MulAut.conj t x))) :
    MulAut.conj t ⁅l,x⁆ = ⁅l,MulAut.conj t x⁆ := by sorry








omit d in
private theorem compat2 (g z : P) :
    MulAut.conj g ⁅g ^ 2,z⁆ = ⁅g ^ 2,MulAut.conj g z⁆ := by sorry





omit d in
private theorem sq_conj (g z : P) :
    MulAut.conj g (MulAut.conj g z) = MulAut.conj (g ^ 2) z := by sorry



private theorem m2 (_s : Slice w t Y T) (h : x ∈ w.M) : x ^ 2 ∈ w.HM := by
  by_cases k : x ∈ w.HM
  · exact w.HM.pow_mem k 2
  have idx : w.HM.relIndex w.M = 2 := by sorry









private theorem betaV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t ^ 2,x⁆ ∈ V w.M := by
  have o : t ^ 2 ∉ w.HD := fun h => out ((best w.D).left h).1
  apply (kerfix d s s.st o (delta_mem _ _ hx)).mp
  let g := MulAut.conj t
  let S := (delta w.M (t ^ 2)).range
  have stable (z : P) (hz : z ∈ S) : g z ∈ S := by
    obtain ⟨b,rfl⟩ := hz
    refine ⟨⟨_,(CD.bottomRule.inside_normal w.M).conj_mem _ b.property t⟩,?_⟩
    exact (compat2 t b).symm
  have four : (t ^ 2) ^ 2 ∈ w.M := by
    obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
    exact (ker _).mp (by
      rw [map_pow,map_pow]
      exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _)
  have eighth := m2 d s four
  have eight (z : P) (hz : z ∈ S) : g (g (g (g (g (g (g (g z))))))) = z := by sorry


























omit d in
private theorem swap_delta {g h : P} (hx : x ∈ cdK w.M)
    (k : MulAut.conj g ⁅h,x⁆ = ⁅h,MulAut.conj g x⁆) :
    ⁅g,⁅h,x⁆⁆ = ⁅h,⁅g,x⁆⁆ := by sorry









private theorem commuteB (_s : Slice w t Y T) {g : P} (lm : l ∈ w.M)
    (hx : x ∈ cdK w.M) : MulAut.conj g ⁅l,x⁆ = ⁅l,MulAut.conj g x⁆ := by
  have h : ⁅g,l⁆ ∈ w.HM := by
    have j := CD.topRule.inside_normal w.M
    by_cases a : l ∈ w.HM
    · exact w.HM.mul_mem (j.conj_mem _ a g) (inv_mem a)
    have idx : w.HM.relIndex w.M = 2 := by sorry
















private theorem alphaU (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (lm : l ∈ w.M) (hx : x ∈ cdK w.M) : ⁅l,x⁆ ∈ w.U := by
  have o : t ^ 2 ∉ w.HD := fun h => out ((best w.D).left h).1
  have v : ⁅l,x⁆ ∈ V w.M := by
    apply (kerfix d s s.st o (delta_mem _ _ hx)).mp
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [swap_delta hx (commuteB d s (g := t^2) lm hx)]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (betaV d s out hx).2 _ lm)
  refine mem_B.mpr ⟨v.1,?_,v.2⟩
  have a : Commute l ⁅l,x⁆ := mem_centralizer_iff.mp v.2 _ lm
  have b : Commute (l ^ 2) x := mem_centralizer_iff.mp ((Mopt d).cent hx) _ (m2 d s lm)
  calc
    ⁅l,x⁆ ^ 2 = l * ⁅l,x⁆ * l⁻¹ * ⁅l,x⁆ := by rw [a.mul_inv_cancel,pow_two]
    _ = ⁅l ^ 2,x⁆ := by sorry

















omit d in
private theorem sq_delta {g : P} (hx : x ∈ cdK w.M) : ⁅g,x ^ 2⁆ = ⁅g,x⁆ ^ 2 :=
  map_pow (delta w.M g) (⟨x,hx⟩ : cdK w.M) 2

private theorem sqV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : x ^ 2 ∈ V w.M := by sorry






private theorem betaU (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t ^ 2,x⁆ ∈ w.U := by sorry







-- If [t,x] were outside the common kernel, both directions would move
-- it by the same nontrivial element, contradicting the third direction.
private theorem thetaV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t,x⁆ ∈ V w.M := by
  obtain ⟨l,ly,lm,lo⟩ := s.ell
  have a := alphaU d s out lm hx
  have b := betaU d s out hx
  have o : t ^ 2 ∉ w.HD := fun h => out ((best w.D).left h).1
  have y := delta_mem _ t hx
  have ka := swap_delta hx (commuteB d s (g := t) lm hx)
  have kb := swap_delta hx (compat2 t x)
  by_contra no
  have am : ⁅l,x⁆ ∉ w.R := by
    intro h
    exact no ((kerfix d s ly (fun i => lo ((upper d).1 i)) y).mp
      (commutatorElement_eq_one_iff_mul_comm.mp (ka.symm.trans
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (mem_centralizer_iff.mp (mem_B.mp h).2.2 _ (mem_top _))))))
  have bm : ⁅t^2,x⁆ ∉ w.R := by
    intro h
    exact no ((kerfix d s s.st o y).mp
      (commutatorElement_eq_one_iff_mul_comm.mp (kb.symm.trans
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (mem_centralizer_iff.mp (mem_B.mp h).2.2 _ (mem_top _))))))
  have k := same (uid d) a b am bm
  have z : Commute t (⁅l,x⁆ * ⁅t ^ 2,x⁆⁻¹) :=
    mem_centralizer_iff.mp (mem_B.mp k).2.2 _ (mem_top _)
  have eq : ⁅l,⁅t,x⁆⁆ = ⁅t ^ 2,⁅t,x⁆⁆ := by sorry












































omit d in
private def act (M : Subgroup P) [M.Normal] (g : P) (le : A ≤ cdK M) : A →* P :=
  (delta M g).comp (inclusion le)

omit d in
private theorem act_size {M : Subgroup P} [M.Normal] (g : P) (le : A ≤ cdK M) :
    Nat.card (act M g le).range = (centralizer ({g} : Set P)).relIndex A := by
  have e : (act M g le).ker = (centralizer ({g} : Set P)).subgroupOf A := by sorry







omit d in
private theorem norm_eq (hx : x ∈ cdK w.M) (g : P) :
    ⁅g,⁅g,x⁆ * x ^ 2⁆ = ⁅g ^ 2,x⁆ := by
  have i : Commute x (MulAut.conj g x) := mem_centralizer_iff.mp
    ((best w.M).cent ((CD.bottomRule.inside_normal w.M).conj_mem _ hx g))
      _ (Stationary.val_pair _ hx)
  have k : ⁅g,x⁆ * x ^ 2 = x * MulAut.conj g x := by sorry









private theorem normV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t,x⁆ * x ^ 2 ∈ V w.M :=
  mul_mem (thetaV d s out hx) (sqV d s out hx)

private theorem big (s : Slice w t Y T) (out : t ^ 2 ∉ w.M) :
    4 ≤ (centralizer ({t} : Set P)).relIndex (V w.M) := by sorry







private theorem regular (s : Slice w t Y T) (out : t ^ 2 ∉ w.M) :
    Y = w.HN ∧ T = cdK w.N ∧ w.D ≤ w.HN ∧ V w.M ≤ cdK w.N := by
  have vt : V w.M ≤ T := (kernel d s).ge.trans inf_le_right
  have eq : Y = w.HN := by
    rcases s.alt with a|⟨a,b⟩
    · exact a
    have e := s.opt.eq.trans (Nopt d).eq.symm
    rw [← a,mul_comm 2,mul_assoc] at e
    have z := Nat.eq_of_mul_eq_mul_left Nat.card_pos e
    have k : (cdK w.N).relIndex T = 2 := Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((Escape.card_index s.ct).trans z)
    have l : cdK w.N ≤ centralizer ({t} : Set P) :=
      fun x hx => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp ((Nopt d).cent hx) _ b).symm
    have n := (big d s out).trans ((relIndex_le_of_le_left l (rel_ne_zero _ _)).trans
      (relIndex_le_of_le_right vt (rel_ne_zero _ _)))
    rw [k] at n
    omega
  have e := le_antisymm (reverse (Nopt d) s.opt (nb d) eq.ge) s.ct
  have q := s.size
  rw [eq,cardHN d] at q
  have k := card_cut w.N w.HM
  rw [← relIndex_sup_right,d.plane,relIndex_top_right,w.indexN,q,mul_comm 4] at k
  have xx : w.HM ⊓ w.N ≤ w.HD :=
    (eq_of_le_of_card_ge (le_inf (upper d).1 ((best w.D).left.trans inf_le_right))
      (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) k).le).ge
  have lt : w.D ⊓ w.HN < w.D → False := by
    intro h
    have z := step (show w.D ⊓ w.HN < w.D from h)
    have l := s.ell
    obtain ⟨u,uy,um,uo⟩ := l
    have h' := step (show w.HD < w.D ⊓ w.HN from
      ⟨le_inf (best w.D).left (upper d).2,fun i =>
        uo ((upper d).1 (i ⟨⟨um,s.opt.left uy⟩,s.yj uy⟩))⟩)
    have a := card_cut w.HM w.D
    have b := relIndex_le_of_le_right (show w.D ≤ w.M from inf_le_left) (rel_ne_zero w.HM _)
    have i : w.D ⊓ w.HM ≤ w.HD := (le_inf inf_le_right
      (inf_le_left.trans (show w.D ≤ w.N from inf_le_right))).trans xx
    have c := (Nat.mul_le_mul (card_le_of_le i) (b.trans d.small))
    have n : 0 < Nat.card w.HD := Nat.card_pos
    omega
  have l : w.D ≤ w.HN := by sorry













































omit d in
private theorem vmem (e : X ≃* Y) (z : X) : (e z : P) ∈ V Y ↔ (z : P) ∈ V X := by sorry














omit d in
private theorem vcard (e : X ≃* Y) : Nat.card (V X) = Nat.card (V Y) := by
  have eq : send e (V X) = V Y := by sorry











omit d in
private theorem kmul (X : Subgroup P) {x y : P} (hx : x ∈ cdK X) (hy : y ∈ cdK X) :
    Commute x y := mem_centralizer_iff.mp ((best X).cent hy) _ (Stationary.val_pair _ hx)

private abbrev Z (w : Witness P) := V w.M ⊓ V w.N
variable (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
include s out

private theorem genN (tn : t ∈ w.N) :
    V w.M ⊔ V w.N = cdK w.N ∧ Nat.card (V w.M) = 4 * Nat.card (Z w) := by
  have vc := (regular d s out).2.2.2
  have zt : Z w ≤ centralizer ({t} : Set P) := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hx.2.2 _ tn).symm
  have k := (big d s out).trans (relIndex_le_of_le_left zt (rel_ne_zero _ _))
  have k' := (Nat.mul_le_mul_right _ k).trans
    (Escape.card_index (show Z w ≤ V w.M from inf_le_left)).le
  have e : Nat.card (cdK w.N) = 4 * Nat.card (V w.M) :=
    (CD.bottomRule.card_inside w.iso.some).symm.trans (vsize d s)
  have h := Stationary.prod_bound (V w.M) (V w.N)
  rw [← vcard w.iso.some] at h
  have l := sup_le vc (centerK w.N)
  have r : Nat.card (cdK w.N) ≤ Nat.card ↥(V w.M ⊔ V w.N) := by sorry




















private theorem all_beta (tn : t ∈ w.N) (hx : x ∈ V w.M) :
    ∃ b ∈ cdK w.M, ⁅t,x⁆ = ⁅t ^ 2,b⁆ := by
  have l : (delta w.M (t ^ 2)).range ≤ (act w.M t (centerK w.M)).range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,normV d s out a.property⟩,norm_eq a.property t⟩
  have e : (delta w.M (t ^ 2)).range = (act w.M t (centerK w.M)).range := by sorry















private theorem squareZ (tn : t ∈ w.N) (hx : x ∈ V w.M) : x ^ 2 ∈ Z w := by sorry









private abbrev F (w : Witness P) := w.U ⊔ Z w

omit d s out in
private theorem F_le (w : Witness P) : F w ≤ V w.M :=
  sup_le (fun _ hx => ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩) inf_le_left

omit d s out in
private theorem Vnormal (X : Subgroup P) [X.Normal] : (V X).Normal := by sorry










private theorem decomp (tn : t ∈ w.N) (hx : x ∈ cdK w.N) :
    ∃ v ∈ V w.M, ∃ z ∈ V w.N, v * z = x := by sorry




private theorem Findex (tn : t ∈ w.N) : (F w).relIndex (V w.M) = 2 := by
  have i : (Z w).relIndex w.U = 2 := by
    have e : Z w ⊓ w.U = w.R ⊓ w.U := by
      ext z
      constructor
      · intro h
        obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
        have odd : f t ^ 2 ≠ 1 := fun e => out ((ker _).mp (by rw [map_pow];exact e))
        exact ⟨mem_B.mpr ⟨mem_top _,(mem_B.mp h.2).2.1,
          move f ker odd h.1.1.2 (mem_centralizer_iff.mp h.1.2.2 _ tn)⟩,h.2⟩
      · intro h
        exact ⟨⟨F_le w (mem_sup_left h.2),(um d h.2).2,
          centralizer_le (show w.N ≤ ⊤ from le_top) (mem_B.mp h.1).2.2⟩,h.2⟩
    rw [← inf_relIndex_right,e,inf_relIndex_right,uid d]
  have := Vnormal w.M
  have := Vnormal w.N
  have k : (Z w).relIndex (F w) = 2 := by sorry
























private theorem rootF (hx : x ∈ V w.M) (hy : y ∈ V w.N) (eq : x ^ 2 = y ^ 2) :
    x ∈ F w := by
  have vc := (regular d s out).2.2.2
  have k := vc hx
  have m := centerK _ hy
  have a := (cdK w.N).mul_mem k ((cdK w.N).inv_mem m)
  have sd : x * y⁻¹ ∈ w.SD := by sorry


















omit s out d in
private theorem pow_transfer (e : X ≃* Y) (n : ℕ)
    (h : ∀ z ∈ cdK Y, ∃ y ∈ V Y, z ^ n = y ^ n) :
    ∀ x ∈ cdK X, ∃ v ∈ V X, x ^ n = v ^ n := by
  intro x hx
  let a : X := ⟨x,(best X).right hx⟩
  obtain ⟨v,hv,he⟩ := h _ ((Escape.rule_mem CD.bottomRule e a).mpr hx)
  let b : X := e.symm ⟨v,hv.1⟩
  have eb : e b = ⟨v,hv.1⟩ := e.apply_symm_apply _
  refine ⟨b,(vmem e b).mp (by rw [eb];exact hv),?_⟩
  have k : a ^ n = b ^ n := by sorry














-- If b² generates the missing coset of F in Z(M), coincidence of high
-- powers descends one step by transporting roots from cdK N to cdK M.
private theorem pow_down (tn : t ∈ w.N) {b : P} (hb : b ∈ cdK w.M)
    (outb : b ^ 2 ∉ F w) (n : ℕ)
    (p : ∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ (2 * (2*n)) = y ^ (2 * (2*n))) :
    ∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ (2*n) = y ^ (2*n) := by
  have q : ∀ z ∈ cdK w.N, ∃ y ∈ V w.N, z ^ (2 * (2*n)) = y ^ (2 * (2*n)) := by
    intro z hz
    obtain ⟨v,hv,a,ha,rfl⟩ := decomp d s out tn hz
    obtain ⟨y,hy,e⟩ := p v hv
    exact ⟨_,(V w.N).mul_mem hy ha,by
      rw [(kmul w.N ((regular d s out).2.2.2 hv) (centerK _ ha)).mul_pow,
        (kmul w.N (centerK _ hy) (centerK _ ha)).mul_pow,e]⟩
  obtain ⟨a,ha,e⟩ := pow_transfer w.iso.some _ q b hb
  rw [pow_mul b,pow_mul a] at e
  have W {z : P} (h : z ∈ F w) : ∃ y ∈ V w.N, z ^ (2*n) = y ^ (2*n) := by sorry





























private theorem powF (tn : t ∈ w.N) (hx : x ∈ cdK w.M) : x ^ 2 ∈ F w := by
  by_contra a
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp w.two
  have r (i : ℕ) : (∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ (2 * 2^i) = y ^ (2 * 2^i)) →
      ∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ 2 = y ^ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact fun h => ih (pow_down d s out tn hx a (2^i) h)
  have p : ∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ (2 * 2^k) = y ^ (2 * 2^k) := by sorry















private theorem bad (tn : t ∈ w.N) :
    ∃ b ∈ cdK w.M, ⁅t,b⁆ ∉ F w ∧ b ^ 2 ∉ Z w := by
  have ne : ¬ V w.M ≤ F w := by
    intro h
    have := Findex d s out tn
    rw [relIndex_eq_one.mpr h] at this
    contradiction
  obtain ⟨v,hv,no⟩ := SetLike.not_le_iff_exists.mp ne
  obtain ⟨b,hb,e⟩ := all_beta d s out tn hv
  have k := normV d s out hb
  have c : Commute t (v * (⁅t,b⁆ * b ^ 2)⁻¹) := by
    let i : cdK w.M := ⟨v,centerK _ hv⟩
    let j : cdK w.M := ⟨_,centerK _ k⟩
    have h : delta w.M t i = delta w.M t j := e.trans (norm_eq hb t).symm
    have q : delta w.M t (i*j⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
    exact commutatorElement_eq_one_iff_mul_comm.mp q
  have v' := (V w.M).mul_mem hv ((V w.M).inv_mem k)
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := fun e => out ((ker _).mp (by rw [map_pow];exact e))
  have z : v * (⁅t,b⁆ * b ^ 2)⁻¹ ∈ Z w := ⟨v',
    (Nopt d).right ((regular d s out).2.2.2 v'),
    centralizer_le (show w.N ≤ ⊤ from le_top) (move f ker odd v'.2 c)⟩
  have o : ⁅t,b⁆ ∉ F w := by sorry






























private theorem alphaZ (lm : l ∈ w.M) (hx : x ∈ cdK w.M) : ⁅l,x⁆ ∈ Z w := by
  have h := mem_B.mp (alphaU d s out lm hx)
  have co : Commute t ⁅l,x⁆ := by sorry











private theorem invol (tn : t ∈ w.N) : ∃ b ∈ cdK w.M, b ^ 2 = 1 ∧ b ∉ V w.M := by
  have n : ¬ w.U ≤ w.R := by sorry























private theorem central_root (tn : t ∈ w.N) (hx : x ∈ cdK w.M) (hz : x ^ 2 ∈ Z w) :
    ∃ v ∈ V w.M, x ^ 2 = v ^ 2 := by
  let A : Subgroup P :=
    { carrier := {b | b ∈ cdK w.M ∧ b ^ 2 ∈ Z w}
      one_mem' := ⟨one_mem _,by rw [one_pow]; exact one_mem _⟩
      mul_mem' := by
        rintro a b ⟨ha,h⟩ ⟨hb,k⟩
        exact ⟨mul_mem ha hb,by rw [(kmul _ ha hb).mul_pow]; exact mul_mem h k⟩
      inv_mem' := by
        rintro b ⟨hb,k⟩
        exact ⟨inv_mem hb,by rw [inv_pow];exact inv_mem k⟩ }
  obtain ⟨b,hb,_,bo⟩ := bad d s out tn
  obtain ⟨u,hu,e,o⟩ := invol d s out tn
  have ua : u ∈ A := ⟨hu,by rw [e];exact one_mem _⟩
  have va : V w.M ≤ A := fun _ h => ⟨centerK _ h,squareZ d s out tn h⟩
  have lt : A < cdK w.M := ⟨fun _ h => h.1,fun i => bo (i hb).2⟩
  have i : (V w.M).relIndex A = 2 := by sorry





























private theorem contradiction (tn : t ∈ w.N) : False := by
  obtain ⟨b,hb,notF,_⟩ := bad d s out tn
  have v := thetaV d s out hb
  have c := (regular d s out).2.2.2 v
  have y := (regular d s out).2.2.2 (sqV d s out hb)
  let e := w.iso.some
  obtain ⟨a,ha⟩ := e.surjective ⟨t,tn⟩
  obtain ⟨x,hx⟩ := e.surjective ⟨_,(Nopt d).right c⟩
  obtain ⟨q,hq⟩ := e.surjective ⟨_,(Nopt d).right y⟩
  have p : x ^ 2 = ⁅a,q⁆ := by
    apply e.injective
    rw [map_pow,hx,map_commutatorElement,ha,hq]
    apply w.N.subtype_injective
    rw [map_pow,map_commutatorElement]
    exact (sq_delta hb).symm
  have z : (x : P) ^ 2 ∈ Z w := by sorry



























end O4.Small

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, equal weight, q = 4 and D = L;
L2/leaf_O4_review.md §4(b) for e = 1. -/
theorem leaf_O4_equalSmall (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalSmall w) : False := by sorry






namespace MixedTwo

open Subgroup L10 Stationary
variable {X Y A T C E Z : Subgroup P} {m n : ℕ} {w : Witness P}

private theorem measure_eq (X : Subgroup P) : O4.measure X = Stationary.val X := by
  have eq : Stationary.val X = CD.weight (CD.greatest X) := by sorry









private theorem bound (X : Subgroup P) : Bound X (Stationary.val X) :=
  fun _ _ h => (pair h.left h.right h.cent).1

private theorem best (X : Subgroup P) : Opt X (Stationary.val X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, kcomm _⟩, rfl⟩

private theorem greatest (p : Opt X (Stationary.val X) A T) : A ≤ cdH X :=
  ((pair p.left p.right p.cent).2 p.eq.ge).1

private theorem anti (b : Bound X m) (p : Opt X m A T) (q : Opt X m C E)
    (h : A ≤ C) : E ≤ T := by sorry






private theorem twice {A X : Subgroup P} (h : A < X) : Nat.card A * 2 ≤ Nat.card X := by sorry




private theorem two_cosets (idx : A.relIndex X = 2) {x y : P}
    (hx : x ∈ X) (nx : x ∉ A) (hy : y ∈ X) (ny : y ∉ A) : x * y ∈ A := by sorry








private theorem narrow (hb : w.b = 1) (bd : Bound (⊤ : Subgroup P) (Stationary.val w.D))
    (p : Opt w.M (Stationary.val w.D) A T) (l : w.HD ≤ A)
    (idx : w.HD.relIndex A = 2) : False := by
  have k := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have t := (anti (fun _ _ h => bd ⟨h.left.trans le_top, h.right.trans le_top, h.cent⟩)
    k p l).trans (CD.bottomRule.inside_le _)
  have ne : ¬ A ≤ w.HD := fun le => by
    have := relIndex_eq_one.mpr le
    omega
  obtain ⟨x, hx, out⟩ := SetLike.not_le_iff_exists.mp ne
  obtain ⟨G, hg, xg⟩ := w.covered x
  have ag : A ≤ G := by sorry

























-- Meeting a chain with H_D costs at most two strict steps: the complementary
-- joins in M have indices 1, 4, or 8 over H_D, never 2.
private def level (D A : Subgroup P) : ℕ :=
  if D.relIndex A = 1 then 0 else if D.relIndex A = 4 then 1 else 2

private theorem levels (hb : w.b = 1) (bd : Bound (⊤ : Subgroup P) (Stationary.val w.D))
    (card : Nat.card w.HM = Nat.card w.HD * 8)
    (p : Opt w.M (Stationary.val w.D) A T) :
    w.HD.relIndex A = 1 ∨ w.HD.relIndex A = 4 ∨ w.HD.relIndex A = 8 := by sorry






















private theorem project (hb : w.b = 1) (bd : Bound (⊤ : Subgroup P) (Stationary.val w.D))
    (card : Nat.card w.HM = Nat.card w.HD * 8)
    (s : Chain w.M (Stationary.val w.D) A T n C E) :
    ∃ i, Chain w.M (Stationary.val w.D) (A ⊓ w.HD) (T ⊔ cdK w.D) i
      (C ⊓ w.HD) (E ⊔ cdK w.D) ∧ n ≤ i + level w.HD C := by
  have bm : Bound w.M (Stationary.val w.D) :=
    fun _ _ h => bd ⟨h.left.trans le_top, h.right.trans le_top, h.cent⟩
  have cut {A T : Subgroup P} (p : Opt w.M (Stationary.val w.D) A T) :=
    (p.flip.join ((best w.D).flip.enlarge inf_le_left) bm).flip
  induction s with
  | start p => exact ⟨0, .start (cut p), Nat.zero_le _⟩
  | @step j C E Y Z s p inc dec ih =>
    obtain ⟨i, t, hi⟩ := ih
    have h := relIndex_le_of_le_right inc.le (rel_ne_zero w.HD _)
    have lev : level w.HD C ≤ level w.HD Y ∧
        (level w.HD C = level w.HD Y → w.HD.relIndex C = w.HD.relIndex Y) := by
      have a := levels hb bd card s.ends.2
      have b := levels hb bd card p
      unfold level
      rcases a with a | a | a <;> rcases b with b | b | b <;> simp [a, b] at h ⊢
    have l := inf_le_inf_right w.HD inc.le
    rcases l.eq_or_lt with eq | lt
    · have eq' : Z ⊔ cdK w.D = E ⊔ cdK w.D :=
        le_antisymm (sup_le_sup_right dec _) (anti bm (cut p) t.ends.2 eq.ge)
      have a : level w.HD C < level w.HD Y := by sorry

































private theorem reverseChain (s : Chain X m A T n C E) :
    Chain X m E C n T A := by sorry










private theorem restrictChain (s : Chain X m A T n C E) (l : C ≤ Y) (r : T ≤ Y) :
    Chain Y m A T n C E := by
  have cut {A T : Subgroup P} (p : Opt X m A T) (a : A ≤ Y) (t : T ≤ Y) :
      Opt Y m A T := ⟨⟨a, t, p.cent⟩, p.eq⟩
  have endLe {n : ℕ} {C E : Subgroup P} (s : Chain X m A T n C E) : E ≤ T := by sorry











-- A three-step chain in N above H_D and its dual add six steps. Transport
-- to M and cut on both sides; at most four steps are lost, which would
-- produce arbitrarily long chains in D.
private theorem noThree (hb : w.b = 1) (bd : Bound (⊤ : Subgroup P) (Stationary.val w.D))
    (card : Nat.card w.HM = Nat.card w.HD * 8)
    (j : Opt w.N (Stationary.val w.D) w.HN (cdK w.N))
    (p : Opt w.N (Stationary.val w.D) A T)
    (q : Opt w.N (Stationary.val w.D) C E)
    (a : w.HD < A) (b : A < C) (d : C < w.HN) : False := by
  have bn : Bound w.N (Stationary.val w.D) :=
    fun _ _ h => bd ⟨h.left.trans le_top, h.right.trans le_top, h.cent⟩
  have add {A T C E : Subgroup P} {n : ℕ}
      (s : Chain w.N (Stationary.val w.D) A T n C E) (l : C ≤ w.HD) :=
    let i := l.trans_lt a
    ((s.step p i (anti bn s.ends.2 p i.le)).step q b (anti bn p q b.le)).step
      j d (anti bn q j d.le)
  have grow : ∀ k : ℕ, ∃ n A T C E, Chain w.D (Stationary.val w.D) A T n C E ∧ k ≤ n := by
    intro k
    induction k with
    | zero => exact ⟨_, _, _, _, _, .start (best _), le_rfl⟩
    | succ k ih =>
      obtain ⟨n, A, T, C, E, s, le⟩ := ih
      have sa := add (s.enlarge (show w.D ≤ w.N from inf_le_right)) (greatest s.ends.2)
      have sb := add (reverseChain sa) (greatest s.ends.1.flip)
      have sm := sb.send w.iso.some.symm
      obtain ⟨i, si, hi⟩ := project hb bd card sm
      obtain ⟨u, su, hu⟩ := project hb bd card (reverseChain si)
      have sd := restrictChain (Y := w.D) su (inf_le_right.trans (CD.topRule.inside_le _))
        (sup_le (inf_le_right.trans (CD.topRule.inside_le _)) (CD.bottomRule.inside_le _))
      have two (A : Subgroup P) : level w.HD A ≤ 2 := by sorry



































private structure Data (w : Witness P) : Prop where
  bd : Bound (⊤ : Subgroup P) (Stationary.val w.D)
  j : Opt w.N (Stationary.val w.D) w.HN (cdK w.N)
  ix : w.HD = w.HM ⊓ w.HN
  ch : Nat.card w.HM = Nat.card w.HD * 8
  cj : Nat.card w.HN = Nat.card w.HD * 8
  ce : Nat.card (cdK w.D) = Nat.card (cdK w.N) * 8
  il : w.HD.relIndex (w.HN ⊓ w.D) = 2
  ub : w.U ≤ cdK w.D
  ck : cdK w.N ≤ cdK w.D

private theorem setup (plane : w.HM ⊔ w.N = ⊤) (h : O4.equalMixedTwo w) : Data w := by
  have eq := h.1
  unfold O4.equalWeight at eq
  rw [measure_eq, measure_eq] at eq
  have bd := bound (⊤ : Subgroup P)
  rw [eq] at bd
  have opt {Y : Subgroup P} (l : w.D ≤ Y) :
      Opt Y (Stationary.val w.D) (cdH Y) (cdK Y) :=
    ⟨(best Y).toPair, le_antisymm (bd ((best Y).enlarge le_top).toPair)
      (bound Y ((best w.D).enlarge l).toPair)⟩
  have m := opt (Y := w.M) inf_le_left
  have j := opt (Y := w.N) inf_le_right
  have left {Y : Subgroup P} (l : w.D ≤ Y) : w.HD ≤ cdH Y :=
    ((pair (show w.HD ≤ Y from (best w.D).left.trans l)
      ((best w.D).right.trans l) (best w.D).cent).2 (opt l).eq.le).1
  have right {Y : Subgroup P} (l : w.D ≤ Y) : cdK Y ≤ cdK w.D :=
    anti bd ((best w.D).enlarge le_top) ((opt l).enlarge le_top) (left l)
  have bm := right (Y := w.M) inf_le_left
  have cn := right (Y := w.N) inf_le_right
  have q := ((m.flip.enlarge le_top).join (j.flip.enlarge le_top) bd).flip
  have ix : w.HD = w.HM ⊓ w.HN := le_antisymm (le_inf (left inf_le_left) (left inf_le_right))
    (greatest ⟨⟨inf_le_inf m.left j.left, (sup_le bm cn).trans (best w.D).right, q.cent⟩, q.eq⟩)
  have dh : w.D.relIndex w.HM = 4 := by
    unfold Witness.D
    rw [inf_comm, rel_inf_of_le m.left, ← relIndex_sup_right, plane, relIndex_top_right, w.indexN]
  have dj : w.D.relIndex w.HN = 4 := by
    rw [← relIndex_sup_right]
    exact h.2.1
  have a : w.HD.relIndex (w.HM ⊓ w.D) = 2 := by rw [ix]; exact h.2.2
  have ch : Nat.card w.HM = Nat.card w.HD * 8 := by
    have e := card_idx (show w.HD ≤ w.HM ⊓ w.D from
      le_inf (left (Y := w.M) inf_le_left) (best w.D).left)
    rw [a] at e
    have z := card_cut w.D w.HM
    rw [dh, ← e] at z
    exact z.symm.trans (by ring)
  have cj := (CD.topRule.card_inside w.iso.some).symm.trans ch
  have ce : Nat.card (cdK w.D) = Nat.card (cdK w.N) * 8 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.HD))
    rw [(best w.D).eq, ← j.eq, cj, mul_assoc, mul_comm 8]
  have il : w.HD.relIndex (w.HN ⊓ w.D) = 2 := by sorry
















































private theorem oddLift (c : w.Branch 1 1) (h : O4.equalMixedTwo w)
    (f : P →* Four) (hf : Function.Surjective f) (hk : ∀ x, f x = 1 ↔ x ∈ w.M) :
    ∃ t ∈ w.HN, f t ^ 2 ≠ 1 := by
  have cyclic : w.HN ⊔ w.D = w.N := by
    rcases w.imageN_cases c.full with le | eq | eq
    · have a := h.2.1
      unfold Witness.imageN at a
      rw [sup_eq_right.mpr le, relIndex_eq_one.mpr le_rfl] at a
      contradiction
    · exact eq
    · exact (show False from by have := h.2.1; omega).elim
  have gen : w.M ⊔ w.HN = ⊤ := by sorry























private theorem movedU (c : w.Branch 1 1) (a : Data w) (f : P →* Four)
    (hk : ∀ x, f x = 1 ↔ x ∈ w.M) {t : P} (odd : f t ^ 2 ≠ 1) :
    ∃ u ∈ w.U, t * u ≠ u * t ∧ t ^ 2 * u = u * t ^ 2 := by
  have moves : ∃ v ∈ w.U, MulAut.conj t v ≠ v := by
    by_contra! fixed
    have ur : w.U ≤ w.R := by
      intro u hu
      let L := centralizer ({u} : Set P)
      have ml : w.M ≤ L := fun x hx =>
        mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (mem_B.mp hu).2.2 x hx)
      have tl : t ∈ L := by
        apply mem_centralizer_singleton_iff.mpr
        have he := fixed u hu
        rw [MulAut.conj_apply] at he
        exact mul_inv_eq_iff_eq_mul.mp he
      refine mem_B.mpr ⟨mem_top _, (mem_B.mp hu).2.1, mem_centralizer_iff.mpr ?_⟩
      intro y _
      apply mem_centralizer_singleton_iff.mp
      have lift (z : P) (hz : z ∈ L) (he : f y = f z) : y ∈ L := by
        apply (L.mul_mem_cancel_right (L.inv_mem hz)).mp
        exact ml ((hk _).mp (by rw [map_mul, map_inv, he, mul_inv_cancel]))
      rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
        b = 1 ∨ b = a ∨ b = a ^ 2 ∨ b = a ^ 3) (f t) (f y) odd with h0 | h1 | h2 | h3
      · exact ml ((hk _).mp h0)
      · exact lift _ tl h1
      · exact lift _ (L.pow_mem tl 2) (by rw [map_pow, h2])
      · exact lift _ (L.pow_mem tl 3) (by rw [map_pow, h3])
    have uw : w.U ≤ w.W := fun u hu => mem_B.mpr
      ⟨((best w.D).right (a.ub hu)).2, (mem_B.mp hu).2.1,
        centralizer_le (show (w.N : Set P) ⊆ ↑(⊤ : Subgroup P) from
          fun _ _ => mem_top _) (mem_B.mp (ur hu)).2.2⟩
    have wr := (eq_of_le_of_card_ge uw (centerRule.card_inside w.iso.some).ge).ge.trans ur
    have hr := c.rank.1
    unfold Witness.r at hr
    rw [relIndex_eq_one.mpr wr] at hr
    exact (by decide : Nat.log 2 1 ≠ 1) hr
  let g := MulAut.conj t
  have mem {x : P} (hx : x ∈ w.U) : g x ∈ w.U :=
    (centerRule.inside_normal w.M).conj_mem x hx t
  have sq {x : P} (hx : x ∈ w.U) : x * x = 1 := by
    rw [← pow_two]; exact (mem_B.mp hx).2.1
  have four (x : P) (hx : x ∈ w.U) : g (g (g (g x))) = x := by
    have tm : (t ^ 2) ^ 2 ∈ w.M := (hk _).mp (by
      rw [map_pow, map_pow]; exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _)
    have h : MulAut.conj ((t ^ 2) ^ 2) x = x := by
      rw [MulAut.conj_apply]
      exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (mem_B.mp hx).2.2 _ tm)
    simpa only [pow_two, map_mul, MulAut.mul_apply] using h
  by_contra! no
  have fix {x : P} (hx : x ∈ w.U) (h : g (g x) = x) : g x = x := by
    have h' : MulAut.conj (t ^ 2) x = x := by
      rw [pow_two, map_mul, MulAut.mul_apply]; exact h
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h'
    change MulAut.conj t x = x
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact Classical.byContradiction fun ne => no x hx ne h'
  obtain ⟨x, hx, ne⟩ := moves
  have r := fix (w.U.mul_mem (mem (mem hx)) hx) (by
    rw [map_mul, map_mul, four x hx]
    exact mem_centralizer_iff.mp (mem_B.mp (mem (mem hx))).2.2 _ (mem_B.mp hx).1)
  rw [map_mul] at r
  have ss : g (g (g x * x)) = g x * x := by
    rw [map_mul, map_mul]
    calc
      _ = g (g x) * g (g (g x)) := mem_centralizer_iff.mp
        (mem_B.mp (mem (mem (mem hx)))).2.2 _ (mem_B.mp (mem (mem hx))).1 |>.symm
      _ = g (g x) * (g (g (g x)) * g x) * g x := by
        rw [mul_assoc, mul_assoc, sq (mem hx), mul_one]
      _ = g x * x := by sorry











































































private theorem evenPair (a : Data w) (c : w.Branch 1 1)
    (f : P →* Four) (hk : ∀ x, f x = 1 ↔ x ∈ w.M)
    {t : P} (ht : t ∈ w.HN) (odd : f t ^ 2 ≠ 1) :
    ∃ F : Subgroup P, Opt w.N (Stationary.val w.D) (w.HN ⊓ even f) F ∧
      F ≤ cdK w.D ∧ cdK w.N ≤ F ∧ (cdK w.N).relIndex F = 2 ∧
      F.relIndex (cdK w.D) = 4 := by
  obtain ⟨u, hu, moved, fixed⟩ := movedU c a f hk odd
  let A := w.HN ⊓ even f
  let F := cdK w.D ⊓ centralizer (A : Set P)
  have cu : u ∈ centralizer (A : Set P) := by
    apply mem_centralizer_iff.mpr
    intro x hx
    have ev : f x ^ 2 = 1 := hx.2
    rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → b ^ 2 = 1 →
      b = 1 ∨ b = a ^ 2) (f t) (f x) odd ev with hx | hx
    · exact mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ ((hk _).mp hx)
    · let L := centralizer ({u} : Set P)
      have l : t ^ 2 ∈ L := mem_centralizer_singleton_iff.mpr fixed
      have xmem : x * (t ^ 2)⁻¹ ∈ w.M := (hk _).mp
        (by rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
      apply mem_centralizer_singleton_iff.mp
      exact (L.mul_mem_cancel_right (L.inv_mem l)).mp (mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ xmem))
  have lt : cdK w.N < F := by
    refine ⟨le_inf a.ck (a.j.cent.trans (centralizer_le inf_le_left)), ?_⟩
    intro h
    exact moved (mem_centralizer_iff.mp (a.j.cent (h ⟨a.ub hu, cu⟩)) _ ht)
  have half : Nat.card A * 2 = Nat.card w.HN := by
    have idx : (even f).relIndex w.HN = 2 := by
      apply relIndex_eq_two_iff.mpr
      refine ⟨t, ht, fun x _ => ?_⟩
      change Xor (f (x * t) ^ 2 = 1) (f x ^ 2 = 1)
      rw [map_mul]
      exact (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
        Xor ((b * a) ^ 2 = 1) (b ^ 2 = 1)) _ _ odd
    rw [← idx]; exact card_cut _ _
  have p : Pair w.N A F :=
    ⟨inf_le_left.trans a.j.left, inf_le_left.trans ((best w.D).right.trans inf_le_right),
      inf_le_right⟩
  have e : Nat.card A * (Nat.card (cdK w.N) * 2) = Stationary.val w.D := by sorry


















































private theorem coverFixed (hb : w.b = 1) (a : Data w)
    (p : Opt w.N (Stationary.val w.D) A T) (l : T ≤ cdK w.D) (i : T.relIndex (cdK w.D) = 4)
    (d : w.HD ≤ A) (j : A < w.HN)
    {x : P} (hx : x ∈ A) (nx : x ∉ w.HD) :
    cdK w.D ⊓ centralizer ({x} : Set P) = T := by
  let S := cdK w.D ⊓ centralizer ({x} : Set P)
  have ts : T ≤ S := le_inf l fun y hy =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (p.cent hy) _ hx).symm
  refine le_antisymm ?_ ts
  by_contra out
  have lt : T < S := ⟨ts, out⟩
  let Y := A ⊓ centralizer (S : Set P)
  have y : w.HD < Y := by
    refine ⟨le_inf d (le_centralizer_iff.mp (inf_le_left.trans (kcomm w.D))), ?_⟩
    exact fun h => nx (h ⟨hx, mem_centralizer_iff.mpr fun _ hy =>
      mem_centralizer_singleton_iff.mp hy.2⟩)
  have ps : Pair w.N Y S := ⟨inf_le_left.trans p.left,
    inf_le_left.trans ((best w.D).right.trans inf_le_right),
    le_centralizer_iff.mp inf_le_right⟩
  have q : Opt w.N (Stationary.val w.D) Y S := by sorry





























private abbrev diff (x y : P) := MulAut.conj x y * y⁻¹

omit [Finite P] in
private theorem diff_eq (x y : P) : diff x y = 1 ↔ x * y = y * x := by sorry


private theorem commE (w : Witness P) {x y : P} (hx : x ∈ cdK w.D) (hy : y ∈ cdK w.D) :
    x * y = y * x := mem_centralizer_iff.mp (kcomm w.D hy) _ (val_pair _ hx)

private theorem conjE (w : Witness P) (x : P) {y : P} (hy : y ∈ cdK w.D) :
    MulAut.conj x y ∈ cdK w.D := (CD.bottomRule.inside_normal w.D).conj_mem _ hy _

private theorem diffE (w : Witness P) (x : P) {y : P} (hy : y ∈ cdK w.D) :
    diff x y ∈ cdK w.D := (cdK w.D).mul_mem (conjE w x hy) ((cdK w.D).inv_mem hy)

private theorem diff_mul (w : Witness P) (x : P) {y z : P} (hy : y ∈ cdK w.D)
    (hz : z ∈ cdK w.D) : diff x (y * z) = diff x y * diff x z := by sorry





private def diffHom (w : Witness P) (x : P) : cdK w.D →* P where
  toFun y := diff x y
  map_one' := by simp [diff]
  map_mul' y z := diff_mul w x y.property z.property

private theorem commDiff (w : Witness P) {x y z : P} (hz : z ∈ cdK w.D)
    (eq : MulAut.conj x (MulAut.conj y z) = MulAut.conj y (MulAut.conj x z)) :
    diff x (diff y z) = diff y (diff x z) := by sorry











private theorem diff_card (w : Witness P) (x : P) :
    Nat.card (diffHom w x).range = (cdK w.D ⊓ centralizer ({x} : Set P) : Subgroup P).relIndex
      (cdK w.D) := by
  have h : (diffHom w x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK w.D) := by sorry









-- A permutation of a group of order four fixing the identity, with
-- eighth power one, has square one.
private theorem orbit {S : Subgroup P} (card : Nat.card S = 4) (g : P ≃* P)
    (stable : ∀ y ∈ S, g y ∈ S) (y : P) (hy : y ∈ S)
    (eight : g (g (g (g (g (g (g (g y))))))) = y) : g (g y) = y := by
  classical
  by_contra ne
  have a : g y ≠ y := fun h => ne (by rw [h, h])
  have b : g (g (g y)) ≠ y := by
    intro h
    rw [h, h] at eight
    exact ne eight
  have u : y ≠ 1 := fun e => a (by rw [e, map_one])
  have u₁ : g y ≠ 1 := mt g.map_eq_one_iff.mp u
  have u₂ : g (g y) ≠ 1 := mt g.map_eq_one_iff.mp u₁
  have u₃ : g (g (g y)) ≠ 1 := mt g.map_eq_one_iff.mp u₂
  have a₁ : g (g y) ≠ g y := fun h => a (g.injective h)
  have a₂ : g (g (g y)) ≠ g (g y) := fun h => a₁ (g.injective h)
  have b₁ : g (g (g y)) ≠ g y := fun h => ne (g.injective h)
  let F : Finset P := {g (g (g y)), g (g y), g y, y, 1}
  have sub : ↑F ⊆ (S : Set P) := by
    intro x hx
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact stable _ (stable _ (stable _ hy))
    · exact stable _ (stable _ hy)
    · exact stable _ hy
    · exact hy
    · exact S.one_mem
  have size : F.card = 5 := by
    simp [F, Finset.card_insert_of_notMem, a₂, b₁, b, u₃, a₁, ne, u₂, a, u₁, u]
  have lower := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
  have e : Nat.card (↥(↑F : Set P)) = 5 := by sorry



































omit [Finite P] in
private theorem squareConj (x y : P) :
    MulAut.conj (x ^ 2) y = MulAut.conj x (MulAut.conj x y) := by sorry



private theorem fixHD (w : Witness P) {x y : P} (hx : x ∈ w.HD) (hy : y ∈ cdK w.D) :
    MulAut.conj x y = y := by sorry




private theorem agree (w : Witness P) {x y z : P}
    (h : x⁻¹ * y ∈ w.HD) (hz : z ∈ cdK w.D) :
    MulAut.conj x z = MulAut.conj y z := by sorry






private theorem action (w : Witness P) {t l : P} {F : Subgroup P}
    (ht : t ∈ w.HN) (t8 : ((t ^ 2) ^ 2) ^ 2 ∈ w.HD) (l2 : l ^ 2 ∈ w.HD)
    (tl : ∀ x ∈ cdK w.D, MulAut.conj t (MulAut.conj l x) =
      MulAut.conj l (MulAut.conj t x))
    (ci : (cdK w.N).relIndex F = 2)
    (fi : F.relIndex (cdK w.D) = 4)
    (fs : cdK w.D ⊓ centralizer ({t ^ 2} : Set P) = F)
    (fl : cdK w.D ⊓ centralizer ({l} : Set P) = F)
    (fb : cdK w.D ⊓ centralizer ({l⁻¹ * t ^ 2} : Set P) = F) : False := by
  let s := t ^ 2
  let g := MulAut.conj t
  have fixed {u : P} (h : cdK w.D ⊓ centralizer ({u} : Set P) = F)
      {x : P} (hx : x ∈ cdK w.D) : diff u x = 1 ↔ x ∈ F := by
    rw [diff_eq, ← h, mem_inf, mem_centralizer_singleton_iff, and_iff_right hx, eq_comm]
  have cs : Nat.card (diffHom w s).range = 4 := by
    rw [diff_card, show cdK w.D ⊓ centralizer ({s} : Set P) = F from fs, fi]
  have ts (y : P) : g (MulAut.conj s y) = MulAut.conj s (g y) := by
    simp only [s, g, squareConj]
  have stable (y : P) (hy : y ∈ (diffHom w s).range) : g y ∈ (diffHom w s).range := by
    obtain ⟨x, rfl⟩ := hy
    refine ⟨⟨g x, conjE w t x.property⟩, ?_⟩
    change diff s (g x) = g (diff s x)
    rw [diff, diff, map_mul, map_inv, ts]
  have sf {x : P} (hx : x ∈ cdK w.D) : diff s x ∈ F := by
    apply (fixed fs (diffE w s hx)).mp
    rw [diff, squareConj, mul_inv_eq_one]
    apply orbit cs g stable (diff s x) ⟨⟨x, hx⟩, rfl⟩
    have h := fixHD w t8 (diffE w s hx)
    simpa only [squareConj, g] using h
  have sl {x : P} (hx : x ∈ cdK w.D) :
      MulAut.conj s (MulAut.conj l x) = MulAut.conj l (MulAut.conj s x) := by
    rw [show s = t ^ 2 from rfl, squareConj, squareConj, tl x hx, tl _ (conjE w t hx)]
  have lf {x : P} (hx : x ∈ cdK w.D) : diff l x ∈ F := by
    apply (fixed fs (diffE w l hx)).mp
    rw [commDiff w hx (sl hx)]
    exact (fixed fl (diffE w s hx)).mpr (sf hx)
  have sq {x : P} (hx : x ∈ cdK w.D) : x * x ∈ F := by
    have h := (fixed fl (diffE w l hx)).mpr (lf hx)
    rw [diff, mul_inv_eq_one, diff, map_mul, map_inv, ← squareConj, fixHD w l2 hx] at h
    apply (fixed fl ((cdK w.D).mul_mem hx hx)).mp
    rw [diff_mul w _ hx hx]
    have h' : (diff l x)⁻¹ = diff l x := by
      unfold diff
      rw [mul_inv_rev, inv_inv]
      exact h
    exact inv_eq_iff_mul_eq_one.mp h'
  have tc {x : P} (hx : x ∈ cdK w.N) : diff t x = 1 :=
    (diff_eq _ _).mpr (mem_centralizer_iff.mp (kcomm w.N hx) _ ht)
  have same {x y : P} (hx : x ∈ F) (hy : y ∈ F) (nx : diff t x ≠ 1)
      (ny : diff t y ≠ 1) : diff t x = diff t y := by
    have h := tc (two_cosets ci hx (fun h => nx (tc h)) (F.inv_mem hy)
      (fun h => ny (tc ((cdK w.N).inv_mem_iff.mp h))))
    have le : F ≤ cdK w.D := fs.ge.trans inf_le_left
    have g' : diff t (x * y⁻¹) = diff t x * (diff t y)⁻¹ := by
      change (diffHom w t) ((⟨x, le hx⟩ : cdK w.D) * (⟨y, le hy⟩ : cdK w.D)⁻¹) =
        (diffHom w t) ⟨x, le hx⟩ * ((diffHom w t) ⟨y, le hy⟩)⁻¹
      rw [map_mul, map_inv]
    rw [g', mul_inv_eq_one] at h
    exact h
  have tf {x : P} (hx : x ∈ cdK w.D) : diff t x ∈ F := by
    by_contra h
    have a := commDiff w hx (ts x)
    have b := commDiff w hx (tl x hx)
    have ha : diff t (diff s x) ≠ 1 := by
      rw [a]; exact mt (fixed fs (diffE w t hx)).mp h
    have hb : diff t (diff l x) ≠ 1 := by
      rw [b]; exact mt (fixed fl (diffE w t hx)).mp h
    have eq := same (sf hx) (lf hx) ha hb
    rw [a, b] at eq
    change MulAut.conj s (diff t x) * (diff t x)⁻¹ =
      MulAut.conj l (diff t x) * (diff t x)⁻¹ at eq
    apply h
    apply (fixed fb (diffE w t hx)).mp
    rw [diff, mul_inv_eq_one, map_mul MulAut.conj l⁻¹ (t ^ 2),
      map_inv MulAut.conj l, MulAut.mul_apply]
    exact (MulAut.conj l).symm_apply_eq.mpr (mul_right_cancel eq)
  have factor {x : P} (hx : x ∈ cdK w.D) :
      ∃ y ∈ F, diff s x = diff t y := by
    refine ⟨g x * x, ?_, ?_⟩
    · have h := F.mul_mem (tf hx) (sq hx)
      rw [diff, mul_assoc, inv_mul_cancel_left] at h
      exact h
    · unfold diff
      rw [show s = t ^ 2 from rfl, squareConj, map_mul, mul_inv_rev]
      change g (g x) * x⁻¹ = g (g x) * g x * (x⁻¹ * (g x)⁻¹)
      rw [commE w ((cdK w.D).inv_mem hx) ((cdK w.D).inv_mem (conjE w t hx)),
        ← mul_assoc, mul_inv_cancel_right]
  have uniq (x : P) (hx : x ∈ (diffHom w s).range) (y : P) (hy : y ∈ (diffHom w s).range)
      (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    change diff s a ≠ 1 at nx
    change diff s b ≠ 1 at ny
    change diff s a = diff s b
    obtain ⟨x, hx, ex⟩ := factor a.property
    obtain ⟨y, hy, ey⟩ := factor b.property
    rw [ex] at nx ⊢
    rw [ey] at ny ⊢
    exact same hx hy nx ny
  classical
  let f : (diffHom w s).range → Bool := fun x => decide ((x : P) = 1)
  have inj : Function.Injective f := by sorry


















































































































private theorem finish (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (h : O4.equalMixedTwo w) : False := by
  have a := setup plane h
  obtain ⟨f, hf, hk⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨t, ht, odd⟩ := oddLift c h f hf hk
  obtain ⟨F, p, fe, _, ci, fi⟩ := evenPair a c f hk ht odd
  let A := w.HN ⊓ even f
  have de : w.D ≤ even f := by
    intro x hx
    change f x ^ 2 = 1
    rw [(hk _).mpr hx.1, one_pow]
  have d : w.HD ≤ A := le_inf (a.ix.le.trans inf_le_right) ((best w.D).left.trans de)
  have j : A < w.HN := ⟨inf_le_left, fun le => odd (le ht).2⟩
  have fixed {x : P} (hx : x ∈ A) (nx : x ∉ w.HD) :
      cdK w.D ⊓ centralizer ({x} : Set P) = F :=
    coverFixed hb a p fe fi d j hx nx
  have out : ¬ w.HN ⊓ w.D ≤ w.HD := fun le =>
    (by decide : (2 : ℕ) ≠ 1) (a.il.symm.trans (relIndex_eq_one.mpr le))
  obtain ⟨l, hl, nl⟩ := SetLike.not_le_iff_exists.mp out
  have la : l ∈ A := ⟨hl.1, de hl.2⟩
  have ts : t ^ 2 ∈ A := ⟨w.HN.pow_mem ht _, by
    change f (t ^ 2) ^ 2 = 1
    rw [map_pow]
    exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _⟩
  have nt : t ^ 2 ∉ w.HD := fun ht' => odd (by
    rw [← map_pow]; exact (hk _).mpr ((best w.D).left ht').1)
  have nb : l⁻¹ * t ^ 2 ∉ w.HD := by
    intro hx
    have m := ((best w.D).left hx).1
    apply odd
    rw [← map_pow]
    exact (hk _).mpr ((w.M.mul_mem_cancel_left (w.M.inv_mem hl.2.1)).mp m)
  have t4 : (t ^ 2) ^ 2 ∈ w.HN ⊓ w.D :=
    ⟨w.HN.pow_mem ts.1 _, (hk _).mp (by rw [map_pow]; exact ts.2),
      w.N.pow_mem (a.j.left ts.1) _⟩
  have t8 : ((t ^ 2) ^ 2) ^ 2 ∈ w.HD := by
    by_cases hm : (t ^ 2) ^ 2 ∈ w.HD
    · exact w.HD.pow_mem hm _
    rw [pow_two]
    exact two_cosets a.il t4 hm t4 hm
  have l2 : l ^ 2 ∈ w.HD := by rw [pow_two]; exact two_cosets a.il hl nl hl nl
  have tl (x : P) (hx : x ∈ cdK w.D) :
      MulAut.conj t (MulAut.conj l x) = MulAut.conj l (MulAut.conj t x) := by
    have hn : (w.HN ⊓ w.D : Subgroup P).Normal := by
      letI := CD.topRule.inside_normal w.N
      infer_instance
    have h' : t⁻¹ * l * t ∈ w.HN ⊓ w.D := by
      simpa only [inv_inv] using hn.conj_mem _ hl t⁻¹
    have n' : t⁻¹ * l * t ∉ w.HD := by
      intro e
      have r := (CD.topRule.inside_normal w.D).conj_mem _ e t
      apply nl
      simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using r
    have r := two_cosets a.il ((w.HN ⊓ w.D : Subgroup P).inv_mem hl)
      (fun e => nl (w.HD.inv_mem_iff.mp e)) h' n'
    have eq : (t * l)⁻¹ * (l * t) ∈ w.HD := by sorry





























































end MixedTwo

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, no equal weight with a = 2, j = 4. -/
theorem leaf_O4_equalMixedTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalMixedTwo w) : False := by sorry



/- Rather than invoke the class-two exclusion after comparing third terms,
   compare the actions on the two CD bottoms directly. For index two the
   intersection of the M-bottom with N is exactly Z(M). -/
namespace O4Two

open Subgroup Stationary
open scoped commutatorElement

variable {w : Witness P} {A E X : Subgroup P}

private theorem measure_eq (X : Subgroup P) : O4.measure X = val X := by sorry






private theorem two_gap (w : Witness P) {a b : ℕ} (h : a < b)
    (ha : ∃ i : ℕ, a = 2^i) (hb : ∃ i : ℕ, b = 2^i) : 2 * a ≤ b := by sorry







private theorem card_pow (w : Witness P) (A E : Subgroup P) :
    ∃ i : ℕ, Nat.card A * Nat.card E = 2^i := by sorry





private theorem line_top (hb : w.b = 1) {G : Subgroup P} (hg : w.Intermediate G) :
    cdH G ≤ w.HN := by sorry






private theorem one_side (hb : w.b = 1) (he : E ≤ w.N) (hc : comm A E) :
    Nat.card A * Nat.card E ≤ val w.N := by
  by_cases h : A ≤ w.N
  · exact (pair h he hc).1
  obtain ⟨x, hx, out⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨G, hg, xg⟩ := w.covered x
  have gn := (line_top hb hg).trans (CD.topRule.inside_le _)
  have mm : val G ≤ val w.N :=
    (pair gn ((val_pair G).trans gn) (kcomm G)).1
  have lt : Nat.card ↥(A ⊓ G) * Nat.card E < val w.N := by sorry



















-- Joining with the optimal pair of N reduces the ambient bound to pairs
-- having one coordinate in N.
private theorem ambient (hb : w.b = 1) : val (⊤ : Subgroup P) ≤ val w.N := by sorry


















private theorem bottom_full (c : w.Branch 1 1) (hb : w.b = 1)
    (h : O4.strictWeight w) : cdK w.M ⊔ w.N = ⊤ := by
  have eq : val w.M = val w.N := congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some)
    (CD.bottomRule.card_inside w.iso.some)
  have m : L10.Opt ⊤ (val w.N) w.HM (cdK w.M) := ⟨⟨le_top, le_top, kcomm _⟩, eq⟩
  have n : L10.Opt ⊤ (val w.N) w.HN (cdK w.N) := ⟨⟨le_top, le_top, kcomm _⟩, rfl⟩
  have bound : L10.Bound ⊤ (val w.N) :=
    fun _ _ p => (pair p.left p.right p.cent).1.trans (ambient hb)
  have k := m.flip.join n.flip bound
  by_contra ne
  have sub : cdK w.M ≤ w.N := by
    by_contra out
    have hg : w.Intermediate (cdK w.M ⊔ w.N) :=
      ⟨⟨le_sup_right, fun l => out (le_sup_left.trans l)⟩, lt_top_iff_ne_top.mpr ne⟩
    have gn := (line_top hb hg).trans (CD.topRule.inside_le _)
    have mm := (pair gn ((val_pair _).trans gn) (kcomm _)).1
    have p := pair (sup_le le_sup_left ((CD.bottomRule.inside_le w.N).trans le_sup_right))
      ((show w.HM ⊓ w.HN ≤ w.N from inf_le_right.trans (CD.topRule.inside_le _)).trans
        (show w.N ≤ cdK w.M ⊔ w.N from le_sup_right)) k.cent
    exact out (le_sup_left.trans (((p.2 (mm.trans k.eq.ge)).1).trans gn))
  have d : w.HM ⊓ w.HN ≤ w.D :=
    le_inf (inf_le_left.trans (CD.topRule.inside_le _)) (inf_le_right.trans (CD.topRule.inside_le _))
  have q := pair (sup_le sub (CD.bottomRule.inside_le w.N)) (d.trans inf_le_right) k.cent
  have l := (q.2 k.eq.ge).1
  have cn : cdK w.N ≤ w.HM ⊓ w.HN := by sorry








































private abbrev Z (X : Subgroup P) := X ⊓ centralizer (X : Set P)

private theorem z_le (X : Subgroup P) : Z X ≤ cdK X :=
  intoK inf_le_left (inf_le_right.trans (centralizer_le (CD.topRule.inside_le X)))

private theorem z_send {Y : Subgroup P} (e : X ≃* Y) (x : X) :
    (e x : P) ∈ Z Y ↔ (x : P) ∈ Z X := by
  have iff (H : Subgroup P) (y : H) : (y : P) ∈ Z H ↔ y ∈ center H := by sorry














private theorem rule_send {Y : Subgroup P} (r : Rule) (e : X ≃* Y) (x : X) :
    (e x : P) ∈ r.inside Y ↔ (x : P) ∈ r.inside X := by
  have iff (H : Subgroup P) (y : H) : (y : P) ∈ r.inside H ↔ y ∈ r.obj H := by sorry








private def zr : Rule where
  obj G _ _ := center G
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv, mem_center_iff, mem_center_iff]
    constructor
    · intro h x
      obtain ⟨z,rfl⟩ := e.surjective x
      simpa using congrArg e (h z)
    · intro h x
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, h]

private theorem zr_eq (X : Subgroup P) : zr.inside X = Z X := by sorry









private theorem z_card (w : Witness P) : Nat.card (Z w.M) = Nat.card (Z w.N) := by sorry



private theorem checkW (c : w.Branch 1 1) {x : P} (hx : x ∈ centralizer (w.W : Set P)) :
    x ∈ w.N := by sorry





private theorem zm_in (c : w.Branch 1 1) : Z w.M ≤ w.D := fun _ hx =>
  ⟨hx.1, checkW c (centralizer_le (c.safe.trans inf_le_left) hx.2)⟩

private theorem center_bot (c : w.Branch 1 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) : cdK w.M ⊓ w.N = Z w.M := by
  have out : ¬ w.W ≤ w.HM := by sorry

















private theorem two_cover {T : Subgroup P} (le : T ≤ X)
    (h : ∀ x ∈ X, x ∉ T → ∀ y ∈ X, y ∉ T → y * x⁻¹ ∈ T) :
    T.relIndex X ≤ 2 := by sorry









private theorem zrank (c : w.Branch 1 1) :
    w.R ≤ w.U ∧ w.R.relIndex w.U = 2 ∧ w.R ≤ w.W ∧ w.R.relIndex w.W = 2 := by
  have rw' : w.R ≤ w.W := by sorry


















private theorem prod_two {Y : Subgroup P} (hi : Y.relIndex X = 2)
    {x y : P} (hx : x ∈ X) (xn : x ∉ Y) (hy : y ∈ X) (yn : y ∉ Y) :
    x * y⁻¹ ∈ Y := by sorry







private theorem sq_fix (c : w.Branch 1 1) {u : P} (hu : u ∈ w.U) (x : P) :
    Commute (x^2) u := by
  by_cases hr : u ∈ w.R
  · exact mem_centralizer_iff.mp (mem_B.mp hr).2.2 _ (mem_top _)
  have n : x * u * x⁻¹ ∉ w.R := by sorry













private theorem even_bot (c : w.Branch 1 1) {x : P} (hx : x ∈ cdK w.N) :
    x^2 ∈ w.M := by
  have ud : w.U ≤ w.D := (show w.U ≤ Z w.M from
    fun _ h => ⟨(mem_B.mp h).1, (mem_B.mp h).2.2⟩).trans (zm_in c)
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  have fix (u : P) (hu : u ∈ w.U) (y : P) (hy : y^2 ∈ w.M) : Commute y u := by
    have cp : ∀ a ∈ w.M, Commute a u := fun _ h =>
      mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ h
    have cy := (kf _).mpr hy
    rw [map_pow] at cy
    by_cases ym : y ∈ w.M
    · exact cp y ym
    obtain ⟨t,ht,ho⟩ := w.square_outside c.full
    have t2 : f t ^ 2 ≠ 1 := by rw [← map_pow]; exact mt (kf _).mp ho
    have m : y * (t^2)⁻¹ ∈ w.M := (kf _).mp (by
      rw [map_mul, map_inv, map_pow]
      exact (by decide : ∀ a b : Four, a^2 = 1 → a ≠ 1 → b^2 ≠ 1 → a * (b^2)⁻¹ = 1)
        _ _ cy (mt (kf _).mp ym) t2)
    simpa using (cp _ m).mul_left (sq_fix c hu t)
  have uj : w.U ≤ w.HN := by
    intro u hu
    let A := cdK w.N ⊓ centralizer ({u} : Set P)
    have i : A.relIndex (cdK w.N) ≤ 2 := by
      apply two_cover inf_le_left
      intro a ha an b hb bn
      have h (y : P) (hy : y ∈ cdK w.N) (n : y ∉ A) : f y ^ 2 ≠ 1 := by
        rw [← map_pow]
        exact fun e => n ⟨hy,mem_centralizer_singleton_iff.mpr (fix u hu _ ((kf _).mp e))⟩
      exact ⟨(cdK w.N).mul_mem hb ((cdK w.N).inv_mem ha),mem_centralizer_singleton_iff.mpr
        (fix u hu _ ((kf _).mp (by
          rw [map_pow, map_mul, map_inv]
          exact (by decide : ∀ a b : Four, a^2 ≠ 1 → b^2 ≠ 1 → (b*a⁻¹)^2 = 1)
            _ _ (h a ha an) (h b hb bn))))⟩
    exact strict inf_le_left i (ud hu).2 (mem_centralizer_iff.mpr fun _ h =>
      mem_centralizer_singleton_iff.mp h.2)
  by_contra out
  have odd : f x ^ 2 ≠ 1 := by rw [← map_pow]; exact mt (kf _).mp out
  have ru : w.U ≤ w.R := by sorry




















































private theorem even_split {v : P} (ht : v ∈ w.N) (ho : v ∉ w.M) (hv : v^2 ∈ w.M)
    {y : P} (hy : y ∈ w.N) (e : y^2 ∈ w.M) :
    y ∈ w.D ∨ y*v⁻¹ ∈ w.D := by sorry












-- Fixing an even lift would fix at least half the bottom on its line.
private theorem no_fix (c : w.Branch 1 1) (hb : w.b = 1) (he : O4.e w = 2)
    {v : P} (ht : v ∈ w.N) (ho : v ∉ w.M) (hv : v^2 ∈ w.M)
    {x : P} (hx : x ∈ cdK w.M) (co : Commute v x) : x ∈ w.N := by
  obtain ⟨G,hg,xg⟩ := w.covered x
  have k := line_eq w c.toSafe c.rank.1.ge hg
  have sub : cdK G ≤ cdK w.N := k.2.2.1
  let A := cdK G ⊓ centralizer ({x} : Set P)
  have fix : ∀ y ∈ w.HM, Commute y x := fun _ hy => mem_centralizer_iff.mp (kcomm _ hx) _ hy
  have choice (y : P) (hy : y ∈ cdK G) :
      ∃ d ∈ w.D, Commute (d⁻¹ * y) x := by
    rcases even_split ht ho hv (CD.bottomRule.inside_le _ (sub hy)) (even_bot c (sub hy)) with h|h
    · exact ⟨y,h,by simp⟩
    exact ⟨_,h,by simpa [mul_assoc] using co⟩
  have i : A.relIndex (cdK G) ≤ 2 := by
    apply two_cover inf_le_left
    intro a ha an b hb' bn
    obtain ⟨d,hd,p⟩ := choice a ha
    obtain ⟨e,hel,q⟩ := choice b hb'
    have nd : d ∉ w.HM := fun h => an ⟨ha,mem_centralizer_singleton_iff.mpr
      (by simpa using ((fix _ h).mul_left p).eq)⟩
    have ne : e ∉ w.HM := fun h => bn ⟨hb',mem_centralizer_singleton_iff.mpr
      (by simpa using ((fix _ h).mul_left q).eq)⟩
    have ed := prod_two (show w.HM.relIndex w.M = 2 from he) hel.1 ne hd.1 nd
    have dn : d⁻¹ * e ∈ w.HM := by
      have : w.HM.Normal := CD.topRule.inside_normal _
      simpa [mul_assoc] using this.conj_mem _ ed d⁻¹
    have ax : Commute (a⁻¹ * b) x := by sorry



































private abbrev I (w : Witness P) := Z w.M ⊓ Z w.N

private theorem middle (full : cdK w.M ⊔ w.N = ⊤) : Z w.N ⊓ w.HM ≤ I w := by
  intro x hx
  have mem : x ∈ w.D := ⟨CD.topRule.inside_le w.M hx.2,hx.1.1⟩
  have cm : w.M ≤ centralizer ({x} : Set P) := by sorry











private theorem boundI (c : w.Branch 1 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) : (I w).relIndex (Z w.N) ≤ 4 := by
  have sub : I w ≤ w.M ⊓ Z w.N := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have i := relIndex_le_of_le_left (middle full) (rel_ne_zero _ (w.M ⊓ Z w.N))
  rw [inf_comm (Z w.N) w.HM, rel_inf_of_le (X := w.HM)
    (show w.M ⊓ Z w.N ≤ Z w.N from inf_le_right)] at i
  have j := relIndex_le_of_le_right (show w.M ⊓ Z w.N ≤ w.M from inf_le_left)
    (rel_ne_zero w.HM _)
  have k : (w.M ⊓ Z w.N).relIndex (Z w.N) ≤ 2 := by sorry
















private theorem zg (c : w.Branch 1 1) (hb : w.b = 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) {G : Subgroup P} (hg : w.Intermediate G) : Z G = I w := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have xn : x ∈ Z w.N :=
      ⟨checkW c (centralizer_le ((centerRule.inside_le _).trans hg.1.le) hx.2),
        centralizer_le hg.1.le hx.2⟩
    have xm : x ∈ w.M := by
      by_contra out
      obtain ⟨y,hy,yn⟩ := SetLike.exists_of_lt hg.1
      obtain ⟨b,hb',n,hn,rfl⟩ := mem_sup_of_normal_right.mp
        (show y ∈ cdK w.M ⊔ w.N by rw [full]; exact mem_top _)
      have bg := (G.mul_mem_cancel_right (hg.1.le hn)).mp hy
      exact yn (w.N.mul_mem (no_fix c hb he xn.1 out (even_bot c (z_le _ xn)) hb'
        (mem_centralizer_iff.mp hx.2 _ bg).symm) hn)
    have i : (G ⊓ cdK w.M).relIndex (cdK w.M) ≤ 2 := by sorry


























private theorem forth (w : Witness P) (x : P) : (x^2)^2 ∈ w.M := by sorry



private theorem inI (c : w.Branch 1 1) {t : P} (ho : t^2 ∉ w.M)
    {x : P} (hx : x ∈ Z w.M) (co : Commute t x) : x ∈ I w := by
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := by rw [← map_pow]; exact mt (kf _).mp ho
  refine ⟨hx, (zm_in c hx).2, mem_centralizer_iff.mpr ?_⟩
  intro y _
  obtain ⟨n,hn⟩ : ∃ n : ℕ, f y = f t ^ n := by sorry
















private theorem kcomm' {x y : P} (hx : x ∈ cdK X) (hy : y ∈ cdK X) : Commute x y :=
  mem_centralizer_iff.mp (kcomm _ hy) _ (val_pair _ hx)

private theorem dif_mem (h : cdK w.M ⊓ w.N = Z w.M) {b : P} (hb : b ∈ cdK w.M)
    (x : P) : ⁅x,b⁆ ∈ Z w.M :=
  h.le ⟨(cdK w.M).mul_mem ((CD.bottomRule.inside_normal w.M).conj_mem _ hb x)
    ((cdK w.M).inv_mem hb), (Escape.old w _ _).2⟩

private theorem bsq (h : cdK w.M ⊓ w.N = Z w.M) {b : P} (hb : b ∈ cdK w.M) :
    b^2 ∈ Z w.M := by sorry




private theorem dif_mul (h : cdK w.M ⊓ w.N = Z w.M) {a b : P}
    (ha : a ∈ cdK w.M) (hb : b ∈ cdK w.M) (t : P) :
    ⁅t,a*b⁆ = ⁅t,a⁆ * ⁅t,b⁆ := by sorry




private theorem norm_eq (h : cdK w.M ⊓ w.N = Z w.M) {b : P}
    (hb : b ∈ cdK w.M) (t : P) :
    ⁅t^2,b⁆ = ⁅t,⁅t,b⁆ * b^2⁆ := by sorry




private def act (h : cdK w.M ⊓ w.N = Z w.M) (a : A ≤ cdK w.M) (x : P) :
    A →* P where
  toFun b := ⁅x, (b : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' b d := dif_mul h (a b.property) (a d.property) x

private theorem act_card (h : cdK w.M ⊓ w.N = Z w.M) (a : A ≤ cdK w.M) (x : P) :
    Nat.card (act h a x).range = (centralizer ({x} : Set P) ⊓ A).relIndex A := by
  have e : (act h a x).ker = (centralizer ({x} : Set P)).subgroupOf A := by sorry








private structure Data (w : Witness P) (t : P) : Prop where
  branch : w.Branch 1 1
  e : O4.e w = 2
  nt : t ∈ w.N
  odd : t^2 ∉ w.M
  ker : cdK w.M ⊓ w.N = Z w.M
  center : ∀ G, w.Intermediate G → Z G = I w
  rank : (I w).relIndex (Z w.M) = 4
  idx : (Z w.M).relIndex (cdK w.M) = 4
  fix : ∀ x ∈ Z w.M, Commute (t^2) x
  onto : ∀ x ∈ Z w.M, ∃ b ∈ cdK w.M, ⁅t,x⁆ = ⁅t^2,b⁆

-- The difference for t² factors through the difference for t on Z(M).
-- The first image has order at least four and the second at most four.
private theorem setup (c : w.Branch 1 1) (hb : w.b = 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) {t : P} (ht : t ∈ w.N) (ho : t^2 ∉ w.M) :
    Data w t := by
  have h := center_bot c he full
  have eq : (centralizer ({t} : Set P) ⊓ Z w.M) = I w := by
    refine le_antisymm (fun x hx => inI c ho hx.2
      (mem_centralizer_singleton_iff.mp hx.1).symm) ?_
    exact fun x hx => ⟨mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp hx.2.2 _ ht).symm,hx.1⟩
  let S := centralizer ({t^2} : Set P) ⊓ cdK w.M
  have sub : S ≤ Z w.M := fun _ hx => h.le ⟨hx.2,no_fix c hb he (w.N.pow_mem ht _) ho
    (forth w t) hx.2 (mem_centralizer_singleton_iff.mp hx.1).symm⟩
  have low : (Z w.M).relIndex (cdK w.M) = 4 := by
    rw [← h, inf_comm, inf_relIndex_right, ← relIndex_sup_right, full, relIndex_top_right, w.indexN]
  have high : (I w).relIndex (Z w.M) ≤ 4 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := I w))
    rw [N12.index_card inf_le_left,z_card,← N12.index_card (show I w ≤ Z w.N from inf_le_right)]
    exact Nat.mul_le_mul_right _ (boundI c he full)
  have incl : (act h le_rfl (t^2)).range ≤ (act h (z_le _) t).range := by
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨_,(Z w.M).mul_mem (dif_mem h b.property t) (bsq h b.property)⟩,
      (norm_eq h b.property t).symm⟩
  have ranks := card_le_of_le incl
  rw [act_card,act_card,eq] at ranks
  have i := relIndex_le_of_le_left sub (rel_ne_zero _ (cdK w.M))
  rw [low] at i
  have r := le_antisymm high (i.trans ranks)
  have s : S = Z w.M := by sorry







































private abbrev small (w : Witness P) := w.U ⊔ I w

private theorem u_le (w : Witness P) : w.U ≤ Z w.M :=
  fun _ hx => ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩

private theorem small_le (w : Witness P) : small w ≤ Z w.M := sup_le (u_le _) inf_le_left

private theorem split_small {x : P} (hx : x ∈ small w) :
    ∃ u ∈ w.U, ∃ i ∈ I w, u*i = x := by sorry




private theorem small_sq {x : P} (hx : x ∈ Z w.M) :
    x ∈ small w ↔ ∃ z ∈ I w, z^2 = x^2 := by sorry












private def cpow (n : ℕ) : Rule where
  obj G _ _ := closure {x | ∃ z ∈ center G, z^n = x}
  transport := by
    intro G H _ _ _ _ e
    rw [MonoidHom.map_closure]
    congr 1
    have he : (center G).map e.toMonoidHom = center H := zr.transport e
    rw [← he]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨e y,mem_map_of_mem _ hy,(map_pow e y n).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y^n,⟨y,hy,rfl⟩,map_pow e.toMonoidHom y n⟩

private theorem cpow_le (n : ℕ) : (cpow n).inside X ≤ A ↔ ∀ z ∈ Z X, z^n ∈ A := by sorry












private theorem pow_transfer {Y : Subgroup P} (e : X ≃* Y) (r : Rule) {n : ℕ}
    (h : ∀ x ∈ r.inside X, x^n = 1) : ∀ y ∈ r.inside Y, y^n = 1 := by sorry








namespace Data

variable {t : P} (a : Data w t)
include a

private theorem sqI {x : P} (hx : x ∈ Z w.M) : x^2 ∈ I w := by sorry





private theorem even {x y : P} (hx : x ∈ Z w.M) (hy : y ∈ w.N) (hy' : y^2 ∈ w.M) :
    Commute y x := by sorry






private theorem bot : Z w.M ≤ cdK w.N := by
  have m := (zm_in a.branch).trans inf_le_right
  by_cases all : ∀ y ∈ w.HN, y^2 ∈ w.M
  · exact intoK m (fun x hx => mem_centralizer_iff.mpr fun y hy =>
      a.even hx (CD.topRule.inside_le _ hy) (all _ hy))
  push Not at all
  obtain ⟨y,hy,ho⟩ := all
  have sub : cdK w.N ⊓ Z w.M ≤ I w := fun x hx =>
    inI a.branch ho hx.2 (mem_centralizer_iff.mp (kcomm _ hx.1) _ hy)
  let L := w.HN ⊓ centralizer (Z w.M : Set P)
  have i : L.relIndex w.HN ≤ 2 := by
    obtain ⟨f,_,hf⟩ := quotient_map w.M w.cyclic.some
    have fx (x : P) (hx : x ∈ w.HN) (hn : x ∉ L) : f x ^ 2 ≠ 1 := by sorry






































private theorem decomposition : cdK w.N = Z w.M ⊔ Z w.N := by sorry









private theorem idx_small : (small w).relIndex (Z w.M) = 2 := by
  have r := zrank a.branch
  have e : I w ⊓ w.U = w.R := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have k : I w ≤ centralizer (↑(w.M ⊔ w.N) : Set P) :=
        L12.cent_join (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      rw [a.branch.full] at k
      exact mem_B.mpr ⟨mem_top _,(mem_B.mp hx.2).2.1,k hx.1⟩
    · exact fun _ hx => ⟨⟨u_le _ (r.1 hx),(mem_B.mp (r.2.2.1 hx)).1,
        (mem_B.mp (r.2.2.1 hx)).2.2⟩,r.1 hx⟩
  have : w.U.Normal := centerRule.inside_normal _
  have i := relIndex_mul_relIndex (I w) (small w) (Z w.M) le_sup_right (small_le _)
  have j : (I w).relIndex (small w) = 2 := by sorry


















private theorem large : ∃ x ∈ Z w.M, x ∉ small w := by sorry






private theorem splitC {x : P} (hx : x ∈ cdK w.N) :
    ∃ y ∈ Z w.M, ∃ z ∈ Z w.N, y*z = x := by sorry





private theorem cap {n : ℕ} (h : ∀ x ∈ Z w.M, x^n = 1) :
    ∀ b ∈ cdK w.M, b^n = 1 := by sorry








-- A square from the bottom cannot represent the non-involution direction
-- in the centre. Otherwise the last nonzero powers of all centres agree.
private theorem sq_small {b : P} (hb : b ∈ cdK w.M) : b^2 ∈ small w := by
  classical
  by_contra out
  obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp w.two
  have ex : ∃ k : ℕ, ∀ x ∈ Z w.M, x^(2^k) = 1 :=
    ⟨m,fun x _ => by rw [← hm]; exact pow_card_eq_one'⟩
  generalize hk : Nat.find ex = k
  have h := Nat.find_spec ex
  rw [hk] at h
  have pos : 1 < k := by
    by_contra! low
    have e : (b^2)^2 = 1 := by
      have eq := h _ (bsq a.ker hb)
      interval_cases k
      · simp at eq; rw [eq,one_pow]
      · exact eq
    exact out ((small_sq (bsq a.ker hb)).mpr ⟨1,one_mem _,by rw [e,one_pow]⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have kill : (b^2)^(2^k) = 1 := by
    rw [← pow_mul, ← pow_succ']
    exact a.cap h _ hb
  let r := cpow (2^k)
  have reps (x : P) (hx : x ∈ Z w.M) : ∃ z ∈ I w, z^(2^k) = x^(2^k) := by
    have rep {y : P} (hy : y ∈ small w) : ∃ z ∈ I w, z^(2^k) = y^(2^k) := by
      obtain ⟨z,hz,e⟩ := (small_sq (small_le w hy)).mp hy
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨z,hz,by rw [pow_succ',pow_mul,pow_mul,e]⟩
    by_cases sm : x ∈ small w
    · exact rep sm
    obtain ⟨z,hz,e⟩ := rep (prod_two a.idx_small hx sm (bsq a.ker hb) out)
    rw [(kcomm' (z_le _ hx) (z_le _ (bsq a.ker hb))).inv_right.mul_pow,
      inv_pow,kill,inv_one,mul_one] at e
    exact ⟨z,hz,e⟩
  have sub (Y : Subgroup P) (hy : I w ≤ Z Y) : r.inside w.M ≤ r.inside Y := by
    apply (cpow_le _).mpr
    intro x hx
    obtain ⟨z,hz,e⟩ := reps _ hx
    rw [← e]
    exact (cpow_le _).mp le_rfl _ (hy hz)
  have eq := eq_of_le_of_card_ge (sub w.N inf_le_right) (r.card_inside w.iso.some).ge
  have nz : r.inside w.M ≠ ⊥ := by sorry


















































-- The norm of b is [t,b] b². Since b² is small and the norms span
-- Z(M) modulo the common centre, some difference [t,b] is not small.
private theorem direction : ∃ b ∈ cdK w.M, ⁅t,b⁆ ∉ small w := by
  obtain ⟨x,hx,out⟩ := a.large
  obtain ⟨b,hb,e⟩ := a.onto x hx
  refine ⟨b,hb,fun bad => out ?_⟩
  let v := ⁅t,b⁆ * b^2
  have hv : v ∈ small w := mul_mem bad (a.sq_small hb)
  have z : x*v⁻¹ ∈ Z w.M := (Z w.M).mul_mem hx ((Z w.M).inv_mem (small_le w hv))
  have p : ⁅t,x⁆ = ⁅t,v⁆ := e.trans (norm_eq a.ker hb t)
  have co : Commute t (x*v⁻¹) := by sorry















private theorem mcomm {x b : P} (hx : x ∈ w.M) (hb : b ∈ cdK w.M) :
    ⁅x,b⁆ ∈ I w := by
  have wh : ¬ w.W ≤ w.HM := by
    intro h
    have l : cdK w.M ≤ Z w.M := fun _ k =>
      a.ker.le ⟨k,checkW a.branch (centralizer_le h (kcomm _ k))⟩
    have := a.idx
    rw [relIndex_eq_one.mpr l] at this
    contradiction
  have fill := L12.fills (CD.topRule.inside_le w.M) a.e
    (a.branch.safe.trans inf_le_left) wh
  have : w.HM.Normal := CD.topRule.inside_normal _
  obtain ⟨u,hu,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (fill.ge hx)
  have k : ⁅u*y,b⁆ ∈ w.W := by sorry



















-- Pull the cyclic-side squares back along the kernel isomorphism. The
-- preimage of a square from the centre, or of a displacement on the
-- cyclic-side bottom, lies in the common centre.
private theorem pull_square (e : w.M ≃* w.N) (z : w.N) (hz : (z : P) ∈ Z w.N) :
    (e.symm (z^2) : P) ∈ I w := by sorry




private theorem pull_diff (e : w.M ≃* w.N) (x : w.N) (hx : (x : P) ∈ cdK w.N) :
    (e.symm ⁅(⟨t,a.nt⟩ : w.N),x⁆ : P) ∈ I w := by sorry






private theorem finish : False := by
  obtain ⟨b,hb,bad⟩ := a.direction
  have hy := dif_mem a.ker hb t
  have e : ⁅t,b⁆ ^ 2 = ⁅t,b^2⁆ := by rw [sq,sq,dif_mul a.ker hb hb]
  have out : b^2 ∉ I w := by
    intro h
    exact bad ((small_sq hy).mpr ⟨1,one_mem _,by
      rw [one_pow,e,commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp h.2.2 _ a.nt)]⟩)
  let f := w.iso.some
  let d := f ⟨b,CD.bottomRule.inside_le _ hb⟩
  have hd : (d : P) ∈ cdK w.N := (rule_send CD.bottomRule f _).mpr hb
  have notPull : (f.symm (d^2) : P) ∉ I w := by
    dsimp [d]
    rw [map_pow,MulEquiv.symm_apply_apply,Subgroup.coe_pow]
    exact out
  obtain ⟨v,hv,z,hz,hdz⟩ := a.splitC hd
  have eq : (d : P)^2 = v^2 * z^2 := by
    rw [← hdz,(kcomm' (a.bot hv) (z_le _ hz)).mul_pow]
  let g := w.M.subtype.comp f.symm.toMonoidHom
  have transfer (i : P) (hi : i ∈ I w) :
      g (⟨i,hi.2.1⟩^2) ∈ I w := a.pull_square f _ hi.2
  have pull : g (⟨z,hz.1⟩^2) ∈ I w := a.pull_square f _ hz
  have big : v ∉ small w := by
    intro smallv
    obtain ⟨i,hi,ei⟩ := (small_sq hv).mp smallv
    have p : d^2 = (⟨i,hi.2.1⟩ : w.N)^2 * ⟨z,hz.1⟩^2 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_pow,Subgroup.coe_pow,Subgroup.coe_pow]
      exact eq.trans (congrArg (· * z^2) ei.symm)
    apply notPull
    change g (d^2) ∈ I w
    rw [p,map_mul]
    exact mul_mem (transfer i hi) pull
  have hvy := prod_two a.idx_small hv big hy bad
  obtain ⟨i,hi,ei⟩ := (small_sq (small_le w hvy)).mp hvy
  rw [(kcomm' (z_le _ hv) (z_le _ hy)).inv_right.mul_pow, inv_pow] at ei
  let x : w.N := ⟨b^2,(zm_in a.branch (bsq a.ker hb)).2⟩
  have p : d^2 = ((⟨i,hi.2.1⟩ : w.N)^2 * ⁅(⟨t,a.nt⟩ : w.N),x⁆) * ⟨z,hz.1⟩^2 := by sorry
















































end Data
end O4Two

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, strict weight, central-layer comparison. -/
theorem leaf_O4_strictTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictTwo w) : False := by sorry




namespace O4Mixed

open Subgroup Stationary

variable {w : Witness P}

private theorem line_data (c : w.Branch 1 1) (hb : w.b = 1)
    {G : Subgroup P} (hg : w.Intermediate G) :
    val G = val w.N ∧ cdH G = w.HN ∧ cdK G = cdK w.N := by sorry













private theorem half {A E X Y : Subgroup P} (w : Witness P)
    (lt : Nat.card A * Nat.card E < Nat.card X * Nat.card Y) :
    2 * (Nat.card A * Nat.card E) ≤ Nat.card X * Nat.card Y := by sorry










-- If one side lies in N, cutting the other side by a line costs at most
-- two. Choose a line where the cut still escapes N, hence is suboptimal.
private theorem one_side (c : w.Branch 1 1) (hb : w.b = 1) {A E : Subgroup P}
    (he : E ≤ w.N) (hc : comm A E) : Nat.card A * Nat.card E ≤ val w.N := by
  by_cases ha : A ≤ w.N
  · exact (pair ha he hc).1
  obtain ⟨x, hx, out⟩ := Set.not_subset.mp (show ¬ (A : Set P) ⊆ w.N from ha)
  obtain ⟨G, hg, hxg⟩ := w.covered x
  obtain ⟨eq, ht, _⟩ := line_data c hb hg
  have p := pair (show G ⊓ A ≤ G from inf_le_left) (he.trans hg.1.le)
    (hc.trans (centralizer_le (show G ⊓ A ≤ A from inf_le_right)))
  have lt : Nat.card ↥(G ⊓ A) * Nat.card E < val G := by sorry

















private theorem ambient (c : w.Branch 1 1) (hb : w.b = 1) {A E : Subgroup P}
    (hc : comm A E) : Nat.card A * Nat.card E ≤ val w.N := by sorry



















private theorem measure_eq (X : Subgroup P) : O4.measure X = val X := by sorry






private theorem projection (c : w.Branch 1 1) (hb : w.b = 1)
    (strictW : O4.strictWeight w) : w.N.relIndex (cdK w.M) = 4 := by
  have iso : val w.N = val w.M :=
    congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some.symm)
      (CD.bottomRule.card_inside w.iso.some.symm)
  have low : 4 * val w.D ≤ val w.M := by
    rw [← measure_eq w.D, ← strictW, measure_eq, ← iso]
    exact ambient c hb (kcomm _)
  suffices h : cdK w.M ⊔ w.N = ⊤ by
    rw [← relIndex_sup_right, h, relIndex_top_right, w.indexN]
  by_contra h
  obtain ⟨G, hg, kg⟩ : ∃ G, w.Intermediate G ∧ cdK w.M ≤ G := by
    by_cases le : cdK w.M ≤ w.N
    · obtain ⟨G, hg, _⟩ := w.covered 1
      exact ⟨G, hg, le.trans hg.1.le⟩
    exact ⟨_, ⟨⟨le_sup_right, fun l => le (le_sup_left.trans l)⟩,
      lt_top_iff_ne_top.mpr h⟩, le_sup_left⟩
  have gen : (w.M ⊓ G) ⊔ w.N = G := by
    refine le_antisymm (sup_le inf_le_right hg.1.le) ?_
    intro x hx
    obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup_of_normal_right.mp
      (show x ∈ w.M ⊔ w.N by rw [c.full]; exact mem_top _)
    exact mul_mem (mem_sup_left ⟨hm, (G.mul_mem_cancel_right (hg.1.le hn)).mp hx⟩)
      (mem_sup_right hn)
  have hi : w.D.relIndex (w.M ⊓ G) = 2 := by
    rw [Witness.D, inf_comm w.M w.N, rel_inf_of_le inf_le_left, ← relIndex_sup_right,
      gen, (w.index_line hg).1]
  have le : w.D ≤ w.M ⊓ G := inf_le_inf le_rfl hg.1.le
  have eq := (L12.wall le hi c.safe
    (show w.W ≤ centralizer (w.D : Set P) from fun _ hz =>
      centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2)
    (fun central => hg.1.not_ge (by
      rw [← gen]
      exact sup_le (fixed_only w c.toSafe c.rank.1.ge hg inf_le_right central) le_rfl))).1
  have mid : val (w.M ⊓ G) = val w.D := by
    exact (L12.optimal _).2.trans (eq.trans (L12.optimal _).2.symm)
  have cut := (pair (show G ⊓ w.HM ≤ w.M ⊓ G from
    le_inf (inf_le_right.trans (CD.topRule.inside_le _)) inf_le_left)
    (le_inf (CD.bottomRule.inside_le _) kg)
    ((kcomm w.M).trans (centralizer_le (show G ⊓ w.HM ≤ w.HM from inf_le_right)))).1
  have hi' := relIndex_le_of_le_right (show w.HM ≤ ⊤ from le_top) (rel_ne_zero G _)
  rw [relIndex_top_right, (w.index_line hg).2] at hi'
  have high : val w.M ≤ 2 * val w.D := by sorry
















































private theorem small_top (plane : w.HM ⊔ w.N = ⊤) (small : O4.a w < 4) :
    (w.HM ⊓ w.HN).relIndex w.HN ≤ 8 := by
  have hi : (w.HM ⊓ w.D).relIndex w.HM = 4 := by
    rw [inf_relIndex_left, Witness.D, inf_comm w.M w.N,
      rel_inf_of_le (CD.topRule.inside_le w.M), ← relIndex_sup_right, plane,
      relIndex_top_right, w.indexN]
  have le : w.HM ⊓ w.HN ≤ w.HM ⊓ w.D :=
    le_inf inf_le_left (le_inf (inf_le_left.trans (CD.topRule.inside_le _))
      (inf_le_right.trans (CD.topRule.inside_le _)))
  have ha : O4.a w ≤ 2 := by
    obtain ⟨k, hk⟩ := (w.two.to_subgroup (w.HM ⊓ w.D)).index
      ((w.HM ⊓ w.HN).subgroupOf (w.HM ⊓ w.D))
    change O4.a w = 2 ^ k at hk
    rw [hk] at small ⊢
    have kl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2 ^ k < 2 ^ 2 from small)
    exact Nat.pow_le_pow_right (by decide) (show k ≤ 1 by omega)
  have eq : Nat.card w.HM = Nat.card w.HN := CD.topRule.card_inside w.iso.some
  have idx : (w.HM ⊓ w.HN).relIndex w.HN = (w.HM ⊓ w.HN).relIndex w.HM := by sorry























-- The join of the two bottoms centralizes the intersection of the tops.
private theorem small_bottom (c : w.Branch 1 1) (hb : w.b = 1)
    (topIdx : (w.HM ⊓ w.HN).relIndex w.HN ≤ 8)
    (proj : w.N.relIndex (cdK w.M) = 4) :
    (O4.I w).relIndex (w.N ⊓ cdK w.M) ≤ 2 := by
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  have cent : comm (w.HM ⊓ w.HN) (cdK w.M ⊔ cdK w.N) :=
    sup_le ((kcomm _).trans (centralizer_le (show w.HM ⊓ w.HN ≤ w.HM from inf_le_left)))
      ((kcomm _).trans (centralizer_le (show w.HM ⊓ w.HN ≤ w.HN from inf_le_right)))
  have bound := one_side c hb (inf_le_right.trans (CD.topRule.inside_le w.N))
    (le_centralizer_iff.mp cent)
  have idx : (O4.I w).relIndex (cdK w.M) ≤ (w.HM ⊓ w.HN).relIndex w.HN := by sorry























-- On the abelian bottom B the norm b ↦ (t b t⁻¹)b is multiplicative
-- and lands in B ∩ N. Its preimage of I has index at most two.
private def normMap (w : Witness P) (t : P) : cdK w.M →* P where
  toFun b := MulAut.conj t (b : P) * b
  map_one' := by simp
  map_mul' := by
    intro a b
    have h := (CD.bottomRule.inside_normal w.M).conj_mem b b.property t
    have co : (a : P) * MulAut.conj t (b : P) = MulAut.conj t (b : P) * a :=
      mem_centralizer_iff.mp (kcomm w.M h) _ (val_pair _ a.property)
    change MulAut.conj t ((a : P) * b) * ((a : P) * b) = _
    rw [map_mul, mul_assoc, ← mul_assoc (MulAut.conj t (b : P)), ← co]
    simp only [mul_assoc]

private theorem fixed_square (proj : w.N.relIndex (cdK w.M) = 4)
    (idx : (O4.I w).relIndex (w.N ⊓ cdK w.M) ≤ 2) {t : P} (ht : t ∈ w.HN) :
    ∃ b ∈ cdK w.M, b ∉ w.N ∧ t ^ 2 * b = b * t ^ 2 := by
  obtain ⟨f, _, ker⟩ := quotient_map w.N w.klein.some
  have range : (normMap w t).range ≤ w.N ⊓ cdK w.M := by
    rintro _ ⟨b, rfl⟩
    change MulAut.conj t (b : P) * b ∈ w.N ⊓ cdK w.M
    refine ⟨(ker _).mp ?_, mul_mem ((CD.bottomRule.inside_normal w.M).conj_mem b b.property t)
      b.property⟩
    rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, mul_comm (f t),
      mul_inv_cancel_right]
    exact (by decide : ∀ x : Klein, x * x = 1) _
  let A := (O4.I w).comap (normMap w t)
  have ai : A.index ≤ 2 := by
    unfold A
    rw [index_comap]
    exact (relIndex_le_of_le_right range (rel_ne_zero _ _)).trans idx
  have out : ¬ A ≤ w.N.subgroupOf (cdK w.M) := by
    intro h
    have hle := relIndex_le_of_le_left h (rel_ne_zero _ ⊤)
    rw [relIndex_top_right, relIndex_top_right] at hle
    change w.N.relIndex (cdK w.M) ≤ A.index at hle
    omega
  obtain ⟨b, hb, bn⟩ := Set.not_subset.mp
    (show ¬ (A : Set (cdK w.M)) ⊆ w.N.subgroupOf (cdK w.M) from out)
  refine ⟨b, b.property, bn, ?_⟩
  have hi : MulAut.conj t (b : P) * b ∈ O4.I w := hb
  have fixed : MulAut.conj t (MulAut.conj t (b : P) * b) = MulAut.conj t (b : P) * b := by sorry





































private theorem factor {A E : Subgroup P} (lt : A < E) : 2 ≤ A.relIndex E := by sorry




-- A central involution of M outside R is fixed by the square of any
-- lift: the subgroup R ∩ W has index two in U.
private theorem axis (c : w.Branch 1 1) (gen : w.HN ⊔ w.D = w.N) (t : P) :
    ∃ u ∈ w.N, w.M ≤ centralizer ({u} : Set P) ∧ t ^ 2 ∈ centralizer ({u} : Set P) ∧
      ¬ w.HN ≤ centralizer ({u} : Set P) := by
  have un : w.U ≤ w.N := by
    intro u hu
    obtain ⟨G, hg, hug⟩ := w.covered u
    have co : comm (G ⊓ w.U) w.W := le_centralizer_iff.mpr
      (inf_le_right.trans (show w.U ≤ centralizer (w.W : Set P) from
        fun _ hz => centralizer_le (c.safe.trans inf_le_left) (mem_B.mp hz).2.2))
    exact fixed_only w c.toSafe c.rank.1.ge hg inf_le_left co ⟨hug, hu⟩
  let A := w.R ⊓ w.W
  have au : A ≤ w.U := fun _ hz => mem_B.mpr
    ⟨(c.safe hz.2).1, (mem_B.mp hz.1).2.1, centralizer_le
      (show w.M ≤ ⊤ from le_top) (mem_B.mp hz.1).2.2⟩
  have idx : A.relIndex w.U = 2 := by
    have ir : w.R.relIndex w.W = 2 := by
      obtain ⟨k, hk⟩ := (w.two.to_subgroup w.W).index (w.R.subgroupOf w.W)
      change w.R.relIndex w.W = 2 ^ k at hk
      have hr := c.rank.1
      rw [Witness.r, hk, Nat.log_pow (by decide : 1 < 2)] at hr
      rw [hk, hr, pow_one]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A))
    rw [N12.index_card au, show Nat.card w.U = Nat.card w.W from
      centerRule.card_inside w.iso.some, ← ir]
    exact (N12.index_card_inf w.R w.W).symm
  obtain ⟨u, hu, coset⟩ := relIndex_eq_two_iff.mp idx
  have out : u ∉ A := by
    intro h
    rcases coset 1 w.U.one_mem with h' | h'
    · exact h'.2 A.one_mem
    · exact h'.2 (by simpa using h)
  let g := MulAut.conj t
  have fixed {x : P} (hx : x ∈ A) : g x = x := by
    change t * x * t⁻¹ = x
    exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (mem_B.mp hx.1).2.2 t (mem_top _))
  have gu : g u ∈ w.U := (centerRule.inside_normal w.M).conj_mem _ hu t
  have prod : g u * u ∈ A := by
    rcases coset _ gu with h | h
    · exact h.1
    · exact (out ((g.injective (fixed h.1)) ▸ h.1)).elim
  have two : t ^ 2 ∈ centralizer ({u} : Set P) := by sorry
























































private theorem into_top {X : Subgroup P} {x : P} (hx : x ∈ X)
    (idx : (centralizer ({x} : Set P)).relIndex (cdK X) ≤ 2) : x ∈ cdH X :=
  strict (show centralizer ({x} : Set P) ⊓ cdK X ≤ cdK X from inf_le_right)
    (by rw [inf_relIndex_right]; exact idx) hx
    (mem_centralizer_iff.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.1)

-- The even subgroup E of J centralizes u and contains C. Inside E,
-- both X and the extra square t² centralize b, leaving index at most two.
private theorem contradiction (c : w.Branch 1 1) (hb : w.b = 1)
    (image : w.imageN = 4) (topIdx : (w.HM ⊓ w.HN).relIndex w.HN ≤ 8)
    (proj : w.N.relIndex (cdK w.M) = 4) : False := by
  have gen : w.HN ⊔ w.D = w.N := by
    rcases w.imageN_cases c.full with le | eq | two
    · have hi : w.imageN = 1 := relIndex_eq_one.mpr (sup_le le le_rfl)
      omega
    · exact eq
    · omega
  obtain ⟨x, hx, odd⟩ := w.square_outside c.full
  obtain ⟨t, ht, d, hd, rfl⟩ := mem_sup_of_normal_right.mp (gen.ge hx)
  have outside : t ^ 2 ∉ w.M := by
    intro hm
    apply odd
    rw [show (t * d) ^ 2 = t ^ 2 * (t⁻¹ * d * (t⁻¹)⁻¹) * d by
      simp only [pow_two, inv_inv, mul_assoc, mul_inv_cancel_left]]
    exact mul_mem (mul_mem hm (w.normalM.conj_mem d hd.1 _)) hd.1
  obtain ⟨u, un, ml, tu, moves⟩ := axis c gen t
  let E := centralizer ({u} : Set P) ⊓ w.HN
  have te : t ^ 2 ∈ E := ⟨tu, w.HN.pow_mem ht 2⟩
  have ej : E < w.HN := ⟨inf_le_right, fun h => moves (h.trans inf_le_left)⟩
  have iE : E.relIndex w.HN ≤ 2 := by
    have lt : w.D ⊓ w.HN < E := ⟨inf_le_inf (inf_le_left.trans ml) le_rfl,
      fun h => outside (h te).1.1⟩
    have hi := (Nat.mul_le_mul_right _ (factor lt)).trans_eq
      (relIndex_mul_relIndex _ _ _ lt.le ej.le)
    rw [inf_relIndex_right w.D w.HN, ← relIndex_sup_right w.HN w.D] at hi
    change 2 * E.relIndex w.HN ≤ w.imageN at hi
    omega
  have uj : u ∈ w.HN := by
    apply into_top un
    rw [show E = centralizer ({u} : Set P) ⊓ w.HN from rfl, inf_relIndex_right] at iE
    exact (relIndex_le_of_le_right (val_pair _) (rel_ne_zero _ _)).trans iE
  have ce : cdK w.N ≤ E := le_inf (fun _ hc => mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp (kcomm _ hc) _ uj).symm) (val_pair _)
  obtain ⟨b, bk, bn, tb⟩ := fixed_square proj (small_bottom c hb topIdx proj) ht
  let Z := centralizer ({b} : Set P) ⊓ E
  have xl : w.HM ⊓ w.HN < Z := by
    refine ⟨le_inf ?_ (inf_le_inf ((CD.topRule.inside_le _).trans ml) le_rfl), ?_⟩
    · exact fun _ h => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (kcomm _ bk) _ h.1)
    · intro h
      exact outside (CD.topRule.inside_le w.M (h
        (show t ^ 2 ∈ Z from ⟨mem_centralizer_singleton_iff.mpr tb, te⟩)).1)
  have iz : Z.relIndex E ≤ 2 := by sorry


























































end O4Mixed

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, mixed projection j = 4 forces a ≥ 4. -/
theorem leaf_O4_strictMixedSmall (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictMixedSmall w) : False := by sorry




namespace SF4
open Subgroup
open scoped commutatorElement

variable {w : Witness P} {A E X Y : Subgroup P} {x y : P}

private abbrev K (w : Witness P) := cdK w.M
private abbrev C (w : Witness P) := cdK w.N
private abbrev T (w : Witness P) := K w ⊓ w.D
private abbrev F (w : Witness P) := w.HM ⊓ w.D
private abbrev L (w : Witness P) := w.HN ⊓ w.D
private abbrev I (w : Witness P) := K w ⊓ C w
private abbrev m (X : Subgroup P) := Nat.card (cdH X) * Nat.card (cdK X)
private abbrev cent (A : Subgroup P) := centralizer (A : Set P)

attribute [local instance] Rule.inside_normal

private theorem card (le : A ≤ E) : Nat.card A * A.relIndex E = Nat.card E :=
  Stationary.card_idx le

private theorem cut (A E : Subgroup P) :
    Nat.card ↥(A ⊓ E) * E.relIndex A = Nat.card A := L10.card_cut E A

private theorem dbl (h : A < E) : 2 * Nat.card A ≤ Nat.card E := by sorry





private theorem step (w : Witness P) (A E : Subgroup P) :
    A.relIndex E = 1 ∨ A.relIndex E = 2 ∨ 4 ≤ A.relIndex E := by sorry










private theorem measure (X : Subgroup P) : O4.measure X = m X := by sorry



private theorem line (hb : w.b = 1) (hg : w.Intermediate X) :
    cdH X = w.HN ∧ cdK X = C w ∧ m X = m w.N := by sorry





















private theorem half {A E : Subgroup P} (w : Witness P) (h : Nat.card A * Nat.card E < m w.N) :
    2 * (Nat.card A * Nat.card E) ≤ m w.N := by sorry












private theorem oneSide (hb : w.b = 1) (le : E ≤ w.N) (hc : E ≤ cent A) :
    Nat.card A * Nat.card E ≤ m w.N := by
  by_cases la : A ≤ w.N
  · exact (N12.pair_bound la le hc).1
  obtain ⟨x,hx,xn⟩ := Set.not_subset.mp (show ¬ (A : Set P) ⊆ w.N from la)
  obtain ⟨G,hg,xg⟩ := w.covered x
  have lt : Nat.card ↥(A ⊓ G) * Nat.card E < m w.N := by sorry


















private theorem ambient (hb : w.b = 1) : L10.Bound (⊤ : Subgroup P) (m w.N) := by
  intro A E p
  have a : L10.Pair ⊤ w.HN (C w) :=
    ⟨le_top,le_top,N12.commute_HK w.N⟩
  have b : L10.Pair ⊤ (C w) w.HN :=
    ⟨le_top,le_top,le_centralizer_iff.mp a.cent⟩
  have r : L10.Pair ⊤ E A := ⟨le_top,le_top,le_centralizer_iff.mp p.cent⟩
  have l₁ := oneSide hb (inf_le_right.trans (CD.bottomRule.inside_le w.N))
    (p.combine a).cent
  have l₂ := oneSide hb (inf_le_right.trans (CD.topRule.inside_le w.N))
    (r.combine b).cent
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m w.N from Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    _ = (Nat.card A * Nat.card w.HN) * (Nat.card E * Nat.card (C w)) := by sorry



















private theorem same (w : Witness P) : m w.M = m w.N :=
  congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some) (CD.bottomRule.card_inside w.iso.some)

private theorem sup_card (A E : Subgroup P) [E.Normal] :
    Nat.card ↥(A ⊔ E) = Nat.card E * E.relIndex A := by sorry



private theorem bottom (la : A ≤ X) (le : E ≤ X) (hc : E ≤ cent A)
    (eq : m X ≤ Nat.card A * Nat.card E) : cdK X ≤ E := by sorry







private theorem setup (hb : w.b = 1) (h : O4.strictWeight w) :
    K w ⊔ w.N = ⊤ ∧ ¬ C w ≤ w.M ∧
      (I w).relIndex (K w) = (w.HM ⊓ w.HN).relIndex w.HM ∧
      (w.HM ⊓ C w).relIndex (C w) = (K w ⊓ w.HN).relIndex (K w) := by
  have bd := ambient hb
  have eq : m (⊤ : Subgroup P) = m w.N := le_antisymm
    (bd ⟨le_top,le_top,N12.commute_HK _⟩)
    (N12.pair_bound le_top le_top (N12.commute_HK w.N)).1
  unfold O4.strictWeight at h
  rw [measure,measure,eq] at h
  have p : L10.Opt ⊤ (m w.N) w.HM (K w) :=
    ⟨⟨le_top,le_top,N12.commute_HK _⟩,same w⟩
  have q : L10.Opt ⊤ (m w.N) w.HN (C w) :=
    ⟨⟨le_top,le_top,N12.commute_HK _⟩,rfl⟩
  have r := p.flip.join q.flip bd
  have no : ¬ K w ⊔ C w ≤ w.D := by
    intro le
    have lo := (N12.pair_bound le
      (show w.HM ⊓ w.HN ≤ w.D from inf_le_inf (CD.topRule.inside_le _) (CD.topRule.inside_le _))
      r.cent).1
    rw [r.eq,h] at lo
    have : 0 < m w.D := Nat.mul_pos Nat.card_pos Nat.card_pos
    change 4 * m w.D ≤ m w.D at lo
    omega
  have nc : ¬ C w ≤ w.M := by
    intro cm
    have le := sup_le (CD.bottomRule.inside_le w.M) cm
    have bot := bottom le (inf_le_left.trans (CD.topRule.inside_le w.M))
      r.cent ((same w).le.trans r.eq.ge)
    exact no (le_inf le (sup_le (bot.trans (inf_le_right.trans (CD.topRule.inside_le _)))
      (CD.bottomRule.inside_le _)))
  have full : K w ⊔ w.N = ⊤ := by sorry



























































private theorem off (hi : A.relIndex E = 2) (hx : x ∈ E) (nx : x ∉ A)
    (hy : y ∈ E) (ny : y ∉ A) : x * y ∈ A := by sorry






private theorem sq2 (hi : A.relIndex E = 2) (hx : x ∈ E) : x^2 ∈ A := by sorry




private def zr : Rule where
  obj G _ _ := center G
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv,mem_center_iff,mem_center_iff]
    constructor
    · intro h x
      apply e.symm.injective
      rw [map_mul,map_mul,h]
    · intro h x
      apply e.injective
      rw [map_mul,map_mul,e.apply_symm_apply,h]

private abbrev Z (X : Subgroup P) := zr.inside X

private theorem memZ : x ∈ Z X ↔ x ∈ X ∧ x ∈ cent X := by sorry








private theorem zK (X : Subgroup P) : Z X ≤ cdK X :=
  Stationary.intoK (zr.inside_le X) (fun _ hz =>
    centralizer_le (CD.topRule.inside_le X) (memZ.mp hz).2)

private theorem zD (c : w.Branch 1 1) : Z w.M ≤ w.D := by sorry







private theorem sqK {b : P} (h : b ∈ K w) : b^2 ∈ T w := by sorry




private theorem ab {a b : P} (ha : a ∈ cdK X) (hb : b ∈ cdK X) : Commute a b :=
  mem_centralizer_iff.mp (N12.commute_HK X hb) _ (Stationary.val_pair X ha)

private theorem commute {a b : P} (ha : a ∈ cdH X) (hb : b ∈ cdK X) : Commute a b :=
  mem_centralizer_iff.mp (N12.commute_HK X hb) _ ha

private theorem proj (le : A ≤ w.M) (g : A ⊔ w.N = ⊤) :
    w.D.relIndex A = 4 := by sorry



private structure Data (w : Witness P) : Prop where
  c : w.Branch 1 1
  hb : w.b = 1
  full : K w ⊔ w.N = ⊤
  nc : ¬ C w ≤ w.M
  he : w.HM.relIndex w.M = 4
  je : w.HN.relIndex w.N = 4
  te : (T w).relIndex (K w) = 4
  fe : (F w).relIndex w.D = 4
  ii : (I w).relIndex (T w) = O4.a w
  ci : (w.HM ⊓ C w).relIndex (C w) = (K w ⊓ w.HN).relIndex (K w)

private theorem data (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (h : O4.strictFour w) : Data w := by
  obtain ⟨full,nc,i,j⟩ := setup hb h.1
  have he : w.HM.relIndex w.M = 4 := h.2.1
  have je : w.HN.relIndex w.N = 4 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥w.HN))
    rw [card (CD.topRule.inside_le w.N),← Nat.card_congr w.iso.some.toEquiv,
      show Nat.card w.HN = Nat.card w.HM from (CD.topRule.card_inside w.iso.some).symm,
      ← he,card (CD.topRule.inside_le w.M)]
  have fe : (F w).relIndex w.HM = 4 := by
    rw [F,inf_comm,inf_relIndex_right]; exact proj (CD.topRule.inside_le _) plane
  have te : (T w).relIndex (K w) = 4 := by sorry



























private theorem splitM (d : Data w) (hx : x ∈ w.M) :
    ∃ b ∈ K w, ∃ y ∈ w.D, b*y = x := by sorry





private theorem noW (d : Data w) : ¬ w.W ≤ w.HM := by sorry












private def diff (X : Subgroup P) [X.Normal] (x : P) : cdK X →* P where
  toFun b := ⁅x,(b : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro a b
    change ⁅x,(a : P)*(b : P)⁆ = ⁅x,(a : P)⁆ * ⁅x,(b : P)⁆
    rw [Escape.bracket_mul,(ab a.property (Escape.norm_bracket _ b.property x)).mul_inv_cancel]

private theorem size (X : Subgroup P) [X.Normal] (x : P) :
    Nat.card (diff X x).range = (centralizer ({x} : Set P)).relIndex (cdK X) := by
  have h : (diff X x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK X) := by sorry








private theorem small [X.Normal] (hx : x ∈ X) (h : Nat.card (diff X x).range ≤ 2) :
    x ∈ cdH X := by sorry






private theorem twice {b : P} (hb : b ∈ K w) (g : P) :
    ⁅g^2,b⁆ = ⁅g,⁅g,b⁆⁆ * ⁅g,b⁆^2 := by sorry



private theorem square {b : P} (hb : b ∈ K w) (g : P) :
    ⁅g,b^2⁆ = ⁅g,b⁆^2 := by sorry



private theorem brT {b : P} (hb : b ∈ K w) (g : P) : ⁅g,b⁆ ∈ T w :=
  ⟨Escape.norm_bracket _ hb _,Escape.old w _ _⟩

private theorem shift {a b t : P} (h : a*b ∈ cdH X) (ht : t ∈ cdK X) :
    ⁅b,t⁆ = ⁅a⁻¹,t⁆ := by sorry







private def delta (w : Witness P) (g : P) : T w →* P :=
  (diff w.M g).comp (inclusion (show T w ≤ K w from inf_le_left))

private theorem deltaSize {g : P} (fix : ∀ a ∈ A, Commute g a) :
    Nat.card (delta w g).range ≤ A.relIndex (T w) := by sorry








private theorem double (w : Witness P) (g : P) :
    (diff w.M (g^2)).range ≤ (delta w g).range := by sorry







private theorem cardEq {n : ℕ} (le : A ≤ E) (h : Nat.card A * n = Nat.card E) :
    A.relIndex E = n := Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card le).trans h.symm)

private theorem projectJ (d : Data w) :
    w.HN.relIndex w.D = w.imageN := by
  have e := proj le_rfl d.c.full
  have i : w.D.relIndex w.N = 4 := by sorry













private theorem Xeq (w : Witness P) :
    F w ⊓ w.HN = w.HM ⊓ w.HN :=
  le_antisymm (inf_le_inf_right _ inf_le_left)
    (le_inf (le_inf inf_le_left (inf_le_inf (CD.topRule.inside_le _) (CD.topRule.inside_le _))) inf_le_right)

private theorem FL (d : Data w) (a : O4.a w = w.imageN) : w.D ≤ F w ⊔ L w := by
  have j : (L w).relIndex w.D = w.imageN := by
    rw [L,inf_relIndex_right,projectJ d]
  have k : (L w).relIndex (F w) = w.imageN := by sorry









private theorem inZM (d : Data w) (hx : x ∈ K w) (hc : x ∈ cent w.D) : x ∈ Z w.M := by sorry





private theorem zT (d : Data w) : Z w.M ≤ T w := le_inf (zK _) (zD d.c)

private theorem notT (d : Data w) : ¬ T w ≤ Z w.M := by
  intro le
  have s := (N12.pair_bound (le_refl w.M)
    (inf_le_left.trans (CD.bottomRule.inside_le w.M) : T w ≤ w.M)
    (fun _ h => (memZ.mp (le h)).2)).2
  have hi := d.he
  have ge : Nat.card w.HM * Nat.card (K w) ≤ Nat.card w.M * Nat.card (T w) := by sorry













private theorem zLine (d : Data w) (hg : w.Intermediate X) : Z X ≤ Z w.N := by sorry






private theorem el_center (d : Data w) (h : Z w.N ≤ Z w.M ⊔ w.W) : Z w.M = w.U := by
  let S := Escape.squareOn zr
  have sq : ∀ x ∈ Z w.N, x^2 ∈ S.inside w.M ∧ x^2 ∈ Z w.M := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (h hx)
    have c : Commute a b := mem_centralizer_iff.mp (mem_B.mp hb).2.2 _ (zD d.c ha).2
    rw [c.mul_pow,(mem_B.mp hb).2.1,mul_one]
    exact ⟨(Escape.squareOn_le zr).mp le_rfl a ha,(Z w.M).pow_mem ha _⟩
  have hg (X) (hi : w.Intermediate X) : S.inside X = S.inside w.N := by sorry



































private theorem iT (w : Witness P) : I w ≤ T w :=
  le_inf inf_le_left (inf_le_inf (CD.bottomRule.inside_le _) (CD.bottomRule.inside_le _))

private theorem big (d : Data w) (a : O4.a w = w.imageN)
    (j : w.imageN = 2 ∨ w.imageN = 4) :
    I w ≤ w.U ∧ Z w.M = w.U ∧ w.U.relIndex (T w) = 2 := by
  have iz : I w ≤ Z w.M := by
    intro x hx
    apply inZM d hx.1
    have z : I w ≤ cent (F w ⊔ L w) :=
      L12.cent_join (inf_le_left.trans ((N12.commute_HK w.M).trans
        (centralizer_le (show F w ≤ w.HM from inf_le_left))))
        (inf_le_right.trans ((N12.commute_HK w.N).trans
          (centralizer_le (show L w ≤ w.HN from inf_le_left))))
    exact centralizer_le (FL d a) (z hx)
  have it := d.ii.trans a
  have wc : w.W ≤ C w := Stationary.centerK _
  have wz : w.W ≤ Z w.N := fun _ hx => memZ.mpr ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩
  have grow : 2 * Nat.card (I w) ≤ Nat.card ↥(I w ⊔ w.W) :=
    dbl ⟨le_sup_left,fun h => noW d (le_sup_right.trans (h.trans
      (inf_le_left.trans (Stationary.val_pair _))))⟩
  have ci := card (iT w)
  rw [it] at ci
  have lo := dbl (show Z w.M < T w from ⟨zT d,notT d⟩)
  have iso : Nat.card (Z w.M) = Nat.card (Z w.N) := zr.card_inside w.iso.some
  have aux : (Z w.M).relIndex (T w) = 2 ∧ Z w.N ≤ Z w.M ⊔ w.W := by
    rcases j with j | j
    · rw [j] at ci
      have zz := eq_of_le_of_card_ge iz (by omega)
      refine ⟨by rw [← zz,it,j],?_⟩
      let V := C w ⊓ cent w.D
      have lv : V ≤ C w := inf_le_left
      have hi : 4 ≤ V.relIndex (C w) := by
        by_contra! h
        have b : V.relIndex (C w) ≤ 2 := by
          rcases step w V (C w) with h' | h' | h' <;> omega
        have sub : w.D ≤ w.HN := fun _ hx => Stationary.strict lv b hx.2
          (le_centralizer_iff.mp (show V ≤ cent w.D from inf_le_right) hx)
        have hj := projectJ d
        rw [relIndex_eq_one.mpr sub,j] at hj; contradiction
      have lb : I w ⊔ w.W ≤ V := sup_le
        (le_inf inf_le_right (fun _ h => centralizer_le (show w.D ≤ w.M from inf_le_left)
          (memZ.mp (iz h)).2))
        (le_inf wc (fun _ h => centralizer_le (show w.D ≤ w.N from inf_le_right)
          (mem_B.mp h).2.2))
      have upper := Nat.mul_le_mul_left (Nat.card V) hi
      rw [card lv,show Nat.card (C w) = Nat.card (K w) from
        (CD.bottomRule.card_inside w.iso.some).symm,← card (show T w ≤ K w from inf_le_left),
        d.te] at upper
      have eq := eq_of_le_of_card_ge lb (by omega)
      rw [← zz,eq]
      exact le_inf (zK _) fun _ h => centralizer_le (show w.D ≤ w.N from inf_le_right)
        (memZ.mp h).2
    · rw [j] at ci
      have jd : w.HN ⊔ w.D = w.N := by
        have s := card (show w.D ≤ w.HN ⊔ w.D from le_sup_right)
        rw [show w.D.relIndex (w.HN ⊔ w.D) = 4 from j] at s
        have t : w.D.relIndex w.N = 4 := by
          rw [Witness.D,rel_inf_of_le le_rfl,← relIndex_sup_left,d.c.full,relIndex_top_right,
            w.indexM]
        exact eq_of_le_of_card_ge (sup_le (CD.topRule.inside_le _) inf_le_right)
          (by rw [← card (show w.D ≤ w.N from inf_le_right),t,s])
      have inc : I w ⊔ w.W ≤ Z w.N := by sorry







































































private theorem WU (d : Data w) : w.U.relIndex w.W = 2 ∧ w.W.relIndex w.U = 2 := by
  have eq : w.U ⊓ w.W = w.R ⊓ w.W := by
    apply le_antisymm
    · refine le_inf ?_ inf_le_right
      have h : w.U ⊓ w.W ≤ cent (w.M ⊔ w.N) := L12.cent_join
        (fun _ hz => (mem_B.mp hz.1).2.2) (fun _ hz => (mem_B.mp hz.2).2.2)
      rw [d.c.full] at h
      exact fun x hx => mem_B.mpr ⟨mem_top _,(mem_B.mp hx.1).2.1,h hx⟩
    · refine le_inf ?_ inf_le_right
      exact fun _ h => mem_B.mpr ⟨(d.c.safe h.2).1,(mem_B.mp h.1).2.1,
        centralizer_le (show w.M ≤ ⊤ from le_top) (mem_B.mp h.1).2.2⟩
  obtain ⟨k,hk⟩ := (w.two.to_subgroup w.W).index (w.R.subgroupOf w.W)
  change w.R.relIndex w.W = 2^k at hk
  have h := d.c.rank.1
  rw [Witness.r,hk,Nat.log_pow (by decide : 1 < 2)] at h
  rw [h] at hk
  have i : w.U.relIndex w.W = 2 := by sorry






















private theorem Wfixed (d : Data w) {g u : P} (hu : u ∈ w.W) : ⁅g,u⁆ ∈ w.U := by sorry








private theorem Ufix (d : Data w) (g : P) {u : P} (hu : u ∈ w.U) :
    Commute (g^2) u := by
  have h₁ := (centerRule.inside_normal w.M).conj_mem _ hu g
  have h : ⁅g,u⁆ ∈ w.U ⊓ w.W := by sorry

















private theorem FW (d : Data w) : (F w ⊔ w.W : Subgroup P).relIndex w.D = 2 := by
  have fw : (F w).relIndex w.W = 2 := by sorry














private theorem fixT (d : Data w) : F w ⊔ w.W ≤ cent (T w) :=
  sup_le (inf_le_left.trans ((le_centralizer_iff.mp (N12.commute_HK w.M)).trans
    (centralizer_le (show T w ≤ K w from inf_le_left))))
    (fun _ hx => centralizer_le (show T w ≤ w.N from inf_le_right.trans inf_le_right)
      (mem_B.mp hx).2.2)

private theorem testT (d : Data w) (hx : x ∈ w.D) (xc : x ∈ cent (T w)) :
    x ∈ F w ⊔ w.W := by
  by_contra h
  have le : w.D ≤ cent (T w) := by sorry









private theorem smallSquare (d : Data w) (idx : w.U.relIndex (T w) = 2)
    (hx : x ∈ w.M) : x^2 ∈ w.HM := by sorry






-- Comparing Φ(M)U and Φ(N)W excludes a supplement with central squares.
private theorem obstruction (d : Data w) (ez : Z w.M = w.U)
    (idx : w.U.relIndex (T w) = 2) (sq : ∀ b ∈ K w, b^2 ∈ w.U) : False := by
  have act (g : P) (hg : g ∈ w.D) (b : P) (hb : b ∈ K w) : ⁅g,b⁆ ∈ w.U := by
    by_cases gw : g ∈ F w ⊔ w.W
    · obtain ⟨f,hf,v,hv,rfl⟩ := mem_sup_of_normal_right.mp gw
      have h : ⁅v,b⁆ ∈ w.U := Escape.flip_mem (Wfixed d hv)
      rw [Escape.mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (commute hf.1 hb),
        mul_one]
      exact (centerRule.inside_normal w.M).conj_mem _ h _
    have hh : ⁅g,b⁆^2 = 1 := by
      rw [← square hb]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (mem_B.mp (sq b hb)).2.2 _ hg.1)
    have hh' := commutatorElement_eq_one_iff_mul_comm.mpr (commute (smallSquare d idx hg.1) hb)
    rw [twice hb,hh,mul_one] at hh'
    have z : g ∈ centralizer ({⁅g,b⁆} : Set P) :=
      mem_centralizer_singleton_iff.mpr (commutatorElement_eq_one_iff_mul_comm.mp hh')
    have le : F w ⊔ w.W ≤ centralizer ({⁅g,b⁆} : Set P) := fun y hy =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (fixT d hy) _ (brT hb g)).symm
    rw [← ez]
    apply inZM d (brT hb g).1
    apply mem_centralizer_iff.mpr
    intro y hy
    apply mem_centralizer_singleton_iff.mp
    by_cases h : y ∈ F w ⊔ w.W
    · exact le h
    exact ((centralizer _).mul_mem_cancel_right z).mp (le (off (FW d) hy h hg gw))
  let S := squareRule.inside w.D
  have sh : S ≤ w.HM := square_le.mpr fun _ hg => smallSquare d idx hg.1
  have u : w.W ⊓ S ≤ w.U := by
    intro x hx
    have h : x ∈ cent w.D := centralizer_le (show w.D ≤ w.N from inf_le_right)
      (mem_B.mp hx.1).2.2
    rw [← ez]
    refine memZ.mpr ⟨(d.c.safe hx.1).1,mem_centralizer_iff.mpr ?_⟩
    intro y hy
    obtain ⟨b,hb,g,hg,rfl⟩ := splitM d hy
    exact (commute (sh hx.2) hb).symm.mul_left (mem_centralizer_iff.mp h _ hg)
  have up : squareRule.inside w.M ⊔ w.U ≤ S ⊔ w.U := by
    refine sup_le (square_le.mpr ?_) le_sup_right
    intro y hy
    obtain ⟨b,hb,g,hg,rfl⟩ := splitM d hy
    have aux : (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
      have e := (ab hb (brT hb g).1).eq
      calc
        _ = b * ⁅g,b⁆ * b * g^2 := by
          simp only [commutatorElement_def,pow_two,mul_assoc,inv_mul_cancel_left]
        _ = _ := by rw [e];group
    rw [aux]
    exact mul_mem (mem_sup_right (act _ hg _ hb))
      (mul_mem (mem_sup_right (sq _ hb)) (mem_sup_left (square_le.mp le_rfl _ hg)))
  have cmp : Nat.card ↥(S ⊔ w.U) ≤ Nat.card ↥(S ⊔ w.W) := by
    rw [sup_card,sup_card,show Nat.card w.U = Nat.card w.W from centerRule.card_inside w.iso.some]
    apply Nat.mul_le_mul_left
    have hi := relIndex_le_of_le_left u (rel_ne_zero _ S)
    rwa [inf_relIndex_right] at hi
  have iso : Nat.card ↥(squareRule.inside w.M ⊔ w.U) =
      Nat.card ↥(squareRule.inside w.N ⊔ w.W) := by sorry





































































private def du (w : Witness P) (t : P) : w.U →* P :=
  (diff w.M t).comp (inclusion (Stationary.centerK w.M))

private theorem du_size (d : Data w) {t : P} (ht : t ∈ w.N) :
    Nat.card (du w t).range ≤ 2 := by sorry








-- A noncentral square p generates T/U.  On p, t acts either trivially
-- or by inversion. In either case t² has differences in (t-1)U.
private theorem narrow (d : Data w) (idx : w.U.relIndex (T w) = 2)
    {b t : P} (hb : b ∈ K w) (out : b^2 ∉ w.U) (ht : t ∈ w.N) :
    Nat.card (diff w.M (t^2)).range ≤ 2 ∧ t^2 ∈ cent (T w) := by
  have sqeq {y : P} (hy : y ∈ T w) (ny : y ∉ w.U) : y^2 = (b^2)^2 := by
    have eq := (mem_B.mp (off idx hy ny ((T w).inv_mem (sqK hb))
      (mt inv_mem_iff.mp out))).2.1
    rw [(ab hy.1 ((K w).inv_mem (sqK hb).1)).mul_pow,inv_pow,mul_inv_eq_one] at eq
    exact eq
  have k : ⁅t,b^2⁆ = 1 ∨ ⁅t,b^2⁆ = (b^2)^2 := by
    rw [square hb]
    by_cases h : ⁅t,b⁆ ∈ w.U
    · exact Or.inl (mem_B.mp h).2.1
    exact Or.inr (sqeq (brT hb t) h)
  have le : (diff w.M (t^2)).range ≤ (du w t).range := by
    rcases k with k | k
    · apply (double w t).trans
      rintro _ ⟨y,rfl⟩
      by_cases h : (y : P) ∈ w.U
      · exact ⟨⟨_,h⟩,rfl⟩
      refine ⟨⟨_,off idx y.property h (sqK hb) out⟩,?_⟩
      change (delta w t) (y * (⟨_,sqK hb⟩ : T w)) = _
      rw [map_mul,show delta w t ⟨_,sqK hb⟩ = 1 from k,mul_one]
    · rintro _ ⟨y,rfl⟩
      have h := brT y.property t
      change ⁅t^2,(y : P)⁆ ∈ _
      rw [twice y.property]
      by_cases ny : ⁅t,(y : P)⁆ ∈ w.U
      · rw [(mem_B.mp ny).2.1,mul_one]
        exact ⟨⟨_,ny⟩,rfl⟩
      refine ⟨⟨_,off idx h ny (sqK hb) out⟩,?_⟩
      change delta w t ((⟨_,h⟩ : T w) * ⟨_,sqK hb⟩) = _
      rw [map_mul,sqeq h ny,show delta w t ⟨_,sqK hb⟩ = (b^2)^2 from k]
      rfl
  refine ⟨(card_le_of_le le).trans (du_size d ht),mem_centralizer_iff.mpr ?_⟩
  intro y hy
  by_cases ny : y ∈ w.U
  · exact (Ufix d t ny).symm
  have fix : Commute (t^2) (b^2) := by sorry












































private theorem evenC (d : Data w) (iz : I w ≤ w.U) (z : P) (hz : z ∈ C w) :
    z^2 ∈ w.HM ∧ ∀ b ∈ K w, Commute z (b^2) := by
  have com {b : P} (hb : b ∈ K w) : ⁅z,b⁆ ∈ w.U :=
    iz ⟨(brT hb z).1,Escape.flip_mem (Escape.norm_bracket _ hz _)⟩
  have fix : z^2 ∈ cent (K w) := by sorry



















private theorem high (d : Data w) (tj : T w ≤ w.HN) {b z : P}
    (hb : b ∈ K w) (bn : b ∉ w.N) (hz : z ∈ C w) (zm : z ∉ w.M) :
    ¬ Commute z b := by
  intro h
  obtain ⟨G,hg,bg⟩ := w.covered b
  let A := C w ⊓ centralizer ({b} : Set P)
  have la : w.HM ⊓ C w < A := by
    refine ⟨fun _ h => ⟨h.2,mem_centralizer_singleton_iff.mpr (commute h.1 hb)⟩,?_⟩
    intro le
    exact zm (CD.topRule.inside_le w.M (le (show z ∈ A from
      ⟨hz,mem_centralizer_singleton_iff.mpr h⟩)).1)
  have eq : K w ⊓ w.HN = T w := le_antisymm
    (le_inf inf_le_left (inf_le_inf (CD.bottomRule.inside_le _) (CD.topRule.inside_le _)))
    (le_inf inf_le_left tj)
  have hi := d.ci
  rw [eq,d.te] at hi
  have prod := relIndex_mul_relIndex _ _ _ la.le (show A ≤ C w from inf_le_left)
  rw [hi] at prod
  have lo : 2 ≤ (w.HM ⊓ C w).relIndex A := by
    have ne := mt relIndex_eq_one.mp la.not_ge
    have nz := rel_ne_zero (w.HM ⊓ C w) A
    omega
  have up : A.relIndex (C w) ≤ 2 := by sorry































private theorem large_cases (d : Data w) (a : O4.a w = w.imageN)
    (j : w.imageN = 2 ∨ w.imageN = 4) : False := by
  obtain ⟨iz,ez,idx⟩ := big d a j
  apply obstruction d ez idx
  intro b hb
  by_contra out
  obtain ⟨t,ht,tm⟩ := w.square_outside d.c.full
  obtain ⟨sm,fix⟩ := narrow d idx hb out ht
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  have sameSq (z : P) (hz : z ∈ C w) (zm : z ∉ w.M) : z⁻¹*t^2 ∈ w.D := by
    have e : f z ^ 2 = 1 := by
      rw [← map_pow]
      exact (kf _).mpr (CD.topRule.inside_le _ (evenC d iz z hz).1)
    have h : f t ^ 2 ≠ 1 := fun h => tm ((kf _).mp (by rw [map_pow,h]))
    have l : f z = f t ^ 2 := (by decide : ∀ a b : Four,
      a^2 = 1 → a ≠ 1 → b^2 ≠ 1 → a = b^2) _ _ e (mt (kf _).mp zm) h
    exact ⟨(kf _).mp (by rw [map_mul,map_inv,map_pow,l,inv_mul_cancel]),
      w.N.mul_mem (w.N.inv_mem (CD.bottomRule.inside_le _ hz)) (w.N.pow_mem ht _)⟩
  have fixes (z : P) (hz : z ∈ C w) : z ∈ cent (T w) := by
    have u (y : P) (hy : y ∈ w.U) : Commute z y := by
      by_cases m : z ∈ w.M
      · exact mem_centralizer_iff.mp (mem_B.mp hy).2.2 _ m
      have eq : Commute (z⁻¹*t^2) y :=
        mem_centralizer_iff.mp (mem_B.mp hy).2.2 _ (sameSq z hz m).1
      simpa using (eq.mul_left (Ufix d t hy).inv_left).inv_left
    apply mem_centralizer_iff.mpr
    intro y hy
    by_cases h : y ∈ w.U
    · exact (u _ h).symm
    simpa using ((u _ (off idx hy h (sqK hb) out)).mul_right
      ((evenC d iz _ hz).2 _ hb).inv_right).symm.eq
  have tj : T w ≤ w.HN := fun _ hx => Stationary.strict (le_refl (C w))
    (by rw [relIndex_eq_one.mpr le_rfl];decide) hx.2.2 (le_centralizer_iff.mp fixes hx)
  obtain ⟨z,hz,zm⟩ := SetLike.not_le_iff_exists.mp d.nc
  obtain ⟨y,hy,v,hv,eq⟩ := mem_sup_of_normal_right.mp (testT d (sameSq z hz zm)
    ((cent (T w)).mul_mem ((cent (T w)).inv_mem (fixes z hz)) fix))
  have low : (centralizer ({t^2} : Set P)).relIndex (K w) ≤ 2 := by
    rwa [size] at sm
  have ex : ¬ centralizer ({t^2} : Set P) ⊓ K w ≤ w.N := by
    intro le
    have h := relIndex_le_of_le_left le (rel_ne_zero _ (K w))
    rw [inf_relIndex_right,← relIndex_sup_right,d.full,relIndex_top_right,w.indexN] at h
    omega
  obtain ⟨k,hk,kn⟩ := SetLike.not_le_iff_exists.mp ex
  have eq' : z*v*y = t^2 := by
    have cv : Commute y v := mem_centralizer_iff.mp (mem_B.mp hv).2.2 _ hy.2.2
    rw [mul_assoc,← cv.eq,eq,mul_inv_cancel_left]
  have m : z*v ∉ w.M := fun h => zm ((w.M.mul_mem_cancel_right (d.c.safe hv).1).mp h)
  apply high d tj hk.2 kn ((C w).mul_mem hz (Stationary.centerK _ hv)) m
  have co : Commute (z*v*y) k := by sorry





















































private abbrev sqr (X : Subgroup P) := squareRule.inside X
private abbrev sr := Escape.bracketRule squareRule CD.bottomRule

private theorem srEq (X : Subgroup P) : sr.inside X = ⁅sqr X,cdK X⁆ :=
  Subgroup.map_commutator _ _ _

-- It suffices to bound the commutators of individual squares.
private theorem sqcomm {Y V : Subgroup P} [V.Normal]
    (h : ∀ x ∈ X, ∀ y ∈ Y, ⁅x^2,y⁆ ∈ V) : ⁅sqr X,Y⁆ ≤ V := by
  let q := QuotientGroup.mk' V
  have eq : (sqr X).map q ≤ centralizer (Y.map q : Set (P ⧸ V)) := by sorry














private theorem mixedSq (d : Data w) (tc : T w ≤ C w) (X : Subgroup P) :
    sqr X ≤ sqr w.N ⊔ w.HN := by
  apply square_le.mpr
  intro x _
  obtain ⟨b,hb,g,hg,rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ K w ⊔ w.N by rw [d.full];exact mem_top _)
  have aux : (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
    have e := (ab hb (brT hb g).1).eq
    calc
      _ = b * ⁅g,b⁆ * b * g^2 := by sorry
















-- With T contained in C, [Φ(G),K_G] is constant on the three lines.
-- If D is covered by Φ(N)J the same subgroup occurs on M by the square identity.
private theorem cyclic (d : Data w) (tc : T w ≤ C w) (dn : w.D ≤ sqr w.N ⊔ w.HN)
    (out : ¬ sqr w.N ≤ w.HN) : False := by
  have nz : sr.inside w.N ≠ ⊥ := by
    rw [srEq]
    intro h
    apply out
    intro x hx
    exact Stationary.strict (le_refl (C w)) (by rw [relIndex_eq_one.mpr le_rfl];decide)
      (squareRule.inside_le _ hx) (commutator_eq_bot_iff_le_centralizer.mp h hx)
  have ub : ⁅sqr w.N ⊔ w.HN,C w⁆ ≤ sr.inside w.N := by
    apply Stationary.comm_join
    · exact (srEq _).ge
    rw [commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp
      (N12.commute_HK w.N))]
    exact bot_le
  have sub : sr.inside w.M ≤ sr.inside w.N := by sorry


































private theorem order_drop (d : Data w) (j : w.imageN = 2)
    (fj : F w ≤ w.HN) (nj : sqr w.N ≤ w.HN) : False := by
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨e⟩ := w.iso
  have he : w.D.relIndex w.HN = 2 := by
    rw [← relIndex_sup_right];exact j
  have hj : w.HN.relIndex w.D = 2 := (projectJ d).trans j
  have even (z : P) (hz : z ∈ w.HN) : f z ^ 2 = 1 := by
    rw [← map_pow]
    exact (kf _).mpr (sq2 he hz).1
  have l : L w = F w ⊔ w.W := by
    have le : F w ⊔ w.W ≤ L w :=
      le_inf (sup_le fj ((Stationary.centerK _).trans (Stationary.val_pair _)))
        (sup_le inf_le_right d.c.safe)
    have lc := card (show L w ≤ w.D from inf_le_right)
    have i : (L w).relIndex w.D = 2 := by rw [L,inf_relIndex_right,hj]
    rw [i,← card (show F w ⊔ w.W ≤ w.D from le.trans inf_le_right),FW d] at lc
    exact (eq_of_le_of_card_ge le (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) lc).le).symm
  let p : w.M →* Four := f.comp (w.N.subtype.comp e.toMonoidHom)
  have odd (x : w.M) (xd : (x : P) ∈ w.D) (xj : (x : P) ∉ w.HN) :
      p x ^ 2 ≠ 1 := by
    intro ep
    have fe (y : w.M) (hy : (y : P) ∈ w.HM) : p y ^ 2 = 1 :=
      even _ ((Escape.rule_mem CD.topRule e y).mpr hy)
    have we (y : w.M) (hy : (y : P) ∈ w.W) : p y ^ 2 = 1 := by
      rw [← map_pow,show y^2 = 1 from Subtype.ext (by
        rw [Subgroup.coe_pow,Subgroup.coe_one];exact (mem_B.mp hy).2.1),map_one]
    have le (y : w.M) (hy : (y : P) ∈ L w) : p y ^ 2 = 1 := by
      rw [l] at hy
      obtain ⟨a,ha,b,hb,eq⟩ := mem_sup_of_normal_right.mp hy
      let u : w.M := ⟨a,ha.2.1⟩
      let v : w.M := ⟨b,(d.c.safe hb).1⟩
      have ev : u*v = y := Subtype.ext eq
      rw [← ev,map_mul,mul_pow,fe u ha.1,we v hb,mul_one]
    have de (y : w.M) (hy : (y : P) ∈ w.D) : p y ^ 2 = 1 := by
      by_cases ny : (y : P) ∈ w.HN
      · exact le y ⟨ny,hy⟩
      have t := le (y*x) ⟨off hj hy ny xd xj,w.D.mul_mem hy xd⟩
      rwa [map_mul,mul_pow,ep,mul_one] at t
    obtain ⟨t,ht,tm⟩ := w.square_outside d.c.full
    obtain ⟨y,ey⟩ := e.surjective ⟨t,ht⟩
    obtain ⟨a,ha,b,hb,eq⟩ := splitM d y.property
    let u : w.M := ⟨a,CD.bottomRule.inside_le _ ha⟩
    let v : w.M := ⟨b,hb.1⟩
    have py : p y ^ 2 = 1 := by
      rw [← show u*v = y from Subtype.ext eq,map_mul,mul_pow,fe u (Stationary.val_pair _ ha),
        de v hb,mul_one]
    apply tm
    apply (kf _).mp
    rw [map_pow]
    change f (e y : P) ^ 2 = 1 at py
    rwa [ey] at py
  obtain ⟨u,hu,un⟩ := SetLike.not_le_iff_exists.mp (noW d)
  let u' : w.M := ⟨u,(d.c.safe hu).1⟩
  let v := e u'
  have vn : (v : P) ∉ w.HN := mt (Escape.rule_mem CD.topRule e u').mp un
  have v2 : (v : P)^2 = 1 := by
    have h : (u')^2 = 1 := Subtype.ext (by
      rw [Subgroup.coe_pow,Subgroup.coe_one];exact (mem_B.mp hu).2.1)
    rw [← Subgroup.coe_pow,show v^2 = 1 from (map_pow e u' 2).symm.trans
      (by rw [h,map_one]),Subgroup.coe_one]
  have vm : (v : P) ∉ w.M := by
    intro hv
    exact odd ⟨v,hv⟩ ⟨hv,v.property⟩ vn (by
      rw [← map_pow,show (⟨v,hv⟩ : w.M)^2 = 1 from Subtype.ext (by
        rw [Subgroup.coe_pow,Subgroup.coe_one];exact v2),map_one])
  classical
  have ex : ∃ k : ℕ, ∃ x : w.M, (x : P) ∈ w.D ∧ (x : P) ∉ w.HN ∧ x^(2^k) = 1 := by
    obtain ⟨x,hx,hn⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.D ≤ w.HN from fun h =>
      by rw [relIndex_eq_one.mpr h] at hj;contradiction)
    obtain ⟨k,hk⟩ := w.two.to_subgroup w.M (⟨x,hx.1⟩ : w.M)
    exact ⟨k,_,hx,hn,hk⟩
  obtain ⟨x,xd,xj,xp⟩ := Nat.find_spec ex
  have xo := odd x xd xj
  cases hk : Nat.find ex with
  | zero =>
    rw [hk,pow_zero,pow_one] at xp
    exact xo (by rw [xp,map_one,one_pow])
  | succ k =>
    have pos : 1 ≤ k := by
      by_contra! hn
      rw [hk,show k = 0 by omega] at xp
      exact xo (by rw [← map_pow,show x^2 = 1 from xp,map_one])
    rw [hk,pow_succ',pow_mul] at xp
    let z : w.N := v * (e x)^2
    have zm : (z : P) ∈ w.M := by
      apply (kf _).mp
      have q : f (v : P)^2 = 1 := by rw [← map_pow,v2,map_one]
      change f (e x : P)^2 ≠ 1 at xo
      change f (w.N.subtype (v * (e x)^2)) = 1
      rw [map_mul,map_pow,map_mul,map_pow]
      exact (by decide : ∀ a b : Four, a^2 = 1 → a ≠ 1 → b^2 ≠ 1 → a*b^2 = 1)
        _ _ q (mt (kf _).mp vm) xo
    have zn : (z : P) ∉ w.HN := by
      have t := square_le.mp nj (e x : P) (e x).property
      exact fun h => vn ((w.HN.mul_mem_cancel_right t).mp (by
        simpa only [z,Subgroup.coe_mul,Subgroup.coe_pow] using h))
    have cv : Commute v (e x) := by
      change e u' * e x = e x * e u'
      rw [← map_mul,← map_mul]
      exact congrArg e (Subtype.ext (mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ xd.2).symm)
    have zp : z^(2^k) = 1 := by
      have q : v^(2^k) = 1 := by sorry
















































































































private theorem small_case (d : Data w) (j : w.imageN = 2) (a : O4.a w = 1) : False := by
  have tc : T w ≤ C w := (relIndex_eq_one.mp (d.ii.trans a)).trans inf_le_right
  have fj : F w ≤ w.HN := (relIndex_eq_one.mp a).trans inf_le_right
  by_cases h : sqr w.N ≤ w.HN
  · exact order_drop d j fj h
  apply cyclic d tc _ h
  have ex : ∃ x ∈ w.N, x^2 ∉ w.HN := by
    by_contra! he
    exact h (square_le.mpr he)
  obtain ⟨x,hx,xj⟩ := ex
  obtain ⟨z,hz,zm⟩ := SetLike.not_le_iff_exists.mp d.nc
  have hj : w.HN.relIndex w.D = 2 := (projectJ d).trans j
  have zJ := Stationary.val_pair _ hz
  have e : w.D.relIndex w.HN = 2 := by rw [← relIndex_sup_right];exact j
  have l : ∃ y ∈ w.D, y ∉ w.HN ∧ y ∈ sqr w.N ⊔ w.HN := by sorry
































end SF4

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, excluding e = 4, j = 2 and
the remaining index-four case j = 4 (scalar triple ranks). -/
theorem leaf_O4_strictFour (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictFour w) : False := by sorry







/-- [OPEN] L2/leaf_O4_draft.md, residual equal weight, e ≥ 4, j = 2. -/
theorem leaf_O4_equalEven (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalEven w) : False := by sorry



/-- [OPEN] L2/leaf_O4_draft.md, residual equal weight, e ≥ 4, j = 4. -/
theorem leaf_O4_equalMixed (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalMixed w) : False := by sorry



namespace O4

def k (w : Witness P) := (I w).relIndex (cdK w.M ⊓ w.HN)

def singletonTops (w : Witness P) : Prop :=
  w.HM = cdK w.M ∧ w.HN = cdK w.N ∧ w.HM ⊓ w.HN = I w

open Subgroup

-- At k = 1 the central factor K_M supplements X in H_M. Its derived
-- subgroup therefore comes from X, so descent applies to the CD tops.
private theorem singleton_of_one {w : Witness P} (c : w.Branch 1 1)
    (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤) (hk : k w = 1) : singletonTops w := by
  have eq : X₀ w ⊓ cdK w.M = I w := by
    refine le_antisymm (le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      (relIndex_eq_one.mp hk)) ?_
    exact le_inf (le_inf (inf_le_left.trans (Stationary.val_pair _))
      (inf_le_right.trans (Stationary.val_pair _))) inf_le_left
  have gen : X₀ w ⊔ cdK w.M = w.HM := by
    have b := Stationary.prod_bound (X₀ w) (cdK w.M)
    rw [eq, ← Stationary.card_idx (show I w ≤ cdK w.M from inf_le_left),
      qB c hb plane, ← mul_assoc, mul_right_comm, ← q4 plane,
      Stationary.card_idx (show X₀ w ≤ w.HM from inf_le_left)] at b
    exact eq_of_le_of_card_ge (sup_le inf_le_left (Stationary.val_pair _))
      (Nat.le_of_mul_le_mul_right b Nat.card_pos)
  have : w.HN.Normal := CD.topRule.inside_normal _
  have inc : ⁅w.HM,w.HM⁆ ≤ ⁅w.HN,w.HN⁆ := by
    have z : ⁅cdK w.M,w.HM⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (Stationary.kcomm _)
    have z' : ⁅X₀ w,cdK w.M⁆ ≤ ⁅w.HN,w.HN⁆ := by sorry












































end O4

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §§4, 11; L3/leaf_O4_strictEven_review.md §5.
For j = 2, n = 1 means 2a = e. The e = 8 exclusion applies at every k. -/
theorem split_O4_strictEven (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w) :
    (2 * O4.a w = O4.e w ∧ O4.k w = 1) ∨
    (2 * O4.a w = O4.e w ∧ O4.k w = 2) ∨
    (2 * O4.a w = O4.e w ∧ O4.e w = 8) ∨
    (2 * O4.a w = O4.e w ∧ 16 ≤ O4.e w ∧ 4 ≤ O4.k w) ∨
    (2 * O4.a w < O4.e w ∧ O4.k w = 1 ∧ O4.singletonTops w) ∨
    (2 * O4.a w < O4.e w ∧ 2 ≤ O4.k w) := by
  have large : 8 ≤ O4.e w := h.2.1
  rcases h.2.2.2.2.1.eq_or_lt with full | partialProd
  · by_cases small : O4.k w < 4
    · rcases O4.nextFour w small with one | two
      · exact Or.inl ⟨full, one⟩
      · exact Or.inr (Or.inl ⟨full, two⟩)
    right; right
    by_cases eight : O4.e w = 8
    · exact Or.inl ⟨full, eight⟩
    refine Or.inr (Or.inl ⟨full, ?_, Nat.le_of_not_lt small⟩)
    obtain ⟨i, hi⟩ := O4.powIdx w w.HM w.M
    change O4.e w = 2 ^ i at hi
    have bound : 4 ≤ i := by sorry






























namespace O4

open Subgroup
open scoped commutatorElement

-- For singleton tops, both factors are abelian. Their commutators lie
-- in the elementary centre of M, so every square of M is central.
private theorem fullOneSquares {w : Witness P}
    (gen : w.M ≤ cdK w.M ⊔ cdK w.N) (iu : I w = w.U) :
    squareRule.inside w.M ≤ zRule.inside w.M := by sorry






















end O4

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §§3–4. -/
theorem leaf_O4_strictEven_fullOne (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.k w = 1) : False := by
  obtain ⟨hm,hn,_⟩ := O4.singleton_of_one c hb plane row.2
  have fill : 4 * O4.a w = O4.e w * w.imageN := by sorry



















namespace O4.FullTwo

open Subgroup
open scoped commutatorElement
attribute [local instance] Rule.inside_normal

variable {w : Witness P} {X Y : Subgroup P} {b g t : P}

private abbrev T₀ (w : Witness P) := cdK w.M ⊓ w.HN
private abbrev Φ (X : Subgroup P) := squareRule.inside X

private structure Data (w : Witness P) : Prop where
  c : w.Branch 1 1
  hb : w.b = 1
  full : cdK w.M ⊔ w.N = ⊤
  cover : w.M ≤ w.HM ⊔ w.HN
  iu : I w = w.U
  zd : centerD w = w.U ⊔ w.W
  idx : w.U.relIndex (T₀ w) = 2

private theorem uc (d : Data w) (hg : g ∈ w.HN) (hu : t ∈ w.U) : Commute g t :=
  SF4.commute hg (show t ∈ I w from d.iu.ge hu).2

private theorem bj (hg : g ∈ w.HN) (hb : b ∈ cdK w.M) : ⁅g,b⁆ ∈ T₀ w :=
  ⟨Escape.norm_bracket _ hb g, Escape.flip_mem (Escape.norm_bracket _ hg b)⟩

private theorem bm (d : Data w) (hg : g ∈ w.M) (hb : b ∈ cdK w.M) : ⁅g,b⁆ ∈ T₀ w := by sorry





private theorem bs (d : Data w) (hb : b ∈ cdK w.M) : b^2 ∈ T₀ w := by sorry










-- The image of the square operator factors through T₀/U in the sense
-- that [g²,B] is contained in the image of [g,-] on T₀.
private theorem phiM (d : Data w) : Φ w.M ≤ w.HM := by
  refine square_le.mpr fun g hg => SF4.small (w.M.pow_mem hg _) ?_
  let δ := (SF4.diff w.M g).comp (inclusion (show T₀ w ≤ cdK w.M from inf_le_left))
  have sub : (SF4.diff w.M (g^2)).range ≤ δ.range := by sorry

















private theorem phiN (d : Data w) : Φ w.N ≤ w.HN := by sorry





private theorem cut (d : Data w) (ht : t ∈ T₀ w)
    (hc : t ∈ cent w.M) : t ∈ w.U := by
  have z : t ∈ centerD w := ⟨⟨CD.bottomRule.inside_le _ ht.1, CD.topRule.inside_le _ ht.2⟩,
    centralizer_le inf_le_left hc⟩
  have h : centerD w ≤ cdK w.N := by sorry








private theorem productSq (hb : b ∈ cdK w.M) (g : P) :
    (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
  calc
    _ = b * ⁅g,b⁆ * b * g^2 := by sorry






private theorem split (d : Data w) (x : P) : ∃ b ∈ cdK w.M, ∃ g ∈ w.N, b*g = x :=
  mem_sup_of_normal_right.mp (show x ∈ cdK w.M ⊔ w.N by rw [d.full]; exact mem_top _)

private theorem phiBound (d : Data w) : Φ w.M ≤ Φ w.D ⊔ T₀ w := by sorry








private theorem phiMono (h : X ≤ Y) : Φ X ≤ Φ Y :=
  square_le.mpr fun _ hx => square_le.mp le_rfl _ (h hx)

-- The square comparison only needs the supplement B itself here.
private theorem obstruction (d : Data w) (sq : ∀ b ∈ cdK w.M, b^2 ∈ w.U)
    (act : ∀ g ∈ w.M, ∀ b ∈ cdK w.M, ⁅g,b⁆ ∈ w.U) : False := by
  let S := Φ w.D
  have sh : S ≤ w.HM := (phiMono inf_le_left).trans (phiM d)
  have u : w.W ⊓ S ≤ w.U := by
    intro x hx
    have h : x ∈ cent w.D := centralizer_le (show w.D ≤ w.N from inf_le_right)
      (mem_B.mp hx.1).2.2
    refine mem_B.mpr ⟨(d.c.safe hx.1).1,(mem_B.mp hx.1).2.1,mem_centralizer_iff.mpr ?_⟩
    intro y hy
    obtain ⟨b,hb,g,hg,rfl⟩ := split d y
    have gd : g ∈ w.D := ⟨(w.M.mul_mem_cancel_left (CD.bottomRule.inside_le _ hb)).mp hy,hg⟩
    exact (SF4.commute (sh hx.2) hb).symm.mul_left (mem_centralizer_iff.mp h _ gd)
  have up : Φ w.M ⊔ w.U ≤ S ⊔ w.U := by
    refine sup_le (square_le.mpr ?_) le_sup_right
    intro y hy
    obtain ⟨b,hb,g,hg,rfl⟩ := split d y
    have gm := (w.M.mul_mem_cancel_left (CD.bottomRule.inside_le _ hb)).mp hy
    rw [productSq hb]
    exact mul_mem (mem_sup_right (act _ gm _ hb))
      (mul_mem (mem_sup_right (sq _ hb)) (mem_sup_left (square_le.mp le_rfl _ ⟨gm,hg⟩)))
  have cmp : Nat.card ↥(S ⊔ w.U) ≤ Nat.card ↥(S ⊔ w.W) := by
    rw [SF4.sup_card,SF4.sup_card,show Nat.card w.U = Nat.card w.W from
      centerRule.card_inside w.iso.some]
    apply Nat.mul_le_mul_left
    have hi := relIndex_le_of_le_left u (rel_ne_zero _ S)
    rwa [inf_relIndex_right] at hi
  have iso : Nat.card ↥(Φ w.M ⊔ w.U) = Nat.card ↥(Φ w.N ⊔ w.W) := by sorry






































private theorem factor (d : Data w) {p : P} (hp : p ∈ T₀ w) (np : p ∉ w.U)
    (ht : t ∈ T₀ w) (nt : t ∉ w.U) : ∃ u ∈ w.U, t = u*p :=
  ⟨_,twoCoset d.idx ht hp nt np,by group⟩

private theorem sameSq (d : Data w) {p : P} (hp : p ∈ T₀ w) (np : p ∉ w.U)
    (ht : t ∈ T₀ w) (nt : t ∉ w.U) : t^2 = p^2 := by sorry




-- If the nonzero coset consisted of involutions, each g for which
-- [g,b] lies in that coset would fix it pointwise, since g² centralizes B.
private theorem moved (d : Data w) :
    ∃ m ∈ w.M, ∃ b ∈ cdK w.M, ⁅m,b⁆ ∉ w.U ∧ ⁅m,b⁆^2 ≠ 1 ∧ b^2 ∉ w.U := by
  have ex : ∃ m ∈ w.M, ∃ b ∈ cdK w.M, ⁅m,b⁆ ∉ w.U := by
    by_contra! act
    refine obstruction d ?_ act
    intro b hb
    refine cut d (bs d hb) (mem_centralizer_iff.mpr ?_)
    intro g hg
    exact commutatorElement_eq_one_iff_mul_comm.mp
      ((SF4.square hb g).trans (mem_B.mp (act g hg b hb)).2.1)
  obtain ⟨m,hm,b,hb,np⟩ := ex
  have hp := bm d hm hb
  have nz : ⁅m,b⁆^2 ≠ 1 := by
    intro sq
    have fix (g : P) (hg : g ∈ w.M) (ng : ⁅g,b⁆ ∉ w.U) : Commute g ⁅m,b⁆ := by
      have q := commutatorElement_eq_one_iff_mul_comm.mpr
        (SF4.commute (phiM d (square_le.mp le_rfl _ hg)) hb)
      rw [SF4.twice hb,sameSq d hp np (bm d hg hb) ng,sq,mul_one] at q
      have fg : Commute g ⁅g,b⁆ := commutatorElement_eq_one_iff_mul_comm.mp q
      obtain ⟨u,hu,eq⟩ := factor d (bm d hg hb) ng hp np
      rw [eq]
      exact (show Commute g u from mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ hg).mul_right fg
    apply np
    refine cut d hp (mem_centralizer_iff.mpr ?_)
    intro g hg
    by_cases ng : ⁅g,b⁆ ∈ w.U
    · have out : ⁅m*g,b⁆ ∉ w.U := by sorry



































private theorem goodLift (d : Data w) : ∃ b ∈ cdK w.M, b ∉ w.N ∧ b^2 ∈ w.U := by sorry














private abbrev br := Escape.bracketRule CD.topRule allRule

private theorem brEq (X : Subgroup P) : br.inside X = ⁅cdH X,X⁆ := by sorry




private theorem squareOnEq (A : Rule) (X : Subgroup P) :
    (Escape.squareOn A).inside X = Φ (A.inside X) := by sorry




private theorem goodLine (d : Data w) :
    ∃ G, w.Intermediate G ∧ Φ ⁅w.HN,G⁆ ≤ Φ ⁅w.HN,w.N⁆ := by
  obtain ⟨m,hm,a,ha,np,nz,_⟩ := moved d
  obtain ⟨b,hb,bn,sb⟩ := goodLift d
  obtain ⟨G,hg,bg⟩ := w.covered b
  have sub : ⁅w.HN,G⁆ ≤ ⁅w.HN,w.N⁆ ⊔ w.U := by
    refine commutator_le.mpr ?_
    intro j hj g h
    by_cases gn : g ∈ w.N
    · exact mem_sup_left (Escape.bracket hj gn)
    have jb : ⁅j,b⁆ ∈ w.U := by sorry
























private theorem lineSq (d : Data w) (hg : w.Intermediate X) :
    Φ ⁅w.HN,X⁆ = Φ ⁅w.HN,w.N⁆ := by sorry







private theorem brPhi : ⁅w.HN,w.N⁆ ≤ Φ w.N := by
  refine commutator_le.mpr ?_
  intro x hx y hy
  have xn := CD.topRule.inside_le w.N hx
  have eq : ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y^2)⁻¹ := by sorry











private theorem jbSq (d : Data w) (hg : g ∈ w.HN) (b : P) : ⁅g,b⁆^2 ∈ Φ (Φ w.N) := by sorry





private theorem tSquares (d : Data w) :
    Φ (T₀ w) ≤ Φ (Φ w.N) ∧ Φ (Φ w.N) ≠ ⊥ := by
  obtain ⟨m,hm,b,hb,np,nz,_⟩ := moved d
  have y : ⁅m,b⁆^2 ∈ Φ (Φ w.N) := by sorry













private theorem jAction (d : Data w) (hg : g ∈ w.HN) (ht : t ∈ T₀ w) :
    ⁅g,t⁆ ∈ Φ (Φ w.N) := by sorry









private theorem kernels (d : Data w) : Φ (Φ w.M) ≤ Φ (Φ w.N) := by sorry








private theorem inLine (d : Data w) (X : Subgroup P) : Φ X ⊓ w.HN ≤ T₀ w ⊔ Φ w.N := by
  have s : Φ X ≤ cdK w.M ⊔ Φ w.N := by sorry












private def truncRule : Rule where
  obj G _ _ := squareRule.obj G ⊓ CD.topRule.obj G
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv,mem_inf,mem_inf,← squareRule.transport e,← CD.topRule.transport e,
      mem_map_equiv,mem_map_equiv]

private theorem truncEq (X : Subgroup P) : truncRule.inside X = Φ X ⊓ cdH X := by sorry









private theorem finish (d : Data w) : False := by sorry















end O4.FullTwo

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §§4–5. -/
theorem leaf_O4_strictEven_fullTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.k w = 2) : False := by sorry







namespace O4.Eight
open Subgroup
open scoped commutatorElement
attribute [local instance] Rule.inside_normal

private abbrev B₀ (w : Witness P) := cdK w.M
private abbrev C (w : Witness P) := cdK w.N
private abbrev T (w : Witness P) := B₀ w ⊓ w.D
private abbrev C₁ (w : Witness P) := w.HM ⊓ C w

private structure Data (w : Witness P) : Prop where
  c : w.Branch 1 1
  hb : w.b = 1
  gen : B₀ w ⊔ w.N = ⊤
  nc : ¬ C w ≤ w.M
  ie : I w = w.U
  zd : centerD w = w.U ⊔ w.W
  tj : T w ≤ w.HN
  te : (T w).relIndex (B₀ w) = 4
  ut : w.U.relIndex (T w) = 4
  ci : (C₁ w).relIndex (C w) = 4
  ne : w.HN.relIndex w.N = 8
  me : w.HM.relIndex w.M = 8
  j : w.imageN = 2
  fill : w.M ≤ w.HM ⊔ w.HN

variable {w : Witness P} {b y x : P}

private theorem setup (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : strictEven w)
    (row : 2 * a w = e w ∧ e w = 8) : Data w := by
  obtain ⟨gen,nc,_,ci⟩ := SF4.setup hb h.1
  have j := h.2.2.1
  have aa : a w = 4 := by omega
  have ie := (h.2.2.2.2.2 row.1).1
  have te : (T w).relIndex (B₀ w) = 4 := by
    rw [T,inf_relIndex_left]
    exact idx4 gen (best w.M).right
  have u : I w ≤ T w := le_inf inf_le_left (iLe w)
  have ut := relIndex_mul_relIndex _ _ _ u (show T w ≤ B₀ w from inf_le_left)
  rw [te,qB c hb plane,aa] at ut
  have it : (I w).relIndex (T w) = 4 := by omega
  have t : B₀ w ⊓ w.HN ≤ T w :=
    le_inf inf_le_left (inf_le_inf (best w.M).right (best w.N).left)
  have eq : B₀ w ⊓ w.HN = T w := by
    by_cases small : k w < 4
    · rcases nextFour w small with one | two
      · exact (leaf_O4_strictEven_fullOne w c hb plane hs h ⟨row.1,one⟩).elim
      · exact (leaf_O4_strictEven_fullTwo w c hb plane hs h ⟨row.1,two⟩).elim
    apply eq_of_le_of_card_ge t
    rw [← Stationary.card_idx u,it,← Stationary.card_idx
      (show I w ≤ B₀ w ⊓ w.HN from inf_le_inf le_rfl (Stationary.val_pair _))]
    exact Nat.mul_le_mul_left _ (not_lt.mp small)
  rw [eq,te] at ci
  refine ⟨c,hb,gen,nc,ie,(h.2.2.2.2.2 row.1).2,eq.ge.trans inf_le_right,te,ie ▸ it,ci,?_,row.2,j,
    (sat c plane).2 (by rw [aa,row.2,j])⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥w.HN))
  rw [Stationary.card_idx (best w.N).left,← Nat.card_congr w.iso.some.toEquiv,
    show Nat.card w.HN = Nat.card w.HM from (CD.topRule.card_inside w.iso.some).symm,
    ← row.2]
  exact (Stationary.card_idx (best w.M).left).symm

private theorem fixed (d : Data w) (bb : b ∈ B₀ w) (bn : b ∉ w.N)
    (cy : y ∈ C w) (co : Commute y b) : y ∈ C₁ w := by
  obtain ⟨G,hg,bg⟩ := w.covered b
  let A := C w ⊓ centralizer ({b} : Set P)
  have la : C₁ w ≤ A := fun _ h =>
    ⟨h.2,mem_centralizer_singleton_iff.mpr (SF4.commute h.1 bb)⟩
  have eq : C₁ w = A := by
    by_contra ne
    have prod := relIndex_mul_relIndex _ _ _ la (show A ≤ C w from inf_le_left)
    rw [d.ci] at prod
    have lo : 2 ≤ (C₁ w).relIndex A := by
      have n := mt relIndex_eq_one.mp (lt_of_le_of_ne la ne).not_ge
      have nz := rel_ne_zero (C₁ w) A
      omega
    have up : A.relIndex (C w) ≤ 2 := by
      have e := (Nat.mul_le_mul_right (A.relIndex (C w)) lo).trans prod.le
      omega
    have gc := (SF4.line d.hb hg).2.1
    have m := Stationary.strict (show A ≤ cdK G by rw [gc];exact inf_le_left)
      (by rw [gc];exact up) bg (mem_centralizer_iff.mpr fun _ hy =>
        mem_centralizer_singleton_iff.mp hy.2)
    rw [(SF4.line d.hb hg).1] at m
    exact bn ((best w.N).left m)
  exact eq.ge ⟨cy,mem_centralizer_singleton_iff.mpr co⟩

private theorem br (d : Data w) (cy : y ∈ C w) (bb : b ∈ B₀ w) : ⁅y,b⁆ ∈ w.U :=
  d.ie.le ⟨Escape.norm_bracket _ bb _,Escape.flip_mem (Escape.norm_bracket _ cy _)⟩

private theorem choose (d : Data w) (cy : y ∈ C w) :
    ∃ b ∈ B₀ w, b ∉ w.N ∧ ⁅b,y⁆ ∈ w.R := by
  have miss {G : Subgroup P} (ng : w.N ≤ G) (gt : G < ⊤) : ¬ B₀ w ≤ G :=
    fun le => gt.not_ge (d.gen.ge.trans (sup_le le ng))
  obtain ⟨a,ba,an⟩ := SetLike.not_le_iff_exists.mp
    (miss le_rfl (lt_top_iff_ne_top.mpr (fun eq => by
      have i := w.indexN; rw [eq,index_top] at i; contradiction)))
  by_cases ha : ⁅y,a⁆ ∈ w.R
  · exact ⟨a,ba,an,Escape.flip_mem ha⟩
  obtain ⟨G,hg,ag⟩ := w.covered a
  obtain ⟨v,bv,vg⟩ := SetLike.not_le_iff_exists.mp (miss hg.1.le hg.2)
  by_cases hv : ⁅y,v⁆ ∈ w.R
  · exact ⟨v,bv,fun h => vg (hg.1.le h),Escape.flip_mem hv⟩
  refine ⟨a*v,(B₀ w).mul_mem ba bv,fun h => vg ((G.mul_mem_cancel_left ag).mp (hg.1.le h)),
    Escape.flip_mem ?_⟩
  change SF4.diff w.M y ((⟨a,ba⟩ : B₀ w) * ⟨v,bv⟩) ∈ w.R
  rw [map_mul]
  exact SF4.off (rIdx d.c d.hb) (br d cy ba) ha (br d cy bv) hv

private theorem cross (d : Data w) (cy : y ∈ C w) (bb : b ∈ B₀ w) (x : P) :
    MulAut.conj x ⁅b,y⁆ = ⁅b,⁅x,y⁆⁆ * ⁅b,y⁆ := by
  have a : ⁅x,b⁆ ∈ w.HN := d.tj (SF4.brT bb x)
  have yc : MulAut.conj x y ∈ C w := (CD.bottomRule.inside_normal w.N).conj_mem y cy x
  have ay := SF4.commute a yc
  have az := SF4.commute a (Escape.norm_bracket _ yc b)
  rw [map_commutatorElement,conjDiff x b,Escape.mul_bracket,
    commutatorElement_eq_one_iff_mul_comm.mpr ay,mul_one,az.mul_inv_cancel]
  rw [conjDiff x y]
  exact map_mul (SF4.diff w.N b) (⟨_,Escape.norm_bracket _ cy x⟩ : C w) ⟨y,cy⟩

-- The action of P on C/C₁ is trivial: for each y the central part of its
-- difference map has an exterior direction, with kernel exactly C₁ on C.
private theorem image (d : Data w) (cy : y ∈ C w) (x : P) : ⁅x,y⁆ ∈ C₁ w := by
  obtain ⟨b,bb,bn,r⟩ := choose d cy
  have e := cross d cy bb x
  rw [MulAut.conj_apply,show x * ⁅b,y⁆ * x⁻¹ = ⁅b,y⁆ from
    mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (mem_B.mp r).2.2 x (mem_top _))] at e
  exact fixed d bb bn (Escape.norm_bracket _ cy x)
    (commutatorElement_eq_one_iff_mul_comm.mp
      (mul_right_cancel (e.symm.trans (one_mul _).symm))).symm

private theorem central (d : Data w) (bb : b ∈ B₀ w) (cy : y ∈ C w) : ⁅b,y⁆ ∈ w.R := by
  refine mem_B.mpr ⟨mem_top _,(mem_B.mp (show ⁅b,y⁆ ∈ w.U from
    Escape.flip_mem (br d cy bb))).2.1,mem_centralizer_iff.mpr ?_⟩
  intro x _
  have e := cross d cy bb x
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (SF4.commute (image d cy x).1 bb).symm,
    one_mul,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at e
  exact e

private theorem cut (d : Data w) (hx : x ∈ T w) (h : x ∈ cent w.M) : x ∈ w.U := by
  have zd : x ∈ centerD w := ⟨hx.2,centralizer_le inf_le_left h⟩
  refine d.ie.le ⟨hx.1,?_⟩
  exact sup_le (d.ie.ge.trans inf_le_right) (Stationary.centerK _) (d.zd.le zd)

-- Pull back an element of U outside W. Its preimage centralizes W since
-- every involution in N belongs to the even coset or to D.
private theorem lift (d : Data w) :
    ∃ p ∈ T w, p ∉ w.U ∧ p^2 = 1 ∧ ∀ g ∈ w.M, ⁅g,p⁆ ∈ w.U := by
  obtain ⟨u,hu,uw⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ w.U ≤ w.W from fun h => movedU d.c
      (h.trans (show w.W ≤ cent w.N from fun _ hz => (mem_B.mp hz).2.2)))
  obtain ⟨v,hv,vo⟩ := SetLike.not_le_iff_exists.mp d.nc
  have even {a : P} (ha : a ∈ w.N) (a2 : a^2 = 1) : Commute a u := by
    have co : Commute v u := (mem_centralizer_iff.mp (evenK d.c d.hb hv) _ hu).symm
    rcases O4Two.even_split ((best w.N).right hv) vo (O4Two.even_bot d.c hv) ha
      (by rw [a2]; exact w.M.one_mem) with h | h
    · exact mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ h.1
    · have h' : Commute (a*v⁻¹) u := mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ h.1
      simpa using h'.mul_left co
  let e := w.iso.some
  let p := e.symm ⟨u,(ud d.c hu).2⟩
  have ep : (e p : P) = u := by simp [p]
  have pb : (p : P) ∈ B₀ w := (Escape.rule_mem CD.bottomRule e p).mp
    (by rw [ep]; exact (d.ie.ge hu).2)
  have pn : (p : P) ∉ w.U := fun h => uw (ep ▸ (Escape.rule_mem centerRule e p).mpr h)
  have p2 : (p : P)^2 = 1 := by
    change (↑(p^2) : P) = ↑(1 : w.M)
    apply congrArg Subtype.val
    apply e.injective
    rw [map_pow,map_one]
    apply Subtype.ext
    rw [coe_pow,ep,coe_one]
    exact (mem_B.mp hu).2.1
  have pc : w.W ≤ cent (zpowers (p : P)) := by
    apply le_centralizer_iff.mpr
    apply zpowers_le.mpr
    apply mem_centralizer_iff.mpr
    intro a ha
    let a' : w.M := ⟨a,(d.c.safe ha).1⟩
    have a2 : (e a' : P)^2 = 1 := by
      have aa : a'^2 = 1 := Subtype.ext (by rw [coe_pow,coe_one]; exact (mem_B.mp ha).2.1)
      rw [← coe_pow,← map_pow,aa,map_one,coe_one]
    change (↑(a'*p) : P) = ↑(p*a')
    apply congrArg Subtype.val
    apply e.injective
    rw [map_mul,map_mul]
    apply Subtype.ext
    rw [coe_mul,coe_mul,ep]
    exact even (e a').property a2
  have pt : zpowers (p : P) ≤ w.N := Classical.byContradiction fun no => movedW d.c no pc
  refine ⟨p,⟨pb,p.property,pt (mem_zpowers _)⟩,pn,p2,?_⟩
  intro g hg
  let a : w.M := ⟨g,hg⟩
  change (↑⁅a,p⁆ : P) ∈ centerRule.inside w.M
  apply (Escape.rule_mem centerRule e _).mp
  rw [map_commutatorElement]
  change ⁅(e a : P),(e p : P)⁆ ∈ w.W
  rw [ep]
  exact (rLe d.c d.hb).2 (conjU d.c d.hb _ hu)

-- The involutions of T contain a proper extension of U. Thus they have
-- index at most two, so all commutators with T are killed by squaring.
private theorem squareT (d : Data w) (hx : x ∈ T w) : x^2 ∈ w.U := by
  let S : Subgroup P :=
    { carrier := {t | t ∈ T w ∧ t^2 = 1}
      one_mem' := ⟨one_mem _,one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1,by
        rw [(SF4.ab ha.1.1 hb.1.1).mul_pow,ha.2,hb.2,one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1,by rw [inv_pow,ha.2,inv_one]⟩ }
  have us : w.U ≤ S := fun _ h => ⟨⟨(d.ie.ge h).1,ud d.c h⟩,(mem_B.mp h).2.1⟩
  have st : S ≤ T w := fun _ h => h.1
  obtain ⟨p,hp,np,p2,_⟩ := lift d
  have lo : w.U.relIndex S ≠ 1 := fun h => np (relIndex_eq_one.mp h ⟨hp,p2⟩)
  have idx := relIndex_mul_relIndex _ _ _ us st
  rw [d.ut] at idx
  have nz := rel_ne_zero w.U S
  have up := (Nat.mul_le_mul_right (S.relIndex (T w))
    (show 2 ≤ w.U.relIndex S by omega)).trans idx.le
  apply cut d ((T w).pow_mem hx _)
  apply mem_centralizer_iff.mpr
  intro g _
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [SF4.square hx.1]
  have gy : g*x*g⁻¹ ∈ T w := (inferInstance : (T w).Normal).conj_mem _ hx g
  have eq : ⁅g,x⁆ ∈ S := by
    rw [commutatorElement_def]
    by_cases xs : x ∈ S
    · have gy2 : (g*x*g⁻¹)^2 = 1 := by
        change (MulAut.conj g x)^2 = 1
        rw [← map_pow,show x^2 = 1 from xs.2,map_one]
      exact S.mul_mem ⟨gy,gy2⟩ (S.inv_mem xs)
    have ne : S.relIndex (T w) ≠ 1 := fun eq => xs (relIndex_eq_one.mp eq hx)
    have ny : g*x*g⁻¹ ∉ S := by
      intro h
      have gg : (MulAut.conj g x)^2 = 1 := h.2
      rw [← map_pow,(MulAut.conj g).map_eq_one_iff] at gg
      exact xs ⟨hx,gg⟩
    have sn := rel_ne_zero S (T w)
    exact SF4.off (by omega : S.relIndex (T w) = 2) gy ny ((T w).inv_mem hx)
      (mt inv_mem_iff.mp xs)
  exact eq.2

private theorem rotate {A B C D : Subgroup P} [D.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ D) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ D) : ⁅⁅A,B⁆,C⁆ ≤ D := by
  let q := QuotientGroup.mk' D
  have eq (Y : Subgroup P) : Y ≤ D ↔ Y.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  rw [eq,map_commutator,map_commutator] at h₁ h₂ ⊢
  exact commutator_commutator_eq_bot_of_rotate h₁ h₂

private theorem shrink (w : Witness P) {A B : Subgroup P} [A.Normal]
    (h : B ≤ A ⊔ ⁅B,⊤⁆) : B ≤ A := by
  have nil : Group.IsNilpotent P := w.two.isNilpotent
  have sub (n : ℕ) : B ≤ A ⊔ (⊤ : Subgroup P).lowerCentralSeries n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply h.trans
      refine sup_le le_sup_left ((commutator_mono ih le_rfl).trans ?_)
      exact Stationary.comm_join ((commutator_le_left _ _).trans le_sup_left) le_sup_right
  simpa only [Subgroup.lowerCentralSeries_nilpotencyClass,sup_bot_eq] using
    sub (Group.nilpotencyClass P)

private theorem middle4 {A E V : Subgroup P} (a : A ≤ E) (e : E ≤ V)
    (l : ¬ E ≤ A) (r : ¬ V ≤ E) (i : A.relIndex V = 4) :
    A.relIndex E = 2 ∧ E.relIndex V = 2 := by
  have h := relIndex_mul_relIndex _ _ _ a e
  rw [i] at h
  have p := rel_ne_zero A E
  have q := rel_ne_zero E V
  have x : A.relIndex E ≠ 1 := mt relIndex_eq_one.mp l
  have y : E.relIndex V ≠ 1 := mt relIndex_eq_one.mp r
  have u := (Nat.mul_le_mul_left (A.relIndex E) (show 2 ≤ E.relIndex V by omega)).trans h.le
  have v := (Nat.mul_le_mul_right (E.relIndex V) (show 2 ≤ A.relIndex E by omega)).trans h.le
  omega

private theorem trivial2 {A E : Subgroup P} [A.Normal] [E.Normal]
    (idx : A.relIndex E = 2) : ⁅E,⊤⁆ ≤ A := by
  rw [commutator_comm]
  apply commutator_le.mpr
  intro g _ t ht
  by_cases ha : t ∈ A
  · exact Escape.norm_bracket _ ha _
  have n : g*t*g⁻¹ ∉ A := by
    intro h
    exact ha (by simpa [mul_assoc] using (inferInstance : A.Normal).conj_mem _ h g⁻¹)
  exact SF4.off idx ((inferInstance : E.Normal).conj_mem _ ht g) n
    (E.inv_mem ht) (mt inv_mem_iff.mp ha)

private theorem small4 (w : Witness P) (A : Subgroup P) [A.Normal]
    (h : Nat.card A ≤ 4) : A ≤ Subgroup.upperCentralSeries P 2 := by
  have cc : ⁅A,⊤⁆ ≤ A := commutator_le_left _ _
  have low : Nat.card ↥(⁅A,(⊤ : Subgroup P)⁆) ≤ 2 := by
    by_cases k : A ≤ ⁅A,⊤⁆
    · have e := shrink w (A := ⊥) (B := A) (k.trans le_sup_right)
      rw [bot_unique e,commutator_bot_left]; simp
    have c := Stationary.card_idx cc
    have n := rel_ne_zero ⁅A,⊤⁆ A
    have m : (⁅A,⊤⁆ : Subgroup P).relIndex A ≠ 1 := mt relIndex_eq_one.mp k
    have t := (Nat.mul_le_mul_left (Nat.card ↥(⁅A,(⊤ : Subgroup P)⁆))
      (show 2 ≤ (⁅A,⊤⁆ : Subgroup P).relIndex A by omega)).trans (c.le.trans h)
    omega
  intro y hy
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro g
  rw [Subgroup.upperCentralSeries_one]
  exact mem_center_iff.mpr fun b => mem_centralizer_iff.mp
    (O3II.small_central low (commutator_mem_commutator hy (mem_top g))) b (mem_top b)

private abbrev fourth := Escape.bracketRule allRule third

private theorem fourth_eq (X : Subgroup P) :
    fourth.inside X = ⁅X,⁅X,⁅X,X⁆⁆⁆ := by
  change (⁅(⊤ : Subgroup X),⁅(⊤ : Subgroup X),⁅(⊤ : Subgroup X),(⊤ : Subgroup X)⁆⁆⁆).map
    X.subtype = _
  rw [map_commutator,map_commutator,map_commutator,← MonoidHom.range_eq_map,range_subtype]

private theorem fourth_mono {X Y : Subgroup P} (h : X ≤ Y) :
    fourth.inside X ≤ fourth.inside Y := by
  rw [fourth_eq,fourth_eq]
  exact commutator_mono h (commutator_mono h (commutator_mono h h))

-- A third-central supplement does not affect the fourth lower central term.
private theorem fourth_join (X : Subgroup P) [X.Normal] (A : Subgroup P)
    (a : A ≤ Subgroup.upperCentralSeries P 3) : fourth.inside (X ⊔ A) = fourth.inside X := by
  let Z := Subgroup.upperCentralSeries P
  let G := (⊤ : Subgroup P)
  have z (n : ℕ) : ⁅Z (n+1),G⁆ ≤ Z n := commutator_upperCentralSeries_top_le P n
  have ag : ⁅A,G⁆ ≤ Z 2 := (commutator_mono a le_rfl).trans (z 2)
  have ga : ⁅G,A⁆ ≤ Z 2 := by rw [commutator_comm]; exact ag
  have gg : ⁅⁅G,G⁆,A⁆ ≤ Z 1 :=
    rotate ((commutator_mono ga le_rfl).trans (z 1))
      ((commutator_mono ag le_rfl).trans (z 1))
  have gz : ⁅⁅G,G⁆,Z 2⁆ ≤ ⊥ := by
    apply rotate
    · rw [commutator_comm G (Z 2)]
      exact (commutator_mono (z 1) le_rfl).trans (z 0)
    · exact (commutator_mono (z 1) le_rfl).trans (z 0)
  have ggg : ⁅⁅G,⁅G,G⁆⁆,A⁆ ≤ ⊥ := by
    apply rotate ((commutator_mono gg le_rfl).trans (z 0))
    rw [commutator_comm]
    exact (commutator_mono le_rfl ag).trans gz
  have k : ⁅X ⊔ A,X ⊔ A⁆ ≤ ⁅X,X⁆ ⊔ Z 2 :=
    Stationary.comm_join (Stationary.comm_join' le_sup_left
      ((commutator_mono le_top le_rfl).trans (ga.trans le_sup_right)))
      ((commutator_mono le_rfl le_top).trans (ag.trans le_sup_right))
  have j : ⁅X ⊔ A,⁅X ⊔ A,X ⊔ A⁆⁆ ≤ ⁅X,⁅X,X⁆⁆ ⊔ Z 1 := by
    refine (commutator_mono le_rfl k).trans (Stationary.comm_join' ?_ ?_)
    · apply Stationary.comm_join le_sup_left
      rw [commutator_comm]
      exact (commutator_mono (commutator_mono le_top le_top) le_rfl).trans
        (gg.trans le_sup_right)
    · rw [commutator_comm]
      exact (commutator_mono le_rfl le_top).trans ((z 1).trans le_sup_right)
  refine le_antisymm ?_ (fourth_mono le_sup_left)
  rw [fourth_eq,fourth_eq]
  refine (commutator_mono le_rfl j).trans (Stationary.comm_join' ?_ ?_)
  · apply Stationary.comm_join le_rfl
    rw [commutator_comm]
    exact (commutator_mono (commutator_mono le_top (commutator_mono le_top le_top))
      le_rfl).trans (ggg.trans bot_le)
  · rw [commutator_comm]
    exact (commutator_mono le_rfl le_top).trans ((z 0).trans bot_le)

private theorem fourth_zero (d : Data w) (out : ¬ Subgroup.upperCentralSeries P 3 ≤ w.N) :
    fourth.inside w.M = ⊥ := by
  let A := Subgroup.upperCentralSeries P 3
  have g : fourth.inside (⊤ : Subgroup P) = fourth.inside w.N := by
    by_cases h : A ⊔ w.N = ⊤
    · rw [← h,sup_comm]; exact fourth_join _ _ le_rfl
    have hg : w.Intermediate (A ⊔ w.N) :=
      ⟨⟨le_sup_right, fun k => out (le_sup_left.trans k)⟩,lt_top_iff_ne_top.mpr h⟩
    obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt hg.2
    obtain ⟨G,hG,hxG⟩ := w.covered x
    have : G.Normal := normal_of_index_eq_two (w.index_line hG).2
    have gen : G ⊔ A = ⊤ := by
      have b := L12.fills (show A ⊔ w.N ≤ ⊤ from le_top) (by
        rw [relIndex_top_right,(w.index_line hg).2]) (show G ≤ ⊤ from le_top)
        (fun k => hx (k hxG))
      rwa [sup_comm A w.N, ← sup_assoc, sup_eq_left.mpr hG.1.le] at b
    have e : fourth.inside (A ⊔ w.N) = fourth.inside w.N := by
      rw [sup_comm]; exact fourth_join _ _ le_rfl
    have comp := fourth.card_inside (w.overIso G _ hG.1 hG.2 hg.1 hg.2).some
    rw [e] at comp
    rw [← gen,fourth_join G A le_rfl]
    exact (eq_of_le_of_card_ge (fourth_mono hG.1.le) comp.le).symm
  have sub {Y : Subgroup P} : fourth.inside Y ≤ fourth.inside w.N :=
    (fourth_mono le_top).trans g.le
  have bot := Escape.common_zero w d.c.minimal fourth (fun G hg =>
    le_antisymm sub (fourth_mono hg.1.le)) (Or.inl sub)
  exact bot_unique (sub.trans bot.le)

private def fixing (E A : Subgroup P) [A.Normal] : Subgroup P :=
  let q := QuotientGroup.mk' A
  (centralizer (E.map q : Set (P ⧸ A))).comap q

private theorem fixing_iff {E A : Subgroup P} [A.Normal] :
    x ∈ fixing E A ↔ ∀ t ∈ E, ⁅x,t⁆ ∈ A := by
  unfold fixing
  dsimp only
  rw [mem_comap,mem_centralizer_iff]
  constructor
  · intro h t ht
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' A ⁅x,t⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (h _ (mem_map_of_mem _ ht)).symm
  · rintro h _ ⟨t,ht,rfl⟩
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h t ht)

private instance fixNorm (E A : Subgroup P) [E.Normal] [A.Normal] :
    (fixing E A).Normal := by
  constructor
  intro y hy g
  apply fixing_iff.mpr
  intro t ht
  have h := fixing_iff.mp hy _ ((inferInstance : E.Normal).conj_mem _ ht g⁻¹)
  have k : MulAut.conj g ⁅y,g⁻¹*t*(g⁻¹)⁻¹⁆ ∈ A := (inferInstance : A.Normal).conj_mem _ h g
  rw [map_commutatorElement,MulAut.conj_apply,MulAut.conj_apply] at k
  simpa only [inv_inv,mul_inv_cancel_left,mul_inv_cancel_right,mul_assoc,inv_mul_cancel,
    mul_inv_cancel,one_mul,mul_one] using k

private theorem smallFix (d : Data w) :
    (w.HM ⊔ w.W : Subgroup P).relIndex w.M = 4 ∧
    (w.HM ⊔ w.W : Subgroup P) ≤ cent (T w) ∧
    ⁅w.HM ⊔ w.W,B₀ w⁆ ≤ w.U := by
  have no : ¬ w.W ≤ w.HM := by
    intro l
    apply movedW d.c (A := B₀ w) (fun le => ?_) (l.trans (le_centralizer_iff.mp
      (best w.M).cent))
    have h := d.gen.ge.trans (sup_le le le_rfl)
    have k := w.indexN
    rw [top_unique h,index_top] at k
    contradiction
  have r := O4Two.zrank d.c
  have low : w.R ≤ w.HM := r.1.trans ((Stationary.centerK _).trans (Stationary.val_pair _))
  have idx := relIndex_le_of_le_left low (rel_ne_zero w.R w.W)
  rw [r.2.2.2] at idx
  have n := rel_ne_zero w.HM w.W
  have m : w.HM.relIndex w.W ≠ 1 := mt relIndex_eq_one.mp no
  have e := relIndex_mul_relIndex w.HM (w.HM ⊔ w.W) w.M le_sup_left
    (sup_le (best w.M).left (d.c.safe.trans inf_le_left))
  rw [relIndex_sup_left,d.me,show w.HM.relIndex w.W = 2 by omega] at e
  have h : w.HM ≤ cent (B₀ w) := le_centralizer_iff.mp (best w.M).cent
  refine ⟨by omega, sup_le (h.trans (centralizer_le inf_le_left))
    (fun _ hz => centralizer_le (show T w ≤ w.N from inf_le_right.trans inf_le_right)
      (mem_B.mp hz).2.2), Stationary.comm_join
        ((commutator_eq_bot_iff_le_centralizer.mpr h).le.trans bot_le) ?_⟩
  exact commutator_le.mpr fun _ hy _ hb => br d (Stationary.centerK _ hy) hb

private abbrev mid (w : Witness P) := T w ⊓ fixing w.M w.U
private abbrev stab (w : Witness P) := w.M ⊓ fixing (T w) w.U

private theorem splitPlane (d : Data w) (h : ¬ ⁅w.M,T w⁆ ≤ w.U) :
    w.U ≤ mid w ∧ w.U.relIndex (mid w) = 2 ∧ (mid w).relIndex (T w) = 2 ∧
    ∀ s ∈ mid w, s^2 = 1 := by
  obtain ⟨p,pt,pn,p2,m⟩ := lift d
  have ps : p ∈ mid w := ⟨pt,fixing_iff.mpr fun g hg => Escape.flip_mem (m g hg)⟩
  have us : w.U ≤ mid w := fun _ hu => ⟨⟨(d.ie.ge hu).1,ud d.c hu⟩,fixing_iff.mpr
    fun _ _ => Escape.flip_mem (Escape.norm_bracket _ hu _)⟩
  have ns : ¬ T w ≤ mid w := fun l => h (commutator_le.mpr fun g hg t ht =>
    Escape.flip_mem (fixing_iff.mp (l ht).2 g hg))
  obtain ⟨i,j⟩ := middle4 us inf_le_left (fun z => pn (z ps)) ns d.ut
  refine ⟨us,i,j,?_⟩
  intro s hs
  by_cases hu : s ∈ w.U
  · exact (mem_B.mp hu).2.1
  have e := (mem_B.mp (SF4.off i hs hu ps pn)).2.1
  rwa [(SF4.ab hs.1.1 pt.1).mul_pow,p2,mul_one] at e

private theorem generator (d : Data w) (h : ¬ ⁅w.M,T w⁆ ≤ w.U) :
    ∃ g ∈ w.M, g ∉ stab w ∧ g^2 ∈ stab w ∧ g^2 ∉ w.HM ⊔ w.W := by
  obtain ⟨us,i,j,el⟩ := splitPlane d h
  have n : ¬ mid w ≤ cent w.M := fun z => (by decide : 2 ≠ 1)
    (i.symm.trans (relIndex_eq_one.mpr fun t ht => cut d ht.1 (z ht)))
  have a : ¬ w.M ≤ stab w := fun l => h (commutator_le.mpr fun _ hy => fixing_iff.mp (l hy).2)
  have mv : ¬ w.M ≤ cent (mid w) := fun l => n (le_centralizer_iff.mp l)
  obtain ⟨g,gm,ng,cg⟩ : ∃ g ∈ w.M, g ∉ stab w ∧ g ∉ cent (mid w) := by
    obtain ⟨a,ma,na⟩ := SetLike.not_le_iff_exists.mp a
    obtain ⟨b,mb,nb⟩ := SetLike.not_le_iff_exists.mp mv
    by_cases ka : a ∈ cent (mid w)
    · by_cases kb : b ∈ stab w
      · exact ⟨a*b,w.M.mul_mem ma mb,fun y => na (((stab w).mul_mem_cancel_right kb).mp y),
          fun y => nb (((cent (mid w)).mul_mem_cancel_left ka).mp y)⟩
      exact ⟨b,mb,kb,nb⟩
    exact ⟨a,ma,na,ka⟩
  have part (t : P) (ht : t ∈ T w) : ⁅g,t⁆ ∈ mid w :=
    Escape.flip_mem (trivial2 j (commutator_mem_commutator ht (mem_top g)))
  refine ⟨g,gm,ng,⟨w.M.pow_mem gm _,fixing_iff.mpr ?_⟩,?_⟩
  · intro t ht
    rw [SF4.twice ht.1,el _ (part t ht),mul_one]
    exact Escape.flip_mem (fixing_iff.mp (part t ht).2 g gm)
  intro k
  obtain ⟨t,ht,nt⟩ : ∃ t ∈ T w, ⁅g,t⁆ ∉ w.U := by
    by_contra! f
    exact ng ⟨gm,fixing_iff.mpr f⟩
  have co := (mem_centralizer_iff.mp ((smallFix d).2.1 k) _ ht).symm
  have co' := commutatorElement_eq_one_iff_mul_comm.mpr co
  rw [SF4.twice ht.1,el _ (part t ht),mul_one] at co'
  have cy : Commute g ⁅g,t⁆ := commutatorElement_eq_one_iff_mul_comm.mp co'
  apply cg
  refine mem_centralizer_iff.mpr fun s hs => Eq.symm ?_
  by_cases su : s ∈ w.U
  · exact mem_centralizer_iff.mp (mem_B.mp su).2.2 _ gm
  have ss := SF4.off i hs su (part t ht) nt
  have cp : Commute g (s*⁅g,t⁆) := mem_centralizer_iff.mp (mem_B.mp ss).2.2 _ gm
  simpa only [mul_inv_cancel_right] using (cp.mul_right cy.inv_right).eq

private theorem extend2 {E A Y Z : Subgroup P} {g : P}
    (idx : A.relIndex E = 2) (hg : g ∈ E) (gn : g ∉ A)
    (small : ⁅A,Y⁆ ≤ Z) (move : ∀ y ∈ Y, ⁅g,y⁆ ∈ Z)
    (pres : ∀ y ∈ Y, ⁅g,y⁆ ∈ Y) : ⁅E,Y⁆ ≤ Z := by
  apply commutator_le.mpr
  intro a ha y hy
  by_cases ka : a ∈ A
  · exact commutator_le.mp small _ ka _ hy
  have h := SF4.off idx ha ka (E.inv_mem hg) (mt inv_mem_iff.mp gn)
  let l := a*g⁻¹
  have k : ⁅l*g,y⁆ ∈ Z := by
    rw [Escape.br_mul]
    exact Z.mul_mem (commutator_le.mp small _ h _ (pres _ hy))
      (Z.mul_mem (move _ hy) (commutator_le.mp small _ h _ hy))
  simpa [l] using k

private theorem exterior_mid (d : Data w) (h : ¬ ⁅w.M,T w⁆ ≤ w.U) :
    ¬ Subgroup.upperCentralSeries P 3 ≤ w.N := by
  obtain ⟨us,i,j,el⟩ := splitPlane d h
  obtain ⟨g,gm,gn,g2,g2n⟩ := generator d h
  obtain ⟨aidx,af,ab⟩ := smallFix d
  have av : w.HM ⊔ w.W ≤ stab w := le_inf
    (sup_le (best w.M).left (d.c.safe.trans inf_le_left))
    (fun _ ha => fixing_iff.mpr fun _ ht => by
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (af ha) _ ht).symm]
      exact w.U.one_mem)
  obtain ⟨av2,vm2⟩ := middle4 av inf_le_left (fun l => g2n (l g2)) (fun l => gn (l gm)) aidx
  have gr : ⁅w.M,T w⁆ ≤ (SF4.delta w g).range := by
    refine extend2 vm2 gm gn ?_ (fun t ht => ⟨⟨t,ht⟩,rfl⟩)
      (fun _ ht => Escape.norm_bracket _ ht _)
    refine extend2 av2 g2 g2n ?_ ?_ (fun _ ht => Escape.norm_bracket _ ht _)
    · exact (commutator_eq_bot_iff_le_centralizer.mpr af).le.trans bot_le
    · exact fun t ht => SF4.double w g ⟨⟨t,ht.1⟩,rfl⟩
  have low : ⁅w.M,T w⁆ ≤ Subgroup.upperCentralSeries P 2 :=
    small4 w _ ((card_le_of_le gr).trans ((SF4.deltaSize (A := w.U)
      (fun _ hu => mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ gm)).trans d.ut.le))
  have sz : mid w ≤ Subgroup.upperCentralSeries P 2 := by
    have l : ⁅w.M,T w⁆ ≤ mid w := by
      rw [commutator_comm]
      exact (commutator_mono le_rfl le_top).trans (trivial2 j)
    rw [← L12.fills us i l h]
    apply sup_le low
    intro u hu
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro x
    rw [Subgroup.upperCentralSeries_one]
    have r := Escape.flip_mem (conjU d.c d.hb x hu)
    exact mem_center_iff.mpr fun y => mem_centralizer_iff.mp (mem_B.mp r).2.2 _ (mem_top y)
  let E := B₀ w ⊓ fixing (zpowers g) (mid w)
  have eg {b : P} (he : b ∈ E) : ⁅g,b⁆ ∈ mid w :=
    Escape.flip_mem (fixing_iff.mp he.2 _ (mem_zpowers g))
  have aux {b : P} (bb : b ∈ B₀ w) (t : ⁅g,b⁆ ∈ mid w) : b ∈ E := by
    refine ⟨bb,?_⟩
    let q := QuotientGroup.mk' (mid w)
    change b ∈ (centralizer ((zpowers g).map q : Set (P ⧸ mid w))).comap q
    rw [mem_comap,MonoidHom.map_zpowers]
    have l : zpowers (q g) ≤ centralizer ({q b} : Set (P ⧸ mid w)) := by
      apply zpowers_le.mpr
      apply mem_centralizer_singleton_iff.mpr
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr t
    exact mem_centralizer_iff.mpr fun _ hy => mem_centralizer_singleton_iff.mp (l hy)
  have et : T w ≤ E := fun _ ht => aux ht.1
    (Escape.flip_mem (trivial2 j (commutator_mem_commutator ht (mem_top _))))
  have eb : ¬ E ≤ w.N := by
    have miss {G : Subgroup P} (ng : w.N ≤ G) (gt : G < ⊤) : ¬ B₀ w ≤ G :=
      fun le => gt.not_ge (d.gen.ge.trans (sup_le le ng))
    obtain ⟨a,ba,an⟩ := SetLike.not_le_iff_exists.mp (miss le_rfl
      (lt_top_iff_ne_top.mpr fun eq => by
        have k := w.indexN; rw [eq,index_top] at k; contradiction))
    intro le
    have no {y : P} (hy : y ∈ B₀ w) (yn : y ∉ w.N) : ⁅g,y⁆ ∉ mid w :=
      fun e => yn (le (aux hy e))
    obtain ⟨G,hg,ag⟩ := w.covered a
    obtain ⟨v,bv,vg⟩ := SetLike.not_le_iff_exists.mp (miss hg.1.le hg.2)
    apply no ((B₀ w).mul_mem ba bv) (fun l => vg ((G.mul_mem_cancel_left ag).mp (hg.1.le l)))
    change SF4.diff w.M g ((⟨a,ba⟩ : B₀ w) * ⟨v,bv⟩) ∈ mid w
    rw [map_mul]
    exact SF4.off j (SF4.brT ba _) (no ba an) (SF4.brT bv _) (no bv fun l => vg (hg.1.le l))
  have avb : ⁅w.HM ⊔ w.W,E⁆ ≤ w.U := (commutator_mono le_rfl inf_le_left).trans ab
  have ve : ⁅stab w,E⁆ ≤ w.U := by
    apply extend2 av2 g2 g2n avb
    · intro b he
      rw [SF4.twice he.1,el _ (eg he),mul_one]
      exact Escape.flip_mem (fixing_iff.mp (eg he).2 g gm)
    · exact fun _ he => et (SF4.brT he.1 _)
  have me : ⁅w.M,E⁆ ≤ mid w := extend2 vm2 gm gn (ve.trans us)
    (fun _ he => eg he) (fun _ he => et (SF4.brT he.1 _))
  have pe : ⁅⁅(⊤ : Subgroup P),E⁆,w.M⁆ ≤ w.U := by
    apply rotate
    · rw [commutator_comm E]
      exact (commutator_mono me le_rfl).trans (trivial2 i)
    exact (commutator_mono (trivial2 vm2) le_rfl).trans ve
  have ep : ⁅(⊤ : Subgroup P),E⁆ ≤ mid w := by
    have l : E ≤ B₀ w := inf_le_left
    exact le_inf (commutator_le.mpr fun _ _ _ he => SF4.brT (l he) _)
      (fun _ ht => fixing_iff.mpr (commutator_le.mp pe _ ht))
  intro bad
  apply eb
  refine le_trans ?_ bad
  intro y hy
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  exact fun x => sz (Escape.flip_mem (commutator_le.mp ep _ (mem_top x) _ hy))

private theorem regular (d : Data w) : ⁅w.M,T w⁆ ≤ w.U := by
  by_contra h
  have zero := fourth_zero d (exterior_mid d h)
  rw [fourth_eq] at zero
  obtain ⟨us,i,j,el⟩ := splitPlane d h
  obtain ⟨g,gm,ng,g2,g2n⟩ := generator d h
  have low : ⁅w.M,B₀ w⁆ ≤ mid w := by
    have l : ⁅w.M,B₀ w⁆ ≤ T w :=
      commutator_le.mpr fun _ _ _ hb => SF4.brT hb _
    have k : ⁅w.M,⁅w.M,B₀ w⁆⁆ ≤ cent w.M :=
      le_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp
        (bot_unique ((commutator_mono le_rfl (commutator_mono le_rfl
          (commutator_mono le_rfl (best w.M).right))).trans zero.le)))
    refine le_inf l fun x hx => fixing_iff.mpr fun m hm => Escape.flip_mem ?_
    exact cut d (Escape.norm_bracket _ (l hx) _) (k (commutator_mem_commutator hm hx))
  apply g2n
  apply mem_sup_left
  apply SF4.small (w.M.pow_mem gm _)
  let δ := (SF4.diff w.M g).comp (inclusion (show mid w ≤ B₀ w from
    inf_le_left.trans inf_le_left))
  have sub : (SF4.diff w.M (g^2)).range ≤ δ.range := by
    rintro _ ⟨b,rfl⟩
    have m := low (commutator_mem_commutator gm b.property)
    refine ⟨⟨_,m⟩,?_⟩
    change ⁅g,⁅g,(b : P)⁆⁆ = ⁅g^2,(b : P)⁆
    rw [SF4.twice b.property,el _ m,mul_one]
  refine (card_le_of_le sub).trans ?_
  rw [← index_ker, ← i]
  change _ ≤ (w.U.subgroupOf (mid w)).index
  rw [← relIndex_top_right,← relIndex_top_right]
  refine relIndex_le_of_le_left ?_ (rel_ne_zero _ _)
  intro a ha
  exact MonoidHom.mem_ker.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp (mem_B.mp (show (a : P) ∈ w.U from ha)).2.2 _ gm))

private abbrev iter : Rule := Escape.bracketRule allRule Stationary.commRule

private theorem iter_eq (X : Subgroup P) :
    iter.inside X = ⁅X,⁅X,cdK X⁆⁆ := by
  change (⁅(⊤ : Subgroup X),Stationary.commRule.obj X⁆).map X.subtype = _
  rw [map_commutator,← MonoidHom.range_eq_map,range_subtype,← Stationary.commRule_eq]
  rfl

private theorem same (d : Data w) (G : Subgroup P) (hg : w.Intermediate G) :
    iter.inside G = iter.inside w.N := by
  have cb : ⁅B₀ w,C w⁆ ≤ w.R :=
    commutator_le.mpr fun _ bb _ cy => central d bb cy
  have pc : ⁅(⊤ : Subgroup P),C w⁆ ≤ ⁅w.N,C w⁆ ⊔ w.R := by
    rw [← d.gen]
    exact Stationary.comm_join (cb.trans le_sup_right) le_sup_left
  have nc : ⁅w.N,C w⁆ ≤ C₁ w :=
    commutator_le.mpr fun _ _ _ cy => image d cy _
  have nb : ⁅B₀ w,⁅w.N,C w⁆⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr
      ((best w.M).cent.trans (centralizer_le (nc.trans inf_le_left)))
  have nr : ⁅(⊤ : Subgroup P),w.R⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp
      (show w.R ≤ cent ⊤ from fun _ h => (mem_B.mp h).2.2))
  rw [iter_eq,iter_eq,(SF4.line d.hb hg).2.1]
  refine le_antisymm ((commutator_mono le_top
    ((commutator_mono le_top le_rfl).trans pc)).trans ?_)
    (commutator_mono hg.1.le (commutator_mono hg.1.le le_rfl))
  apply Stationary.comm_join' _ (nr.le.trans bot_le)
  rw [← d.gen]
  exact Stationary.comm_join (nb.le.trans bot_le) le_rfl

private theorem compare (d : Data w)
    (h : ⁅w.M,⁅w.M,B₀ w⁆⁆ ≤ ⁅w.N,⁅w.N,C w⁆⁆) : False := by
  have hi : iter.inside w.M ≤ iter.inside w.N := by rw [iter_eq,iter_eq]; exact h
  have bot := Escape.common_zero w d.c.minimal iter (same d) (.inl hi)
  rw [iter_eq] at bot
  have cen : ⁅w.M,B₀ w⁆ ≤ cent w.M := le_centralizer_iff.mp
    (commutator_eq_bot_iff_le_centralizer.mp (bot_unique (h.trans bot.le)))
  have tc : T w ⊓ cent w.M ≤ w.U := by
    intro y hy
    refine d.ie.le ⟨hy.1.1,?_⟩
    have zd : y ∈ centerD w := ⟨hy.1.2,centralizer_le inf_le_left hy.2⟩
    exact sup_le (d.ie.ge.trans inf_le_right) (Stationary.centerK _) (d.zd.le zd)
  have act {g b : P} (hg : g ∈ w.M) (bb : b ∈ B₀ w) : ⁅g,b⁆ ∈ w.U :=
    tc ⟨SF4.brT bb _,cen (commutator_mem_commutator hg bb)⟩
  have sq {b : P} (bb : b ∈ B₀ w) : b ^ 2 ∈ w.U := by
    refine tc ⟨SF4.sqK bb,mem_centralizer_iff.mpr ?_⟩
    intro g hg
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [SF4.square bb,(mem_B.mp (act hg bb)).2.1]
  let S := squareRule.inside w.D
  have sh : S ≤ w.HM := by
    apply square_le.mpr
    intro g hg
    apply Stationary.strict (show B₀ w ≤ cdK w.M from le_rfl)
      (by rw [relIndex_eq_one.mpr (show cdK w.M ≤ B₀ w from le_rfl)]; decide)
      (w.M.pow_mem hg.1 _)
    apply mem_centralizer_iff.mpr
    intro b bb
    have u := mem_B.mp (act hg.1 bb)
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [SF4.twice bb,commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp u.2.2 g hg.1),one_mul,u.2.1]
  have u : w.W ⊓ S ≤ w.U := by
    intro x hx
    refine mem_B.mpr ⟨(d.c.safe hx.1).1,(mem_B.mp hx.1).2.1,?_⟩
    have h : B₀ w ⊔ w.N ≤ centralizer ({x} : Set P) := sup_le
      (fun _ bb => mem_centralizer_singleton_iff.mpr (SF4.commute (sh hx.2) bb).symm)
      (fun _ hy => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (mem_B.mp hx.1).2.2 _ hy))
    rw [d.gen] at h
    exact mem_centralizer_iff.mpr fun y _ => mem_centralizer_singleton_iff.mp (h (mem_top y))
  have up : squareRule.inside w.M ⊔ w.U ≤ S ⊔ w.U := by
    refine sup_le (square_le.mpr ?_) le_sup_right
    intro y hy
    obtain ⟨b,bb,g,gn,rfl⟩ := mem_sup_of_normal_right.mp
      (show y ∈ B₀ w ⊔ w.N by rw [d.gen]; exact mem_top _)
    have gm := (w.M.mul_mem_cancel_left ((best w.M).right bb)).mp hy
    have aux : (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
      have e := (SF4.ab bb (SF4.brT bb g).1).eq
      calc
        _ = b * ⁅g,b⁆ * b * g^2 := by
          simp only [commutatorElement_def,pow_two,mul_assoc,inv_mul_cancel_left]
        _ = _ := by rw [e];group
    rw [aux]
    exact mul_mem (mem_sup_right (act gm bb))
      (mul_mem (mem_sup_right (sq bb)) (mem_sup_left
        (square_le.mp le_rfl g (show g ∈ w.D from ⟨gm,gn⟩))))
  have cmp : Nat.card ↥(S ⊔ w.U) ≤ Nat.card ↥(S ⊔ w.W) := by
    rw [SF4.sup_card,SF4.sup_card,
      show Nat.card w.U = Nat.card w.W from centerRule.card_inside w.iso.some]
    apply Nat.mul_le_mul_left
    have i := relIndex_le_of_le_left u (rel_ne_zero _ S)
    rwa [inf_relIndex_right] at i
  have iso : Nat.card ↥(squareRule.inside w.M ⊔ w.U) =
      Nat.card ↥(squareRule.inside w.N ⊔ w.W) := by
    have eq := (Escape.joinRule squareRule centerRule).card_inside w.iso.some
    unfold Rule.inside Escape.joinRule at eq
    simp only [Subgroup.map_sup] at eq
    exact eq
  have sN : S ≤ squareRule.inside w.N :=
    square_le.mpr fun _ hx => square_le.mp le_rfl _ hx.2
  have eq := eq_of_le_of_card_ge (sup_le_sup_right sN w.W)
    (iso.ge.trans ((card_le_of_le up).trans cmp))
  obtain ⟨t,ht,out⟩ := w.square_outside d.c.full
  exact out ((sup_le ((squareRule.inside_le w.D).trans inf_le_left)
    (d.c.safe.trans inf_le_left)) (eq.ge (mem_sup_left (square_le.mp le_rfl t ht))))

end O4.Eight

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §10, using §§3–5, 7–8. -/
theorem leaf_O4_strictEven_fullEight (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.e w = 8) : False := by
  have d := O4.Eight.setup c hb plane hs h row
  apply O4.Eight.compare d
  sorry


end OMA.Sk163306
