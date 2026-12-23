import Mathlib

/-!
Minimum-witness tree for MathOverflow 163306. The labels and sources are those of
`CASETREE.md`, with paths relative to `research/mo-163306`. OPEN leaves are
mathematical gaps; the remaining placeholders require formalisation.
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
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (v : Witness Q), IsMinWitness v := by
  classical
  let realizes := fun n : ℕ =>
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q), Nonempty (Witness Q) ∧ Nat.card Q = n
  have h : ∃ n, realizes n := ⟨Nat.card P, P, inferInstance, inferInstance, ⟨w⟩, rfl⟩
  obtain ⟨Q, g, f, ⟨v⟩, hQ⟩ := Nat.find_spec h
  refine ⟨Q, g, f, v, ?_⟩
  intro T gT fT hlt u
  exact Nat.find_min h (hlt.trans_eq hQ) ⟨T, gT, fT, ⟨u⟩, rfl⟩

theorem no_four_klein (e : Four ≃* Klein) : False := by
  obtain ⟨x, hx⟩ : ∃ x : Four, x ^ 2 ≠ 1 := by decide
  apply hx
  apply e.injective
  rw [map_pow, map_one]
  exact (by decide : ∀ y : Klein, y ^ 2 = 1) _

theorem split_N0 (w : Witness P) : w.M = w.N ∨ w.M ≠ w.N := Classical.em _

/-- [CLOSED-ELEMENTARY] CASETREE L1, quotient obstruction (H1). -/
theorem leaf_L1 (w : Witness P) (h : w.M = w.N) : False := by
  obtain ⟨M, N, _, _, _, _, ⟨e⟩, ⟨f⟩, _⟩ := w
  change M = N at h
  subst N
  exact no_four_klein (e.symm.trans f)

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
      inv_mem' := by
        intro a ha
        exact (by decide : ∀ a u : Klein, (a = 1 ∨ a = u) → a⁻¹ = 1 ∨ a⁻¹ = u) a u ha }
  refine ⟨L.comap f, ⟨⟨fun {x} hx => Or.inl ((hk x).mpr hx), ?_⟩, ⟨le_top, ?_⟩⟩,
    fun _ => Iff.rfl⟩
  · obtain ⟨x, hx⟩ := hf u
    intro h
    exact hu (hx.symm.trans ((hk x).mpr (h (show x ∈ L.comap f from Or.inr hx))))
  · obtain ⟨v, hv, hvu⟩ := (by decide : ∀ u : Klein, ∃ v, v ≠ 1 ∧ v ≠ u) u
    obtain ⟨x, hx⟩ := hf v
    intro h
    have hx' : f x = 1 ∨ f x = u := h (Subgroup.mem_top x)
    rw [hx] at hx'
    exact hx'.elim hv hvu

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
  have inj : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : T => (z.val : P)) hab)))
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective inj
    ⟨⟨x, hx⟩, Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hp)⟩
  have he : (e z.val : P) = x := congrArg (fun y : T => (y.val : P)) hz
  exact hy (he ▸ (e z.val).property)

private theorem even_of_proper (w : Witness P) (h : w.M ⊔ w.N ≠ ⊤)
    (a : P →* Four) (hk : ∀ x, a x = 1 ↔ x ∈ w.M) :
    ∀ x ∈ w.N, a x ^ 2 = 1 := by
  intro x hx
  by_contra hodd
  apply h
  apply top_unique
  intro y _
  have move (z : P) (hz : z ∈ w.N) (he : a y = a z) : y ∈ w.M ⊔ w.N := by
    have hM : y * z⁻¹ ∈ w.M := (hk _).mp (by rw [map_mul, map_inv, he, mul_inv_cancel])
    simpa using (w.M ⊔ w.N).mul_mem (Subgroup.mem_sup_left hM) (Subgroup.mem_sup_right hz)
  rcases (by decide : ∀ u v : Four, u ^ 2 ≠ 1 →
      v = 1 ∨ v = u ∨ v = u ^ 2 ∨ v = u ^ 3) (a x) (a y) hodd with h0 | h1 | h2 | h3
  · exact Subgroup.mem_sup_left ((hk _).mp h0)
  · exact move x hx h1
  · exact move _ (w.N.pow_mem hx 2) (by rw [map_pow, h2])
  · exact move _ (w.N.pow_mem hx 3) (by rw [map_pow, h3])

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
    have hzodd : a z ^ 2 ≠ 1 := by
      have hh := even _ ((kf (z * x⁻¹)).mp (by rw [map_mul, map_inv, he, mul_inv_cancel]))
      rw [map_mul, map_inv] at hh
      intro hz2
      rw [mul_pow, hz2, one_mul, inv_pow, inv_eq_one] at hh
      exact hodd hh
    exact Nat.find_min ex (by rw [hk]; exact Nat.lt_succ_self k) ⟨z, hzodd, hzp⟩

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
  have hlt : Nat.card (P ⧸ J) < Nat.card P := by
    rw [← Subgroup.index_eq_card, ← J.card_mul_index]
    exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card]; exact Nat.card_pos)
      ((J.one_lt_card_iff_ne_bot).mpr hne)
  refine hmin (P ⧸ J) hlt
    { M := w.M.map f
      N := w.N.map f
      normalM := w.normalM.map f hf
      normalN := w.normalN.map f hf
      two := w.two.to_quotient J
      iso := A.image_iso hM hN w.iso.some
      cyclic := ⟨(QuotientGroup.quotientQuotientEquivQuotient J w.M jm).trans w.cyclic.some⟩
      klein := ⟨(QuotientGroup.quotientQuotientEquivQuotient J w.N jn).trans w.klein.some⟩
      overIso := ?_ }
  intro G H h₁ h₂ h₃ h₄
  have g := lift G h₁ h₂
  have h := lift H h₃ h₄
  obtain ⟨e⟩ := w.overIso _ _ g.1 g.2 h.1 h.2
  have hi := C.image_iso (hG _ g) (hG _ h) e
  rwa [Subgroup.map_comap_eq_self_of_surjective hf,
    Subgroup.map_comap_eq_self_of_surjective hf] at hi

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
    squareRule.inside X ≤ Y ↔ ∀ x ∈ X, x ^ 2 ∈ Y := by
  change (Subgroup.closure (Set.range fun x : X => x ^ 2)).map X.subtype ≤ Y ↔ _
  rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  constructor
  · intro h x hx
    exact h (Set.mem_range_self (⟨x, hx⟩ : X))
  · rintro h _ ⟨x, rfl⟩
    exact h x x.property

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

theorem covered (w : Witness P) (x : P) : ∃ G, w.Intermediate G ∧ x ∈ G := by
  obtain ⟨f, hf, hk⟩ := quotient_map w.N w.klein.some
  by_cases hx : f x = 1
  · obtain ⟨u, hu⟩ : ∃ u : Klein, u ≠ 1 := by decide
    obtain ⟨G, h, m⟩ := klein_line w f hf hk u hu
    exact ⟨G, h, (m x).mpr (Or.inl hx)⟩
  · obtain ⟨G, h, m⟩ := klein_line w f hf hk (f x) hx
    exact ⟨G, h, (m x).mpr (Or.inr rfl)⟩

theorem index_line (w : Witness P) {G : Subgroup P} (h : w.Intermediate G) :
    w.N.relIndex G = 2 ∧ G.index = 2 := by
  have prod := Subgroup.relIndex_mul_index h.1.le
  rw [w.indexN] at prod
  have hn : w.N.relIndex G ≠ 1 := mt Subgroup.relIndex_eq_one.mp h.1.not_ge
  have hg : G.index ≠ 1 := mt Subgroup.index_eq_one.mp h.2.ne
  have hdiv : w.N.relIndex G ∣ 2 ^ 2 := ⟨G.index, prod.symm⟩
  obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  interval_cases k <;> simp_all
  omega

theorem two_lines (w : Witness P) :
    ∃ G H, w.Intermediate G ∧ w.Intermediate H ∧ G ⊔ H = ⊤ := by
  obtain ⟨G, hg, _⟩ := w.covered 1
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt hg.2
  obtain ⟨H, hh, hxH⟩ := w.covered x
  refine ⟨G, H, hg, hh, ?_⟩
  by_contra h
  have hi := (w.index_line (G := G ⊔ H)
    ⟨hg.1.trans_le le_sup_left, lt_top_iff_ne_top.mpr h⟩).2
  have e := Subgroup.relIndex_mul_index (show G ≤ G ⊔ H from le_sup_left)
  rw [hi, (w.index_line hg).2] at e
  have le : G ⊔ H ≤ G := Subgroup.relIndex_eq_one.mp (by omega)
  exact hx (le (Subgroup.mem_sup_right hxH))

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

theorem W_nontrivial (w : Witness P) (h : w.M ⊔ w.N = ⊤) : w.W ≠ ⊥ := by
  obtain ⟨x, hx, hx2⟩ := w.square_outside h
  have nt : Nontrivial w.N := ⟨⟨⟨x, hx⟩, 1, fun he => hx2 (by
    have : x = 1 := congrArg w.N.subtype he
    rw [this, one_pow]
    exact w.M.one_mem)⟩⟩
  have pN := w.two.to_subgroup w.N
  have pZ := pN.to_subgroup (Subgroup.center w.N)
  obtain ⟨k, hk, hc⟩ := pZ.nontrivial_iff_card.mp pN.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center w.N) 2
    (by rw [hc]; exact dvd_pow_self 2 hk.ne')
  have hB : z.val ∈ elementaryCenter w.N :=
    ⟨z.property, by rw [← Subgroup.coe_pow, ← hz, pow_orderOf_eq_one, Subgroup.coe_one]⟩
  intro hb
  have hmem : (z.val : P) ∈ w.W := ⟨z.val, hB, rfl⟩
  rw [hb, Subgroup.mem_bot] at hmem
  have he : z = 1 := Subtype.ext (Subtype.ext hmem)
  rw [he, orderOf_one] at hz
  contradiction

private theorem squares_of_extra_center (w : Witness P) {G : Subgroup P}
    (hg : w.Intermediate G) (hex : ¬ B G ≤ w.N) :
    squareRule.inside G ≤ squareRule.inside w.N := by
  have lo : w.N ≤ B G ⊔ w.N := le_sup_right
  have hi : B G ⊔ w.N ≤ G := sup_le (centerRule.inside_le _) hg.1.le
  have prod := Subgroup.relIndex_mul_relIndex _ _ _ lo hi
  rw [(w.index_line hg).1] at prod
  have eq : B G ⊔ w.N = G := by
    have div : w.N.relIndex (B G ⊔ w.N) ∣ 2 := ⟨_, prod.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp div with h | h
    · exact (hex (le_sup_left.trans (Subgroup.relIndex_eq_one.mp h))).elim
    · rw [h] at prod
      exact le_antisymm hi (Subgroup.relIndex_eq_one.mp (by omega))
  apply square_le.mpr
  intro x hx
  rw [← eq] at hx
  obtain ⟨z, hz, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨_, hz2, hc⟩ := mem_B.mp hz
  have comm : Commute z n := (Subgroup.mem_centralizer_iff.mp hc n (hg.1.le hn)).symm
  rw [comm.mul_pow, hz2, one_mul]
  exact square_le.mp le_rfl n hn

end Witness

theorem split_N2 (w : Witness P) : w.W ≤ w.D ∨ ¬ w.W ≤ w.D := Classical.em _

/-- [CLOSED-VERIFIED] cosci/c4/test3/report.md H3.2–H3.8, escaping W. -/
theorem leaf_L3 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (escape : ¬ w.W ≤ w.D) : False := by
  sorry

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
  have sm : squareRule.inside w.M ≤ squareRule.inside w.N := by
    apply square_le.mpr
    intro x _
    obtain ⟨G, hg, hx⟩ := w.covered x
    exact square_le.mp (w.squares_of_extra_center hg (extra G hg)) x hx
  obtain ⟨x, hx, hn⟩ := w.square_outside h
  have eq := Subgroup.eq_of_le_of_card_ge sm (squareRule.card_inside w.iso.some).ge
  exact hn (square_le.mp (eq.ge.trans (squareRule.inside_le _)) x hx)

omit [Finite P] in
private theorem rel_inf_of_le {X Y Z : Subgroup P} (h : Z ≤ Y) :
    (X ⊓ Y).relIndex Z = X.relIndex Z := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_eq_right.mpr h,
    Subgroup.relIndex_eq_one.mpr h, mul_one]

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
    have c : G ⊔ H ≤ Subgroup.centralizer ({z} : Set P) := by
      apply sup_le
      · intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp hz.1.2 x hx)
      · intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp hz.2.2 x hx)
    rw [gen] at c
    refine mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.1.1).2.1, ?_⟩
    exact Subgroup.mem_centralizer_iff.mpr fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.mp (c hx)
  have hi := (Subgroup.relIndex_le_of_le_left incl (rel_ne_zero _ w.W)).trans
    Subgroup.relIndex_inf_le
  have idx (X : Subgroup P) : ∃ n, (w.fixed X).relIndex w.W = 2 ^ n :=
    (w.two.to_subgroup w.W).index ((w.fixed X).subgroupOf w.W)
  obtain ⟨i, ei⟩ := idx G
  obtain ⟨j, ej⟩ := idx H
  have bound (X : Subgroup P) (hX : w.Intermediate X) :
      Nat.log 2 ((w.fixed X).relIndex w.W) ≤ w.d :=
    w.le_lineMax (fun G => Nat.log 2 ((w.fixed G).relIndex w.W)) hX
  have ig := bound _ hg
  have jh := bound _ hh
  rw [ei, Nat.log_pow (by decide : 1 < 2)] at ig
  rw [ej, Nat.log_pow (by decide : 1 < 2)] at jh
  rw [ei, ej, ← pow_add] at hi
  have le := Nat.log_mono_right (b := 2) hi
  rw [Nat.log_pow (by decide : 1 < 2)] at le
  exact le.trans (by omega)

theorem split_N4 (w : Witness P) : w.d = 0 ∨ 1 ≤ w.d := by omega

/-- [CLOSED-ELEMENTARY] CASETREE F12, cosci/c3/test1/report.md H5.1. -/
theorem leaf_L5 (w : Witness P) (hr : 1 ≤ w.r) (hd : w.d = 0) : False := by
  have := w.rank_bounds.2
  omega

def Witness.Rank (w : Witness P) (i j : ℕ) := w.r = i ∧ w.d = j

theorem split_N5 (w : Witness P) (hr : 1 ≤ w.r) (hd : 1 ≤ w.d) :
    (2 ≤ w.d ∧ 3 ≤ w.r) ∨ w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1 := by
  have := w.rank_bounds
  unfold Witness.Rank
  omega

/-- [CLOSED-VERIFIED] cosci/c3/test1/report.md H5.1, bounded-exponent maximizers. -/
theorem leaf_L6 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (safe : w.W ≤ w.D) (large : 2 ≤ w.d ∧ 3 ≤ w.r) : False := by
  sorry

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

theorem Safe.r_le_s {w : Witness P} (c : w.Safe) : w.r ≤ w.s := by
  have wd : w.W ≤ w.SD := by
    intro z hz
    obtain ⟨_, h2, hc⟩ := mem_B.mp hz
    exact mem_B.mpr ⟨c.safe hz, h2, Subgroup.centralizer_le
      (show (w.D : Set P) ⊆ w.N from fun _ h => h.2) hc⟩
  have meet : w.U ⊓ w.W ≤ w.R := by
    intro z hz
    have ca := (mem_B.mp hz.1).2.2
    have cb := (mem_B.mp hz.2).2.2
    have le : w.M ⊔ w.N ≤ Subgroup.centralizer ({z} : Set P) :=
      sup_le (fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_iff.mp ca x hx))
        (fun x hx => Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp cb x hx))
    rw [c.full] at le
    exact mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.1).2.1,
      Subgroup.mem_centralizer_iff.mpr fun _ hx =>
        Subgroup.mem_centralizer_singleton_iff.mp (le hx)⟩
  have hi := Subgroup.relIndex_le_of_le_left meet (rel_ne_zero _ w.W)
  rw [rel_inf_of_le le_rfl] at hi
  exact Nat.log_mono_right (hi.trans (Subgroup.relIndex_le_of_le_right wd (rel_ne_zero _ _)))

theorem imageM_cases (w : Witness P) (moving : ¬ w.HM ≤ w.D) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := by
  by_cases h : w.HM ⊔ w.N = ⊤
  · exact Or.inr h
  exact Or.inl ⟨⟨le_sup_right, fun le => moving (le_inf (CD.topRule.inside_le _)
    (le_sup_left.trans le))⟩, lt_top_iff_ne_top.mpr h⟩

theorem imageN_cases (w : Witness P) (full : w.M ⊔ w.N = ⊤) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := by
  have i : w.D.relIndex w.N = 4 := by
    rw [rel_inf_of_le le_rfl, ← Subgroup.relIndex_sup_left, full,
      Subgroup.relIndex_top_right, w.indexM]
  have le : w.HN ⊔ w.D ≤ w.N := sup_le (CD.topRule.inside_le _) inf_le_right
  have prod := Subgroup.relIndex_mul_relIndex w.D (w.HN ⊔ w.D) w.N le_sup_right le
  rw [i] at prod
  have div : w.imageN ∣ 2 ^ 2 := ⟨_, prod.symm⟩
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  unfold imageN at e
  interval_cases k
  · exact Or.inl (le_sup_left.trans (Subgroup.relIndex_eq_one.mp e))
  · exact Or.inr (Or.inr e)
  · rw [e] at prod
    have hi : (w.HN ⊔ w.D).relIndex w.N = 1 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) prod
    exact Or.inr (Or.inl (le_antisymm le (Subgroup.relIndex_eq_one.mp hi)))

end Witness

/-! ### N6–N19. Sources prefixed `c3` and `c4` are under `cosci/`. -/

theorem split_N6 (w : Witness P) : w.HM ≤ w.D ∨ ¬ w.HM ≤ w.D := Classical.em _

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.8 ¶1–2, stationary kernel. -/
theorem leaf_L7 (w : Witness P) (c : w.Safe) (small : w.SmallRanks)
    (stationary : w.HM ≤ w.D) : False := by
  sorry

theorem split_N7 (w : Witness P) (small : w.SmallRanks) :
    w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1 := small

theorem split_N8 (w : Witness P) (c : w.Branch 2 2) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.6 ¶1 via H2.1–H2.2. -/
theorem leaf_L8 (w : Witness P) (c : w.Branch 2 2)
    (line : w.Intermediate (w.HM ⊔ w.N)) : False := by
  sorry

theorem split_N9 (w : Witness P) (c : w.Branch 2 2) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 application via H2.6. -/
theorem leaf_L9 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (trivial : w.HN ≤ w.D) : False := by
  sorry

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

private theorem abstract_bound {Z : Subgroup X} (h : CD.MaximalWeight Z) :
    Bound X (CD.weight Z) := by
  intro A T p
  have le : T.subgroupOf X ≤ centralizer (A.subgroupOf X : Set X) := by
    intro t ht
    exact mem_centralizer_iff.mpr fun a ha =>
      Subtype.ext (mem_centralizer_iff.mp (p.cent ht) _ ha)
  apply le_trans _ (h (A.subgroupOf X))
  unfold CD.weight
  have hh := Nat.mul_le_mul_left (Nat.card (A.subgroupOf X)) (card_le_of_le le)
  rw [card_restrict, card_restrict, inf_eq_left.mpr p.left, inf_eq_left.mpr p.right] at hh
  rw [card_restrict, inf_eq_left.mpr p.left]
  exact hh

omit [Finite P] in
private theorem abstract_opt (Z : Subgroup X) :
    Opt X (CD.weight Z) (Z.map X.subtype) ((centralizer (Z : Set X)).map X.subtype) := by
  refine ⟨⟨map_subtype_le _, map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg X.subtype (mem_centralizer_iff.mp ht a ha)
  · rw [card_map_of_injective X.subtype_injective, card_map_of_injective X.subtype_injective]
    rfl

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
  have fg : w.fixed G ≤ B G := by
    intro z hz
    exact mem_B.mpr ⟨hg.1.le (centerRule.inside_le _ hz.1), (mem_B.mp hz.1).2.1, hz.2⟩
  have cmp := (card_le_of_le fg).trans
    ((centerRule.card_inside (w.overIso G H hg.1 hg.2 hh.1 hh.2).some).le.trans
      (card_le_of_le bh))
  have i := card_cut (w.fixed H) w.W
  have j := card_cut (w.fixed G) w.W
  rw [inf_eq_right.mpr (show w.fixed H ≤ w.W from inf_le_left)] at i
  rw [inf_eq_right.mpr (show w.fixed G ≤ w.W from inf_le_left)] at j
  apply h4.trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥(w.fixed G)))
  exact (Nat.mul_le_mul_right _ cmp).trans (i.trans j.symm).le

private theorem gain (c : w.Branch 2 2) (out : ¬ A ≤ w.N)
    (comm : T ≤ centralizer (A : Set P)) : 4 ≤ T.relIndex w.W := by
  obtain ⟨G, hg, le⟩ : ∃ G, w.Intermediate G ∧ G ≤ w.N ⊔ A := by
    by_cases h : w.N ⊔ A = ⊤
    · obtain ⟨G, hg, _⟩ := w.covered 1
      exact ⟨G, hg, h ▸ le_top⟩
    exact ⟨_, ⟨⟨le_sup_left, fun hl => out (le_sup_right.trans hl)⟩,
      lt_top_iff_ne_top.mpr h⟩, le_rfl⟩
  have le' : T ⊓ w.W ≤ w.fixed G := by
    intro z hz
    have incl : w.N ⊔ A ≤ centralizer ({z} : Set P) :=
      sup_le (fun x hx => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (mem_B.mp hz.2).2.2 x hx))
        (fun x hx => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (comm hz.1) x hx))
    exact ⟨hz.2, mem_centralizer_iff.mpr fun x hx =>
      mem_centralizer_singleton_iff.mp (incl (le hx))⟩
  have h := relIndex_le_of_le_left le' (rel_ne_zero _ w.W)
  rw [inf_relIndex_right] at h
  exact (fixed_large c hg).trans h

private theorem u_inside (c : w.Branch 2 2) : w.U ≤ w.N := by
  by_contra out
  have h := gain c out (T := w.W) (le_centralizer_iff.mpr
    (fun _ hx => centralizer_le (c.safe.trans inf_le_left) (mem_B.mp hx).2.2))
  rw [relIndex_eq_one.mpr le_rfl] at h
  contradiction

private def cut (w : Witness P) (A : Subgroup P) := (A ⊓ w.N) ⊔ w.W

private def cost (w : Witness P) (A : Subgroup P) : ℕ := by
  classical
  exact if A ≤ w.N then 1 else 4

private theorem cost_pos (w : Witness P) (A : Subgroup P) : 0 < cost w A := by
  unfold cost
  split <;> decide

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
  have h : Nat.card ↥(A ⊓ w.N) * (A ⊓ w.N).relIndex w.W ≤ Nat.card (cut w A) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := ↥((A ⊓ w.N) ⊓ w.W)))
    calc
      _ = Nat.card ↥(A ⊓ w.N) * (Nat.card ↥(w.W ⊓ (A ⊓ w.N)) *
          (A ⊓ w.N).relIndex w.W) := by rw [inf_comm w.W]; ac_rfl
      _ ≤ _ := by rw [card_cut]; exact card_join _ _
  calc
    _ = Nat.card ↥(A ⊓ w.N) * w.N.relIndex A * cost w T := by rw [card_cut]
    _ = Nat.card ↥(A ⊓ w.N) * cost w T * w.N.relIndex A := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul ((Nat.mul_le_mul_left _ extra).trans h) loss

private theorem cut_pair (c : w.Branch 2 2) (p : Pair w.M A T) :
    Pair w.D (cut w A) (cut w T) := by
  have wn : w.W ≤ centralizer (w.N : Set P) := fun _ hx => (mem_B.mp hx).2.2
  have cle : cut w A ≤ w.N := sup_le inf_le_right (centerRule.inside_le _)
  refine ⟨sup_le (inf_le_inf_right _ p.left) c.safe,
    sup_le (inf_le_inf_right _ p.right) c.safe, sup_le ?_ (wn.trans (centralizer_le cle))⟩
  exact le_centralizer_iff.mpr (sup_le
    (inf_le_left.trans ((le_centralizer_iff.mp p.cent).trans (centralizer_le inf_le_left)))
    (wn.trans (centralizer_le inf_le_right)))

private theorem cut_opt (c : w.Branch 2 2) (b : Bound w.M m) (p : Opt w.M m A T) :
    Opt w.D m (cut w A) (cut w T) ∧
      Nat.card A * cost w T = Nat.card (cut w A) * cost w A := by
  have q := cut_pair c p.toPair
  have up := b (A := cut w A) (T := cut w T)
    ⟨q.left.trans inf_le_left, q.right.trans inf_le_left, q.cent⟩
  have l := cut_lower c p.toPair
  have r := cut_lower c p.flip.toPair
  have le : (Nat.card (cut w A) * cost w A) * (Nat.card (cut w T) * cost w T) ≤
      (Nat.card A * cost w T) * (Nat.card T * cost w A) := by
    calc
      _ = (Nat.card (cut w A) * Nat.card (cut w T)) * (cost w A * cost w T) := by ac_rfl
      _ ≤ (Nat.card A * Nat.card T) * (cost w A * cost w T) :=
        Nat.mul_le_mul_right _ (up.trans p.eq.ge)
      _ = _ := by ac_rfl
  refine ⟨⟨q, le_antisymm up ?_⟩, le_antisymm l ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (cost_pos w A) (cost_pos w T))
    rw [← p.eq]
    calc
      _ = (Nat.card A * cost w T) * (Nat.card T * cost w A) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul l r
      _ = _ := by ac_rfl
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ r).trans le)
      (Nat.mul_pos Nat.card_pos (cost_pos w A))

/- A strict chain of optimal pairs. Cutting a chain down from M to D can
lose at most two steps: one when each coordinate crosses N. -/
private inductive Chain (X : Subgroup P) (m : ℕ) (A T : Subgroup P) :
    ℕ → Subgroup P → Subgroup P → Prop where
  | start (p : Opt X m A T) : Chain X m A T 0 A T
  | step {n C E Y Z} (s : Chain X m A T n C E) (p : Opt X m Y Z)
      (inc : C < Y) (dec : Z ≤ E) : Chain X m A T (n+1) Y Z

variable {Y' Z : Subgroup P}

omit [Finite P] in
private theorem Chain.ends (s : Chain X m A T n C E) : Opt X m A T ∧ Opt X m C E := by
  induction s with
  | start p => exact ⟨p, p⟩
  | step _ p _ _ ih => exact ⟨ih.1, p⟩

omit [Finite P] in
private theorem Chain.pre (s : Chain X m A T n C E) (p : Opt X m Y' Z)
    (i : Y' < A) (d : T ≤ Z) : Chain X m Y' Z (n+1) C E := by
  induction s with
  | start q => exact (Chain.start p).step q i d
  | step _ q j f ih => exact ih.step q j f

omit [Finite P] in
private theorem Chain.enlarge (s : Chain X m A T n C E) (l : X ≤ Y) :
    Chain Y m A T n C E := by
  induction s with
  | start p => exact .start (p.enlarge l)
  | step _ p i d ih => exact ih.step (p.enlarge l) i d

private theorem Chain.length (s : Chain X m A T n C E) : n ≤ Nat.card C := by
  induction s with
  | start => exact Nat.zero_le _
  | step _ _ i _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (card_strict i))

private theorem Chain.send (s : Chain X m A T n C E) (e : X ≃* Y) :
    Chain Y m (L10.send e A) (L10.send e T) n (L10.send e C) (L10.send e E) := by
  induction s with
  | start p => exact .start (p.send e)
  | step t p i d ih =>
    refine ih.step (p.send e) ⟨map_mono (subgroupOf_mono _ i.le), ?_⟩
      (map_mono (subgroupOf_mono _ d))
    intro h
    have le := card_le_of_le h
    rw [send_card e p.left, send_card e t.ends.2.left] at le
    exact (card_strict i).not_ge le

private def stage (w : Witness P) (A T : Subgroup P) : ℕ := by
  classical
  exact (if A ≤ w.N then 0 else 1) + (if T ≤ w.N then 1 else 0)

private theorem stage_le (w : Witness P) (A T : Subgroup P) : stage w A T ≤ 2 := by
  unfold stage
  split_ifs <;> decide

private theorem stage_step (i : A ≤ C) (d : E ≤ T) (w : Witness P) :
    stage w A T ≤ stage w C E ∧
    (stage w A T = stage w C E → cost w A = cost w C ∧ cost w T = cost w E) := by
  classical
  have a : C ≤ w.N → A ≤ w.N := i.trans
  have t : T ≤ w.N → E ≤ w.N := d.trans
  unfold stage cost
  split_ifs <;> simp_all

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
      have hlt : stage w C E < stage w Y Z := by
        apply lt_of_le_of_ne ls
        intro heq
        obtain ⟨ha, ht⟩ := hs heq
        have r := (cut_opt c b s.ends.2).2
        rw [he, ha, ht, ← eq] at r
        exact (Nat.mul_lt_mul_of_pos_right (card_strict i) (cost_pos w Z)).ne r
      rw [← he, hb]
      exact ⟨k, t, by omega⟩
    · exact ⟨k+1, t.step q lt ib, by omega⟩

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
  have nle : w.N ≤ even f := by
    rw [← cyclic]
    exact sup_le le fun x hx => show f x ^ 2 = 1 by rw [(ker x).mpr hx.1, one_pow]
  obtain ⟨x, hx, out⟩ := w.square_outside c.full
  exact out ((ker _).mp (by rw [map_pow]; exact nle hx))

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
    have lift (z : P) (hz : z ∈ L) (he : f y = f z) : y ∈ L := by
      apply (L.mul_mem_cancel_right (L.inv_mem hz)).mp
      exact ml ((ker _).mp (by rw [map_mul, map_inv, he, mul_inv_cancel]))
    rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
      b = 1 ∨ b = a ∨ b = a ^ 2 ∨ b = a ^ 3) (f t) (f y) odd with h0 | h1 | h2 | h3
    · exact ml ((ker _).mp h0)
    · exact lift _ tl h1
    · exact lift _ (L.pow_mem tl 2) (by rw [map_pow, h2])
    · exact lift _ (L.pow_mem tl 3) (by rw [map_pow, h3])
  have eq : w.U = w.W := eq_of_le_of_card_ge uw (centerRule.card_inside w.iso.some).ge
  have out : ¬ w.M ≤ w.N := fun le =>
    c.moving (le_inf (CD.topRule.inside_le _) ((CD.topRule.inside_le _).trans le))
  have g := gain c out (T := w.W) (by
    rw [← eq]
    exact fun _ hx => (mem_B.mp hx).2.2)
  rw [relIndex_eq_one.mpr le_rfl] at g
  contradiction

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
  have back (x : P) (hx : x ∈ w.U) (he : δ (δ x) = 1) : δ x = 1 := by
    rw [twice x hx] at he
    have eq : MulAut.conj (t ^ 2) x = x := mul_right_cancel (he.trans (sq x hx).symm)
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at eq
    have tx : t * x = x * t := Classical.byContradiction fun ne => h x hx ne eq
    unfold δ g
    rw [MulAut.conj_apply, tx, mul_inv_cancel_right, sq x hx]
  obtain ⟨x, hx, ne⟩ := moved c f ker odd
  have eq := back _ hx (back _ (mem _ hx) (back _ (mem _ (mem _ hx)) (four _ hx)))
  exact ne (mul_right_cancel (eq.trans (sq x hx).symm))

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
    have idx : (even f).relIndex A = 2 := by
      apply relIndex_eq_two_iff.mpr
      refine ⟨t, ht, fun x _ => ?_⟩
      change Xor (f (x * t) ^ 2 = 1) (f x ^ 2 = 1)
      rw [map_mul]
      exact (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
        Xor ((b * a) ^ 2 = 1) (b ^ 2 = 1)) _ _ odd
    rw [← idx, card_cut]
  have q : Pair w.N (A ⊓ even f) S :=
    ⟨inf_le_left.trans p.left, inf_le_left, inf_le_right⟩
  refine ⟨S, ⟨q, le_antisymm (b q) ?_⟩, lt.le⟩
  calc
    m = Nat.card ↥(A ⊓ even f) * 2 * Nat.card T := by rw [half, p.eq]
    _ = Nat.card ↥(A ⊓ even f) * (Nat.card T * 2) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ dbl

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
  have down : S ≤ E := by
    have o := ss.ends.2
    have incl : E ⊔ S ≤ centralizer (C : Set P) :=
      sup_le o.cent (mid.cent.trans (centralizer_le first.le))
    have h := b (A := C) (T := E ⊔ S) ⟨o.left, sup_le o.right mid.right, incl⟩
    have l' := Nat.le_of_mul_le_mul_left (h.trans o.eq.ge) Nat.card_pos
    exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left l').ge
  exact ⟨_, _, _, _, ((ss.pre low dec le_sup_left).step mid first down).step high last le⟩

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
  have unbounded (j : ℕ) : ∃ n A T C E, Chain w.D m A T n C E ∧ j ≤ n := by
    induction j with
    | zero =>
      exact ⟨0, _, _, _, _, .start (cut_opt c bm (p.send e.symm)).1, le_rfl⟩
    | succ j ih =>
      obtain ⟨n, A, T, C, E, s, l⟩ := ih
      obtain ⟨A', T', C', E', r⟩ := extend_chain c f ker b p ht odd s
      obtain ⟨k, q, hk⟩ := (r.send e.symm).project c bm
      have h := stage_le w (send e.symm C') (send e.symm E')
      exact ⟨k, _, _, _, _, q, by omega⟩
  obtain ⟨n, _, _, C, _, s, hn⟩ := unbounded (Nat.card P + 1)
  exact (Nat.not_succ_le_self _) (hn.trans (s.length.trans C.card_le_card_group))

end L10

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 cover lemma via H2.6. -/
theorem leaf_L10 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (cyclic : w.HN ⊔ w.D = w.N) : False := by
  exact L10.contradiction_of_cyclic c cyclic

/-- [OPEN] c4/test1/report.md H2.6: plane transport at r = 2. -/
theorem leaf_O1 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (middle : w.imageN = 2) : False := by
  sorry

theorem split_N10 (w : Witness P) : w.HP ≤ w.N ∨ ¬ w.HP ≤ w.N := Classical.em _

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6: H_P ≤ N forces H_M ≤ D. -/
theorem leaf_L11 (w : Witness P) (c : w.Branch 2 1) (stationary : w.HP ≤ w.N) :
    False := by
  sorry

theorem split_N11 (w : Witness P) :
    w.HP ⊔ w.M ≠ ⊤ ∨ (w.HP ⊔ w.M = ⊤ ∧ w.HP < ⊤) ∨ w.HP = ⊤ := by
  by_cases h : w.HP ⊔ w.M = ⊤
  · rcases lt_or_eq_of_le (le_top : w.HP ≤ ⊤) with lt | eq
    · exact Or.inr (Or.inl ⟨h, lt⟩)
    · exact Or.inr (Or.inr eq)
  · exact Or.inl h

/-- [OPEN] c3/test1/report.md H5.6: H_P has proper image in P/M. -/
theorem leaf_O2 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (proper : w.HP ⊔ w.M ≠ ⊤) : False := by
  sorry

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6, proper sub-witness on H_P. -/
theorem leaf_L12 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (onto : w.HP ⊔ w.M = ⊤) (proper : w.HP < ⊤) : False := by
  sorry

/-- [OPEN] c3/test1/report.md H5.6: H_P = P in the (2,1) branch. -/
theorem leaf_O3 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) : False := by
  sorry

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.7, replacement in each overgroup. -/
theorem split_N12 (w : Witness P) (c : w.Branch 1 1) : w.b = 1 ∨ w.b = 2 := by
  sorry

theorem split_N13 (w : Witness P) (c : w.Branch 1 1) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.2, ambient CD equality. -/
theorem leaf_L13 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (line : w.Intermediate (w.HM ⊔ w.N)) : False := by
  sorry

theorem split_N14 (w : Witness P) (c : w.Branch 1 1) : w.s = 1 ∨ 2 ≤ w.s := by
  have := c.toSafe.r_le_s
  have := c.rank.1
  omega

/-- [OPEN] c4/test1/report.md H2.4–H2.5: b = s = 1. -/
theorem leaf_O4 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) : False := by
  sorry

theorem split_N15 (w : Witness P) (c : w.Branch 1 1) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 application, as in L9. -/
theorem leaf_L14 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (trivial : w.HN ≤ w.D) : False := by
  sorry

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 cover lemma, as in L10. -/
theorem leaf_L15 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (cyclic : w.HN ⊔ w.D = w.N) : False := by
  sorry

/-- [OPEN] c4/test1/report.md H2.3 and H2.6: plane transport at r = 1. -/
theorem leaf_O5 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) : False := by
  sorry

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.7; c4/test1/report.md H2.7.
Exactly two equal character kernels are excluded. -/
theorem split_N16 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) :
    w.Independent ∨ w.Common := by
  sorry

/-- [OPEN] c4/test1/report.md H2.7 alternative 1: independent characters. -/
theorem leaf_O6 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) : False := by
  sorry

theorem split_N17 (w : Witness P) (c : w.Branch 1 1) : w.s = 1 ∨ 2 ≤ w.s :=
  split_N14 w c

/-- [OPEN] CASETREE O7, implicit gap after c4/test1/report.md H2.7: common, s = 1. -/
theorem leaf_O7 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : w.s = 1) : False := by
  sorry

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.5, H_M ∩ D = H_D and H_M ≰ D. -/
theorem split_N18 (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s) :
    w.q = 2 ∨ w.q = 4 := by
  sorry

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.8 ¶3–4: a line needs independent characters. -/
theorem leaf_L16 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 2) : False := by
  sorry

theorem split_N19 (w : Witness P) (c : w.Branch 1 1) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.5; c4/test1/report.md H2.3 interval lemma. -/
theorem leaf_L17 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (trivial : w.HN ≤ w.D) : False := by
  sorry

/-- [OPEN] CASETREE O8, implicit gap after c4/test1/report.md H2.9: cyclic projection. -/
theorem leaf_O8 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (cyclic : w.HN ⊔ w.D = w.N) :
    False := by
  sorry

/-- [OPEN] CASETREE O9, implicit gap after c3/test1/report.md H5.5: b = 2 plane transport. -/
theorem leaf_O9 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (middle : w.imageN = 2) :
    False := by
  sorry

/-! ### Assembly -/

theorem branch22 (w : Witness P) (c : w.Branch 2 2) : False := by
  rcases split_N8 w c with line | plane
  · exact leaf_L8 w c line
  rcases split_N9 w c with trivial | cyclic | middle
  · exact leaf_L9 w c plane trivial
  · exact leaf_L10 w c plane cyclic
  · exact leaf_O1 w c plane middle

theorem branch21 (w : Witness P) (c : w.Branch 2 1) : False := by
  rcases split_N10 w with stationary | moves
  · exact leaf_L11 w c stationary
  rcases split_N11 w with proper | ⟨onto, proper⟩ | allP
  · exact leaf_O2 w c moves proper
  · exact leaf_L12 w c moves onto proper
  · exact leaf_O3 w c moves allP

theorem branch11 (w : Witness P) (c : w.Branch 1 1) : False := by
  rcases split_N12 w c with one | two
  · rcases split_N13 w c with line | plane
    · exact leaf_L13 w c one line
    rcases split_N14 w c with hs | hs
    · exact leaf_O4 w c one plane hs
    rcases split_N15 w c with trivial | cyclic | middle
    · exact leaf_L14 w c one plane hs trivial
    · exact leaf_L15 w c one plane hs cyclic
    · exact leaf_O5 w c one plane hs middle
  · rcases split_N16 w c two with indep | common
    · exact leaf_O6 w c two indep
    rcases split_N17 w c with hs | hs
    · exact leaf_O7 w c two common hs
    rcases split_N18 w c hs with hq | hq
    · exact leaf_L16 w c two common hs hq
    rcases split_N19 w c with trivial | cyclic | middle
    · exact leaf_L17 w c two common hs hq trivial
    · exact leaf_O8 w c two common hs hq cyclic
    · exact leaf_O9 w c two common hs hq middle

theorem no_minWitness (w : Witness P) (hmin : IsMinWitness w) : False := by
  rcases split_N0 w with eq | ne
  · exact leaf_L1 w eq
  rcases split_N1 w with proper | full
  · exact leaf_L2 w ne proper
  rcases split_N2 w with safe | escape
  · have c : w.Safe := ⟨hmin, full, safe⟩
    rcases split_N3 w with zero | hr
    · exact leaf_L4 w hmin full safe zero
    rcases split_N4 w with zero | hd
    · exact leaf_L5 w hr zero
    rcases split_N5 w hr hd with large | small
    · exact leaf_L6 w hmin full safe large
    rcases split_N6 w with stationary | moving
    · exact leaf_L7 w c small stationary
    rcases split_N7 w small with rank | rank | rank
    · exact branch22 w ⟨c, moving, rank⟩
    · exact branch21 w ⟨c, moving, rank⟩
    · exact branch11 w ⟨c, moving, rank⟩
  · exact leaf_L3 w hmin full escape

theorem disproof : ¬ MainStmt := by
  rintro ⟨P, g, f, M, N, nm, nn, two, iso, cyclic, klein, overIso⟩
  let w : Witness P := ⟨M, N, nm, nn, two, iso, cyclic, klein, overIso⟩
  obtain ⟨Q, gQ, fQ, v, hmin⟩ := exists_minWitness w
  exact no_minWitness v hmin

end
end OMA.Sk163306
