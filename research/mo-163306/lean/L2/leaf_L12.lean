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

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 cover lemma via H2.6. -/
theorem leaf_L10 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (cyclic : w.HN ⊔ w.D = w.N) : False := by
  sorry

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

namespace L12

private abbrev cent (A : Subgroup P) := Subgroup.centralizer (A : Set P)

omit [Finite P] in
private theorem card_rel (A B : Subgroup P) :
    Nat.card (A ⊓ B : Subgroup P) * A.relIndex B = Nat.card B := by
  rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective B.subtype_injective]
  exact (A.subgroupOf B).card_mul_index

private theorem card_join (A B : Subgroup P) :
    Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup P) * Nat.card (A ⊔ B : Subgroup P) := by
  have h := Subgroup.relIndex_le_of_le_right (show B ≤ A ⊔ B from le_sup_right)
    (rel_ne_zero A _)
  have k := card_rel A (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_left] at k
  calc
    _ = Nat.card A * (Nat.card (A ⊓ B : Subgroup P) * A.relIndex B) := by rw [card_rel]
    _ ≤ Nat.card A * (Nat.card (A ⊓ B : Subgroup P) * A.relIndex (A ⊔ B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by rw [mul_left_comm, k]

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
      _ = (Nat.card A * Nat.card B) * (Nat.card (cent A) * Nat.card (cent B)) := by
        unfold cent; ring
      _ ≤ _ := h
      _ = _ := by unfold cent; ring
  intro X
  refine (ha X).trans (Nat.le_of_mul_le_mul_right
    (prod.trans (Nat.mul_le_mul_left _ (hb _))) ?_)
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

private theorem greatest_max (T : Type) [Group T] [Finite T] :
    CD.MaximalWeight (CD.greatest T) := by
  obtain ⟨A, ha⟩ := Finite.exists_max (CD.weight (P := T))
  have : Nonempty {X : Subgroup T // CD.MaximalWeight X} := ⟨⟨A, ha⟩⟩
  obtain ⟨⟨B, hb⟩, hB⟩ := Finite.exists_max fun X : {X : Subgroup T // CD.MaximalWeight X} =>
    Nat.card X.val
  have eq : CD.greatest T = B := by
    unfold CD.greatest
    refine le_antisymm (iSup_le fun X => iSup_le fun hx => ?_)
      (le_iSup_of_le B (le_iSup_of_le hb le_rfl))
    have he : B = B ⊔ X := Subgroup.eq_of_le_of_card_ge le_sup_left
      (hB ⟨B ⊔ X, max_join hb hx⟩)
    exact le_sup_right.trans he.ge
  rw [eq]
  exact hb

private def mass (X : Subgroup P) := CD.weight (CD.greatest X)

private structure Pair (X A C : Subgroup P) : Prop where
  left : A ≤ X
  right : C ≤ X
  comm : C ≤ cent A

private theorem optimal (X : Subgroup P) :
    Pair X (cdH X) (cdK X) ∧ Nat.card (cdH X) * Nat.card (cdK X) = mass X := by
  refine ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, ?_⟩, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg X.subtype (Subgroup.mem_centralizer_iff.mp
      (show c ∈ cent (CD.greatest X) from hc) a ha)
  · unfold cdH cdK Rule.inside
    rw [Subgroup.card_map_of_injective X.subtype_injective,
      Subgroup.card_map_of_injective X.subtype_injective]
    rfl

private theorem pair_bound {X A C : Subgroup P} (h : Pair X A C) :
    Nat.card A * Nat.card C ≤ mass X ∧
      (mass X ≤ Nat.card A * Nat.card C → A ≤ cdH X) := by
  have hc : C.subgroupOf X ≤ cent (A.subgroupOf X) := by
    intro c hC
    apply Subgroup.mem_centralizer_iff.mpr
    intro a hA
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp
      (h.comm (Subgroup.mem_subgroupOf.mp hC)) _ (Subgroup.mem_subgroupOf.mp hA))
  have bd : Nat.card A * Nat.card C ≤ CD.weight (A.subgroupOf X) := by
    unfold CD.weight
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.left).toEquiv,
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.right).toEquiv]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hc)
  refine ⟨bd.trans (greatest_max X _), fun he => ?_⟩
  have ha : CD.MaximalWeight (A.subgroupOf X) := fun Y =>
    (greatest_max X Y).trans (he.trans bd)
  have le : A.subgroupOf X ≤ CD.greatest X :=
    le_iSup_of_le _ (le_iSup_of_le ha le_rfl)
  intro a hA
  exact ⟨⟨a, h.left hA⟩, le (Subgroup.mem_subgroupOf.mpr hA), rfl⟩

private theorem mass_inclusion {X Y : Subgroup P} (h : Y ≤ X) :
    mass Y ≤ mass X ∧ (mass X ≤ mass Y → cdH Y ≤ cdH X) := by
  obtain ⟨⟨ha, hc, comm⟩, he⟩ := optimal Y
  have p : Pair X (cdH Y) (cdK Y) := ⟨ha.trans h, hc.trans h, comm⟩
  rw [← he]
  exact pair_bound p

omit [Finite P] in
private theorem fills {Y X A : Subgroup P} (hy : Y ≤ X)
    (hi : Y.relIndex X = 2) (ha : A ≤ X) (out : ¬ A ≤ Y) : A ⊔ Y = X := by
  have le := sup_le ha hy
  have h := Subgroup.relIndex_mul_relIndex Y (A ⊔ Y) X le_sup_right le
  rw [hi] at h
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, h.symm⟩ with h₁ | h₂
  · exact (out (le_sup_left.trans (Subgroup.relIndex_eq_one.mp h₁))).elim
  · rw [h₂] at h
    exact le_antisymm le (Subgroup.relIndex_eq_one.mp (by omega))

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
          (Y.relIndex C * Y.relIndex A) := by
        rw [mul_comm (Y.relIndex C), mul_mul_mul_comm, card_rel, card_rel]
        exact he.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (cost hb rev) (cost ha comm))
      _ = _ := by rw [mul_mul_mul_comm, gain, gain]
  obtain ⟨bound, incl⟩ := pair_bound hpair
  obtain ⟨mono, incl'⟩ := mass_inclusion hy
  have eq := le_antisymm (ge.trans bound) mono
  refine ⟨eq, le_antisymm ?_ (le_inf (incl' eq.le) (CD.topRule.inside_le _))⟩
  rw [inf_comm]
  exact le_sup_left.trans (incl (mono.trans ge))

private theorem restrict_lines (w : Witness P) (rank : w.Rank 2 1)
    {G : Subgroup P} (hg : w.Intermediate G) :
    mass (⊤ : Subgroup P) = mass G ∧ w.HP ⊓ G = cdH G := by
  have : G.Normal := Subgroup.normal_of_index_eq_two (w.index_line hg).2
  refine wall (Z := w.fixed G) le_top (by
    rw [Subgroup.relIndex_top_right, (w.index_line hg).2])
    (inf_le_left.trans ((centerRule.inside_le w.N).trans hg.1.le)) inf_le_right ?_
  intro hc
  have le : w.fixed G ≤ w.R := fun z hz =>
    mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.1).2.1, hc hz⟩
  have h : w.r ≤ w.d := (Nat.log_mono_right
    (Subgroup.relIndex_le_of_le_left le (rel_ne_zero _ w.W))).trans
    (w.le_lineMax (fun H => Nat.log 2 ((w.fixed H).relIndex w.W)) hg)
  rw [rank.1, rank.2] at h
  omega

private theorem restrict_kernel (w : Witness P) (rank : w.Rank 2 1) :
    mass (⊤ : Subgroup P) = mass w.N ∧ w.HP ⊓ w.N = w.HN := by
  have ex : ∃ G, w.Intermediate G ∧ ¬ w.W ≤ cent G := by
    by_contra! h
    have hd : w.d ≤ 0 := by
      apply w.lineMax_le
      intro G hg
      have e : (w.fixed G).relIndex w.W = 1 :=
        Subgroup.relIndex_eq_one.mpr (le_inf le_rfl (h G hg))
      simp [e]
    rw [rank.2] at hd
    omega
  obtain ⟨G, hg, hm⟩ := ex
  obtain ⟨m, e⟩ := restrict_lines w rank hg
  obtain ⟨m', e'⟩ := wall hg.1.le (w.index_line hg).1 (centerRule.inside_le w.N)
    (fun _ hz => (mem_B.mp hz).2.2) hm
  refine ⟨m.trans m', ?_⟩
  rw [← e, inf_assoc, inf_eq_right.mpr hg.1.le] at e'
  exact e'

private theorem plane (w : Witness P) (rank : w.Rank 2 1) (moves : ¬ w.HP ≤ w.N) :
    w.HP ⊔ w.N = ⊤ := by
  by_contra h
  let G := w.HP ⊔ w.N
  have hg : w.Intermediate G := ⟨⟨le_sup_right, fun hle => moves (le_sup_left.trans hle)⟩,
    lt_top_iff_ne_top.mpr h⟩
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt hg.2
  obtain ⟨H, hh, hxH⟩ := w.covered x
  have e := (restrict_lines w rank hg).2
  rw [inf_eq_left.mpr (show w.HP ≤ G from le_sup_left)] at e
  have iso := CD.topRule.card_inside (w.overIso G H hg.1 hg.2 hh.1 hh.2).some
  have le : cdH H ≤ w.HP := (restrict_lines w rank hh).2.ge.trans inf_le_left
  have eq : cdH H = w.HP := Subgroup.eq_of_le_of_card_ge le
    ((congrArg (fun A : Subgroup P => Nat.card A) e).trans iso).le
  have incl : G ≤ H := sup_le (eq.ge.trans (CD.topRule.inside_le _)) hh.1.le
  have hH := fills (show G ≤ (⊤ : Subgroup P) from le_top)
    (by rw [Subgroup.relIndex_top_right, (w.index_line hg).2])
    (show H ≤ ⊤ from le_top) (fun k => hx (k hxH))
  rw [sup_eq_left.mpr incl] at hH
  exact hh.2.ne hH

private theorem restrict_M (w : Witness P) (rank : w.Rank 2 1)
    (onto : w.HP ⊔ w.M = ⊤) (full : w.HP ⊔ w.N = ⊤) : w.HP ⊓ w.M = w.HM := by
  obtain ⟨m, e⟩ := restrict_kernel w rank
  have hm : mass w.M = mass w.N := by
    rw [← (optimal w.M).2, ← (optimal w.N).2]
    exact congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some)
      (CD.bottomRule.card_inside w.iso.some)
  have le := (mass_inclusion (show w.M ≤ (⊤ : Subgroup P) from le_top)).2
    (m.trans hm.symm).le
  symm
  refine Subgroup.eq_of_le_of_card_ge (le_inf le (CD.topRule.inside_le w.M)) ?_
  have hm' := card_rel w.M w.HP
  have hn' := card_rel w.N w.HP
  rw [inf_comm, ← Subgroup.relIndex_sup_right, onto, Subgroup.relIndex_top_right,
    w.indexM] at hm'
  rw [inf_comm, e, ← Subgroup.relIndex_sup_right, full, Subgroup.relIndex_top_right,
    w.indexN] at hn'
  exact (Nat.le_of_mul_le_mul_right (hm'.trans hn'.symm).le (by decide)).trans
    (CD.topRule.card_inside w.iso.some).ge

private def cutEquiv {X G : Subgroup P} (h : X ⊓ G = cdH G) :
    G.subgroupOf X ≃* CD.topRule.obj G := by
  have eq : (G.subgroupOf X).map X.subtype = cdH G := by
    rw [Subgroup.subgroupOf_map_subtype, inf_comm, h]
  exact ((G.subgroupOf X).equivMapOfInjective X.subtype X.subtype_injective).trans
    ((MulEquiv.subgroupCongr eq).trans
      ((CD.topRule.obj G).equivMapOfInjective G.subtype G.subtype_injective).symm)

private theorem cut_iso {X G H : Subgroup P} (hg : X ⊓ G = cdH G)
    (hh : X ⊓ H = cdH H) (e : G ≃* H) :
    Nonempty (G.subgroupOf X ≃* H.subgroupOf X) := by
  have t := CD.topRule.transport e
  exact ⟨(cutEquiv hg).trans (((e.subgroupMap (CD.topRule.obj G)).trans
    (MulEquiv.subgroupCongr t)).trans (cutEquiv hh).symm)⟩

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
      have k : a⁻¹ * x ∈ w.N.subgroupOf X := by
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← he]
        change (a : P)⁻¹ * ((a : P) * b) ∈ w.N
        rwa [inv_mul_cancel_left]
      simpa using T.mul_mem ha (lo.le k)
    · intro hx
      exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_sup_left
        (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩))
  refine ⟨G, ⟨⟨le_sup_right, ?_⟩, ⟨le_top, ?_⟩⟩, eq⟩
  · intro h
    apply lo.not_ge
    rw [← eq]
    exact fun _ hx => Subgroup.mem_subgroupOf.mpr (h (Subgroup.mem_subgroupOf.mp hx))
  · intro h
    exact hi.ne (eq.symm.trans (Subgroup.subgroupOf_eq_top.mpr (le_top.trans h)))

end L12

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6, proper sub-witness on H_P. -/
theorem leaf_L12 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (onto : w.HP ⊔ w.M = ⊤) (proper : w.HP < ⊤) : False := by
  have full := L12.plane w c.rank moves
  have m := L12.restrict_M w c.rank onto full
  have n := (L12.restrict_kernel w c.rank).2
  have smaller : Nat.card w.HP < Nat.card P := by
    by_contra! h
    exact proper.ne (Subgroup.eq_of_le_of_card_ge le_top (by rwa [Subgroup.card_top]))
  refine c.minimal w.HP smaller
    { M := w.M.subgroupOf w.HP
      N := w.N.subgroupOf w.HP
      normalM := inferInstance
      normalN := inferInstance
      two := w.two.to_subgroup w.HP
      iso := L12.cut_iso m n w.iso.some
      cyclic := ⟨(L12.quotientCut w.HP w.M onto).trans w.cyclic.some⟩
      klein := ⟨(L12.quotientCut w.HP w.N full).trans w.klein.some⟩
      overIso := ?_ }
  intro T U ht hT hu hU
  obtain ⟨G, hg, rfl⟩ := L12.lift_line w ht hT
  obtain ⟨H, hh, rfl⟩ := L12.lift_line w hu hU
  exact L12.cut_iso (L12.restrict_lines w c.rank hg).2 (L12.restrict_lines w c.rank hh).2
    (w.overIso G H hg.1 hg.2 hh.1 hh.2).some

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
