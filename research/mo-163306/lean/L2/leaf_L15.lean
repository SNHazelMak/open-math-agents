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

private theorem big_center (c : w.Branch 1 1) (hs : 2 ≤ w.s) : ¬ w.SD ≤ w.W := by
  intro h
  have le : w.R ⊓ w.W ≤ w.U := by
    intro z hz
    obtain ⟨_, h2, hc⟩ := mem_B.mp hz.1
    exact mem_B.mpr ⟨(c.safe hz.2).1, h2,
      centralizer_le (show (w.M : Set P) ⊆ ↑(⊤ : Subgroup P) from fun _ _ => mem_top _) hc⟩
  have hi := relIndex_le_of_le_left le (rel_ne_zero _ w.W)
  rw [inf_relIndex_right] at hi
  have b : w.s ≤ w.r :=
    Nat.log_mono_right ((relIndex_le_of_le_right h (rel_ne_zero w.U w.W)).trans hi)
  rw [c.rank.1] at b
  omega

-- A cyclic group acting on an elementary abelian 2-group has a larger
-- fixed space for the square of its generator, unless it acts trivially.
omit [Finite P] in
private theorem extra_fixed (X : Subgroup P) [n : X.Normal] (t : P)
    (comm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x)
    (e : ∀ x ∈ X, x ^ 2 = 1) (four : ∀ x ∈ X, Commute (t ^ 4) x)
    (moves : ¬ ∀ x ∈ X, Commute t x) :
    ∃ z ∈ X, Commute (t ^ 2) z ∧ ¬ Commute t z := by
  let f := MulAut.conj t
  have fx {x : P} (hx : x ∈ X) : f x ∈ X := n.conj_mem x hx t
  have sq (x : P) : Commute (t ^ 2) x ↔ f (f x) = x := by
    change t ^ 2 * x = x * t ^ 2 ↔ t * (t * x * t⁻¹) * t⁻¹ = x
    rw [← mul_inv_eq_iff_eq_mul]
    simp only [pow_two, mul_inv_rev, mul_assoc]
  have one (x : P) : Commute t x ↔ f x = x := by
    change t * x = x * t ↔ t * x * t⁻¹ = x
    rw [mul_inv_eq_iff_eq_mul]
  by_contra! no
  have fix {x : P} (hx : x ∈ X) (h : f (f x) = x) : f x = x :=
    (one x).mp (no x hx ((sq x).mpr h))
  have step {x : P} (hx : x ∈ X) (h : f (f x * x) = f x * x) : f (f x) = x := by
    rw [map_mul] at h
    exact mul_right_cancel (h.trans (comm _ (fx hx) _ hx))
  apply moves
  intro x hx
  have h4 : f (f (f (f x))) = x := by
    change t * (t * (t * (t * x * t⁻¹) * t⁻¹) * t⁻¹) * t⁻¹ = x
    calc
      _ = t ^ 4 * x * (t ^ 4)⁻¹ := by simp only [pow_succ, pow_zero, one_mul,
          mul_inv_rev, mul_assoc]
      _ = x := mul_inv_eq_iff_eq_mul.mpr (four x hx)
  have h₁ : f (f (f x * x)) = f x * x := by
    have y := X.mul_mem (fx hx) hx
    have h₂ : f (f (f (f x * x) * (f x * x))) = f (f x * x) * (f x * x) := by
      have hh : f (f x * x) * (f x * x) = f (f x) * x := by
        rw [map_mul, mul_assoc, ← mul_assoc (f x), ← pow_two, e _ (fx hx), one_mul]
      rw [hh, map_mul, map_mul, h4]
      exact comm _ hx _ (fx (fx hx))
    exact step y (fix (X.mul_mem (fx y) y) h₂)
  exact (one x).mpr (fix hx (step hx (fix (X.mul_mem (fx hx) hx) h₁)))

private theorem moving_element (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    (cyclic : w.HN ⊔ w.D = w.N) :
    ∃ t ∈ w.HN, t ^ 2 ∉ w.D ∧ ∃ z ∈ w.SD, Commute (t ^ 2) z ∧ ¬ Commute t z := by
  obtain ⟨f, hf, hk⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨u, hu⟩ := (by decide : ∃ u : Four, u ^ 2 ≠ 1)
  have gen : w.M ⊔ w.HN = ⊤ := by
    apply top_unique
    rw [← c.full]
    refine sup_le le_sup_left ?_
    rw [← cyclic]
    exact sup_le le_sup_right (inf_le_left.trans le_sup_left)
  obtain ⟨x, hx⟩ := hf u
  obtain ⟨m, hm, t, ht, rfl⟩ := mem_sup_of_normal_left.mp
    (show x ∈ w.M ⊔ w.HN by rw [gen]; exact mem_top _)
  rw [map_mul, (hk _).mpr hm, one_mul] at hx
  refine ⟨t, ht, fun h => hu ?_, ?_⟩
  · rw [← hx, ← map_pow]; exact (hk _).mpr h.1
  have nt := (biggest w.N).left ht
  have t4 : t ^ 4 ∈ w.D :=
    ⟨(hk _).mp (by rw [map_pow]; exact (by decide : ∀ a : Four, a ^ 4 = 1) _),
      w.N.pow_mem nt _⟩
  let _ := centerRule.inside_normal w.D
  refine extra_fixed w.SD t (fun a ha b hb => mem_centralizer_iff.mp (mem_B.mp hb).2.2
    a (mem_B.mp ha).1) (fun a ha => (mem_B.mp ha).2.1)
    (fun a ha => mem_centralizer_iff.mp (mem_B.mp ha).2.2 _ t4) ?_
  intro all
  apply big_center w c hs
  intro a ha
  obtain ⟨hd, he, hc⟩ := mem_B.mp ha
  refine mem_B.mpr ⟨hd.2, he, mem_centralizer_iff.mpr ?_⟩
  intro y hy
  obtain ⟨k, hky⟩ : ∃ k : ℕ, f y = f t ^ k := by
    rw [hx]
    have q := (by decide : ∀ v u : Four, u ^ 2 ≠ 1 →
      v = 1 ∨ v = u ∨ v = u ^ 2 ∨ v = u ^ 3) (f y) u hu
    rcases q with q | q | q | q
    · exact ⟨0, by simpa using q⟩
    · exact ⟨1, by simpa using q⟩
    · exact ⟨2, q⟩
    · exact ⟨3, q⟩
  have hd' : y * (t ^ k)⁻¹ ∈ w.D :=
    ⟨(hk _).mp (by rw [map_mul, map_inv, map_pow, hky, mul_inv_cancel]),
      w.N.mul_mem hy (w.N.inv_mem (w.N.pow_mem nt k))⟩
  have com : Commute (y * (t ^ k)⁻¹) a := mem_centralizer_iff.mp hc _ hd'
  simpa using (com.mul_left ((all a ha).pow_left k)).eq

private theorem middle_N (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    (cyclic : w.HN ⊔ w.D = w.N) :
    ∃ J L, Opt w.N J L ∧ J < w.HN ∧
      ∀ A E, Opt w.D A E → A ≤ w.HN → cdK w.N ≤ A → cdK w.N < A ∧ A < J := by
  obtain ⟨t, ht, h2, z, hz, z2, zn⟩ := moving_element w c hs cyclic
  let J := w.HN ⊓ centralizer ({z} : Set P)
  let L := cdK w.N ⊔ zpowers z
  have jt : t ∉ J := fun h => zn (mem_centralizer_singleton_iff.mp h.2)
  have j2 : t ^ 2 ∈ J := ⟨w.HN.pow_mem ht _, mem_centralizer_singleton_iff.mpr z2⟩
  have jl : J < w.HN := ⟨inf_le_left, fun le => jt (le ht)⟩
  have zk : z ∉ cdK w.N := fun h => zn (mem_centralizer_iff.mp ((biggest w.N).comm h) t ht)
  have le : cdK w.N ≤ L := le_sup_left
  have gain : 2 ≤ (cdK w.N).relIndex L := by
    have nz := rel_ne_zero (cdK w.N) L
    have ne : (cdK w.N).relIndex L ≠ 1 := fun he =>
      zk (relIndex_eq_one.mp he (mem_sup_right (mem_zpowers z)))
    omega
  have cost : J.relIndex w.HN ≤ 2 := by
    have le' : w.HN ⊓ w.D ≤ J := le_inf inf_le_left (fun x hx =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (mem_B.mp hz).2.2 _ hx.2))
    have four : w.D.relIndex w.HN = 4 := by
      rw [← relIndex_sup_right, cyclic, rel_inf_of_le le_rfl, ← relIndex_sup_left,
        c.full, relIndex_top_right, w.indexM]
    have prod := relIndex_mul_relIndex _ _ _ le' jl.le
    rw [inf_relIndex_left w.HN w.D, four] at prod
    have ne : (w.HN ⊓ w.D : Subgroup P).relIndex J ≠ 1 := fun he =>
      h2 (relIndex_eq_one.mp he j2).2
    have nz := rel_ne_zero (w.HN ⊓ w.D) J
    have b := Nat.mul_le_mul_right (J.relIndex w.HN)
      (show 2 ≤ (w.HN ⊓ w.D : Subgroup P).relIndex J by omega)
    omega
  have p : Pair w.N J L := by
    refine ⟨jl.le.trans (biggest w.N).left, sup_le (biggest w.N).right
      (zpowers_le.mpr (mem_B.mp hz).1.2), sup_le
        ((biggest w.N).comm.trans (centralizer_le jl.le)) (zpowers_le.mpr ?_)⟩
    exact mem_centralizer_iff.mpr fun x hx => mem_centralizer_singleton_iff.mp hx.2
  have opt : Opt w.N J L := by
    apply p.opt
    have c₁ := size_inf w.HN J
    rw [inf_eq_right.mpr jl.le] at c₁
    have c₂ := size_inf L (cdK w.N)
    rw [inf_eq_right.mpr le] at c₂
    unfold mass
    rw [← c₁, ← c₂, mul_assoc, mul_comm (J.relIndex w.HN)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cost.trans gain))
  refine ⟨J, L, opt, jl, ?_⟩
  intro A E h ha hk
  exact ⟨⟨hk, fun l => zk (l (h.center hz))⟩,
    ⟨le_inf ha (fun x hx => mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (mem_B.mp hz).2.2 _ (h.left hx))),
      fun l => h2 (h.left (l j2))⟩⟩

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

private theorem rank_D (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    (cyclic : w.HN ⊔ w.D = w.N) (hd : mass w.D = mass w.N)
    {n : ℕ} (rank : Ranked w.N (n + 2)) : 0 < n ∧ Ranked w.D (n - 1) := by
  obtain ⟨J, L, j, jl, between⟩ := middle_N w c hs cyclic
  obtain ⟨r, bound, strict⟩ := rank
  have range (A E : Subgroup P) (h : Opt w.D A E) : 1 ≤ r A E ∧ r A E ≤ n := by
    have opt := h.extend inf_le_right hd
    obtain ⟨lt, gt⟩ := between A E h opt.top opt.bottom
    have lo := strict _ _ _ _ (biggest w.N).swap opt lt
    have hi := strict _ _ _ _ opt j gt
    have hi' := strict _ _ _ _ j (biggest w.N) jl
    have b := bound _ _ (biggest w.N)
    omega
  have hn := range _ _ (biggest w.D)
  refine ⟨hn.1.trans hn.2,
    fun A E => r A E - 1, ?_, ?_⟩
  · intro A E h
    have := range _ _ h
    dsimp only
    omega
  · intro A E C F h k lt
    have := range _ _ h
    have sl := strict _ _ _ _ (h.extend inf_le_right hd) (k.extend inf_le_right hd) lt
    dsimp only
    omega

end L15

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 cover lemma, as in L10. -/
theorem leaf_L15 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (cyclic : w.HN ⊔ w.D = w.N) : False := by
  classical
  have hd := L15.mass_D w hb hs plane
  have h := L15.can_rank w.D
  have m := L15.rank_M w hb hs hd (Nat.find_spec h)
  have n := L15.ranked_iso w.iso.some.symm m
  obtain ⟨pos, shorter⟩ := L15.rank_D w c hs cyclic (hd.trans (L15.mass_iso w.iso.some)) n
  exact Nat.find_min h (Nat.sub_lt pos (by decide : 0 < 1)) shorter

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
