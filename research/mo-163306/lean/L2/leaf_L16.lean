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

namespace L16

open Subgroup

/- Work with commuting pairs in the ambient group. The join inequality shows
that the largest maximizer is itself optimal, so an optimal pair in G has
both coordinates inside cdH G. -/
private abbrev C (X : Subgroup P) := centralizer (X : Set P)

private theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := Y)))
  rw [mul_assoc, relIndex_mul_index h, card_mul_index, card_mul_index]

private theorem card_inf (X Y : Subgroup P) :
    Nat.card (X ⊓ Y : Subgroup P) * X.relIndex Y = Nat.card Y := by
  simpa only [rel_inf_of_le (le_refl Y)] using
    card_rel (show X ⊓ Y ≤ Y from inf_le_right)

private theorem twice {X Y : Subgroup P} (h : X < Y) :
    2 * Nat.card X ≤ Nat.card Y := by
  have hn := rel_ne_zero X Y
  have he : X.relIndex Y ≠ 1 := mt relIndex_eq_one.mp h.not_ge
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ X.relIndex Y by omega)).trans_eq (card_rel h.le)

private theorem join_bound (X Y : Subgroup P) :
    Nat.card X * Nat.card Y ≤ Nat.card (X ⊔ Y : Subgroup P) * Nat.card (X ⊓ Y : Subgroup P) := by
  have hi : X.relIndex Y ≤ X.relIndex (X ⊔ Y) :=
    relIndex_le_of_le_right le_sup_right (rel_ne_zero _ _)
  calc
    _ = Nat.card X * X.relIndex Y * Nat.card (X ⊓ Y : Subgroup P) := by
      rw [mul_assoc, mul_comm (X.relIndex Y), card_inf]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hi).trans_eq (card_rel le_sup_left))

private theorem maximal_join {X Y : Subgroup P} (hx : CD.MaximalWeight X)
    (hy : CD.MaximalWeight Y) : CD.MaximalWeight (X ⊔ Y) := by
  have c₁ : C X ⊓ C Y ≤ C (X ⊔ Y) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right))
  have c₂ : C X ⊔ C Y ≤ C (X ⊓ Y) :=
    sup_le (centralizer_le (show (↑(X ⊓ Y : Subgroup P) : Set P) ⊆ X from fun _ h => h.1))
      (centralizer_le (show (↑(X ⊓ Y : Subgroup P) : Set P) ⊆ Y from fun _ h => h.2))
  have cp : Nat.card (C X) * Nat.card (C Y) ≤
      Nat.card (C (X ⊔ Y)) * Nat.card (C (X ⊓ Y)) := by
    rw [mul_comm (Nat.card (C (X ⊔ Y)))]
    exact (join_bound _ _).trans (Nat.mul_le_mul (card_le_of_le c₂) (card_le_of_le c₁))
  intro Z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < CD.weight Y from Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    _ ≤ CD.weight X * CD.weight Y := Nat.mul_le_mul_right _ (hx Z)
    _ ≤ CD.weight (X ⊔ Y) * CD.weight (X ⊓ Y) := by
      unfold CD.weight
      rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card (X ⊔ Y : Subgroup P))]
      exact Nat.mul_le_mul (join_bound X Y) cp
    _ ≤ _ := Nat.mul_le_mul_left _ (hy _)

private theorem greatest_max (G : Type) [Group G] [Finite G] :
    CD.MaximalWeight (CD.greatest G) := by
  obtain ⟨T, ht⟩ := Finite.exists_max (CD.weight (P := G))
  let _ : Nonempty {X : Subgroup G // CD.MaximalWeight X} := ⟨⟨T, ht⟩⟩
  obtain ⟨⟨X, hx⟩, hcard⟩ := Finite.exists_max
    (fun X : {X : Subgroup G // CD.MaximalWeight X} => Nat.card X.val)
  have eq : CD.greatest G = X := by
    unfold CD.greatest
    refine le_antisymm (iSup_le fun Y => iSup_le fun hy => ?_)
      (le_iSup_of_le X (le_iSup_of_le hx le_rfl))
    have e : X = X ⊔ Y := eq_of_le_of_card_ge le_sup_left (hcard ⟨_, maximal_join hx hy⟩)
    exact le_sup_right.trans e.ge
  rwa [eq]

private abbrev mass (G : Subgroup P) := Nat.card (cdH G) * Nat.card (cdK G)

private theorem mass_pos (G : Subgroup P) : 0 < mass G := Nat.mul_pos Nat.card_pos Nat.card_pos

private theorem mass_eq (G : Subgroup P) : mass G = CD.weight (CD.greatest G) := by
  unfold mass cdH cdK Rule.inside
  rw [card_map_of_injective G.subtype_injective, card_map_of_injective G.subtype_injective]
  rfl

private theorem pair {X Y G : Subgroup P} (hx : X ≤ G) (hy : Y ≤ G) (hc : X ≤ C Y) :
    Nat.card X * Nat.card Y ≤ mass G ∧
    (mass G ≤ Nat.card X * Nat.card Y → X ≤ cdH G) := by
  have sub : Y.subgroupOf G ≤ centralizer (X.subgroupOf G : Set G) := by
    intro y h
    exact mem_centralizer_iff.mpr fun x h' =>
      Subtype.ext (mem_centralizer_iff.mp (le_centralizer_iff.mp hc h) _ h')
  have b : Nat.card X * Nat.card Y ≤ CD.weight (X.subgroupOf G) := by
    have a : Nat.card X = Nat.card (X.subgroupOf G) := by
      simpa only [map_subgroupOf_eq_of_le hx] using
        (show Nat.card ((X.subgroupOf G).map G.subtype) = _ from card_map_of_injective G.subtype_injective)
    have d : Nat.card Y = Nat.card (Y.subgroupOf G) := by
      simpa only [map_subgroupOf_eq_of_le hy] using
        (show Nat.card ((Y.subgroupOf G).map G.subtype) = _ from card_map_of_injective G.subtype_injective)
    exact Nat.mul_le_mul a.le (d.le.trans (card_le_of_le sub))
  rw [mass_eq]
  refine ⟨b.trans (greatest_max G _), fun h => ?_⟩
  have hm : CD.MaximalWeight (X.subgroupOf G) :=
    fun Z => (greatest_max G Z).trans (h.trans b)
  have e : X.subgroupOf G ≤ CD.greatest G :=
    le_iSup_of_le (X.subgroupOf G) (le_iSup_of_le hm le_rfl)
  exact (map_subgroupOf_eq_of_le hx).ge.trans (map_mono e)

private theorem hle (X : Subgroup P) : cdH X ≤ X := CD.topRule.inside_le X
private theorem kle (X : Subgroup P) : cdK X ≤ X := CD.bottomRule.inside_le X

private theorem k_eq (G : Subgroup P) : cdK G = G ⊓ C (cdH G) := by
  apply le_antisymm
  · refine le_inf (kle _) ?_
    rintro _ ⟨x, hx, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg G.subtype (mem_centralizer_iff.mp hx y hy)
  · intro x hx
    refine ⟨⟨x, hx.1⟩, mem_centralizer_iff.mpr ?_, rfl⟩
    intro y hy
    exact Subtype.ext (mem_centralizer_iff.mp hx.2 _ ⟨y, hy, rfl⟩)

private theorem hc (G : Subgroup P) : cdH G ≤ C (cdK G) := by
  rw [k_eq]
  exact le_centralizer_iff.mpr inf_le_right

private theorem h_eq (G : Subgroup P) : cdH G = G ⊓ C (cdK G) := by
  have h := le_inf (hle G) (hc G)
  exact le_antisymm h ((pair inf_le_left (kle G) inf_le_right).2
    (Nat.mul_le_mul_right _ (card_le_of_le h)))

private theorem bk (G : Subgroup P) : B G ≤ cdK G := by
  rw [k_eq]
  exact le_inf (centerRule.inside_le _) ((show B G ≤ C G from fun _ h =>
    (mem_B.mp h).2.2).trans (centralizer_le (hle G)))

private theorem mass_mono {X G : Subgroup P} (h : X ≤ G) : mass X ≤ mass G :=
  (pair ((hle _).trans h) ((kle _).trans h) (hc X)).1

private theorem h_mono {X G : Subgroup P} (h : X ≤ G) (m : mass G ≤ mass X) :
    cdH X ≤ cdH G :=
  (pair ((hle _).trans h) ((kle _).trans h) (hc X)).2 m

private theorem kh (G : Subgroup P) : cdK G ≤ cdH G :=
  (pair (kle G) (hle G) (le_centralizer_iff.mp (hc G))).2 (mul_comm _ _).le

omit [Finite P] in
private theorem sup_cent {X Y U V : Subgroup P}
    (a : X ≤ C U) (b : X ≤ C V) (c : Y ≤ C U) (d : Y ≤ C V) :
    X ⊔ Y ≤ C (U ⊔ V) :=
  le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp (sup_le a c))
    (le_centralizer_iff.mp (sup_le b d)))

private theorem gain {X Y D W : Subgroup P} (idx : D.relIndex X ≤ 2)
    (move : W ≤ Y → X ≤ D) :
    Nat.card (D ⊓ Y : Subgroup P) * D.relIndex X ≤ Nat.card ((D ⊓ Y) ⊔ W : Subgroup P) := by
  by_cases h : X ≤ D
  · rw [relIndex_eq_one.mpr h, mul_one]
    exact card_le_of_le le_sup_left
  have lt : D ⊓ Y < (D ⊓ Y) ⊔ W :=
    ⟨le_sup_left, fun e => h (move (le_sup_right.trans (e.trans inf_le_right)))⟩
  exact (Nat.mul_le_mul_left _ idx).trans (by rw [mul_comm]; exact twice lt)

-- Intersect both coordinates with D and adjoin W. Each loss of a factor
-- of two on one side forces a gain of at least two on the other.
private theorem replace_pair {G D W : Subgroup P} (hw : W ≤ D) (cw : W ≤ C D)
    (hi : D.relIndex (cdH G) ≤ 2)
    (move : ∀ X : Subgroup P, X ≤ G → W ≤ C X → X ≤ D) : mass G ≤ mass D := by
  let X := cdH G
  let Y := cdK G
  have a := gain (Y := Y) (W := W) hi (fun h =>
    move X (hle G) (h.trans (le_centralizer_iff.mp (hc G))))
  have b := gain (X := Y) (Y := X) (D := D) (W := W)
    ((relIndex_le_of_le_right (kh G) (rel_ne_zero _ _)).trans hi)
    (fun h => move Y (kle G) (h.trans (hc G)))
  have cc : D ⊓ X ≤ C (D ⊓ Y) := inf_le_right.trans ((hc G).trans
    (centralizer_le (show (↑(D ⊓ Y : Subgroup P) : Set P) ⊆ Y from fun _ h => h.2)))
  have co : (D ⊓ X) ⊔ W ≤ C ((D ⊓ Y) ⊔ W) :=
    sup_cent cc (inf_le_left.trans (le_centralizer_iff.mp cw))
      (le_centralizer_iff.mp (inf_le_left.trans (le_centralizer_iff.mp cw)))
      (hw.trans (le_centralizer_iff.mp cw))
  refine le_trans ?_ ((pair (sup_le inf_le_left hw) (sup_le inf_le_left hw) co).1)
  refine le_trans ?_ (Nat.mul_le_mul b a)
  change Nat.card X * Nat.card Y ≤ _
  rw [← card_inf D X, ← card_inf D Y]
  exact le_of_eq (by dsimp only [X, Y]; ac_rfl)

private theorem line_gen (w : Witness P) {G X : Subgroup P} (g : w.Intermediate G)
    (hx : X ≤ G) (hn : ¬ X ≤ w.N) : X ⊔ w.N = G := by
  have sub : X ⊔ w.N ≤ G := sup_le hx g.1.le
  have a := relIndex_mul_relIndex _ _ _ le_sup_right sub
  rw [(w.index_line g).1] at a
  have div : w.N.relIndex (X ⊔ w.N) ∣ 2 := ⟨_, a.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp div with h | h
  · exact (hn (le_sup_left.trans (relIndex_eq_one.mp h))).elim
  · rw [h] at a
    exact le_antisymm sub (relIndex_eq_one.mp (by omega))

private theorem line_pair (w : Witness P) (hb : w.b = 2) (common : w.Common)
    {I : Subgroup P} (ci : ∀ G, w.Intermediate G → cdK G = I) :
    I ≤ w.N ∧ ∀ G, w.Intermediate G → cdH G ⊔ w.N = G := by
  obtain ⟨G, H, g, h, gen⟩ := w.two_lines
  have k (T : Subgroup P) (t : w.Intermediate T) : I ≤ T := (ci T t).ge.trans (kle T)
  have ni : I ≤ w.N := by
    by_contra hn
    have eq := (line_gen w g (k G g) hn).symm.trans (line_gen w h (k H h) hn)
    rw [eq, sup_idem] at gen
    exact h.2.ne gen
  refine ⟨ni, fun T t => line_gen w t (hle T) ?_⟩
  intro stat
  have all_stat (U : Subgroup P) (u : w.Intermediate U) : cdH U ≤ w.N := by
    have e : cdH T ≤ cdH U := by
      rw [h_eq U, common U T u t]
      exact le_inf (stat.trans u.1.le) (hc T)
    have eq : cdH T = cdH U :=
      eq_of_le_of_card_ge e (CD.topRule.card_inside (w.overIso _ _ t.1 t.2 u.1 u.2).some).ge
    exact eq.ge.trans stat
  have b : w.b ≤ 1 := by
    apply w.lineMax_le
    intro U u
    have sub := (ci U u).le.trans ni
    have le := (pair (all_stat U u) sub (hc U)).2 (mass_mono u.1.le)
    exact (relIndex_eq_one.mpr le).le
  omega

private theorem moving (w : Witness P) (hr : w.r = 1)
    {I : Subgroup P} (ci : ∀ G, w.Intermediate G → cdK G = I)
    (gen : ∀ G, w.Intermediate G → cdH G ⊔ w.N = G) :
    ∀ X : Subgroup P, w.W ≤ C X → X ≤ w.N := by
  have wn : w.W ≤ C w.N := fun _ h => (mem_B.mp h).2.2
  have ne : ¬ w.W ≤ I := by
    intro h
    have wr : w.W ≤ w.R := by
      intro z hz
      refine mem_B.mpr ⟨mem_top _, (mem_B.mp hz).2.1, mem_centralizer_iff.mpr ?_⟩
      intro x _
      obtain ⟨G, g, hx⟩ := w.covered x
      have central : G ≤ C w.W := by
        rw [← gen G g]
        exact sup_le (le_centralizer_iff.mp ((h.trans (ci G g).ge).trans
          (le_centralizer_iff.mp (hc G)))) (le_centralizer_iff.mp wn)
      exact (mem_centralizer_iff.mp (central hx) _ hz).symm
    unfold Witness.r at hr
    rw [relIndex_eq_one.mpr wr, Nat.log_one_right] at hr
    contradiction
  intro X hx x h
  by_contra hn
  obtain ⟨G, g, hxg⟩ := w.covered x
  have cent : G ≤ C w.W := by
    rw [← line_gen w g (show X ⊓ G ≤ G from inf_le_right)
      (fun le => hn (le ⟨h, hxg⟩))]
    exact sup_le (inf_le_left.trans (le_centralizer_iff.mp hx)) (le_centralizer_iff.mp wn)
  apply ne
  rw [← ci G g, k_eq]
  exact le_inf ((centerRule.inside_le _).trans g.1.le)
    (le_centralizer_iff.mpr ((hle _).trans cent))

private theorem k_mono {X G : Subgroup P} (h : X ≤ G) (m : mass G ≤ mass X) :
    cdK G ≤ cdK X := by
  have a : cdK G ≤ C (cdH X) := le_centralizer_iff.mpr ((h_mono h m).trans (hc G))
  have b : cdK X ⊔ cdK G ≤ C (cdH X) := sup_le (le_centralizer_iff.mp (hc X)) a
  have p := (pair (sup_le ((kle X).trans h) (kle G)) ((hle X).trans h) b).1
  have eq : cdK X = cdK X ⊔ cdK G := eq_of_le_of_card_ge le_sup_left
    (Nat.le_of_mul_le_mul_right ((p.trans m).trans_eq (mul_comm _ _)) Nat.card_pos)
  exact le_sup_right.trans eq.ge

private theorem mass_iso {G H : Subgroup P} (e : G ≃* H) : mass G = mass H := by
  unfold mass cdH cdK
  rw [CD.topRule.card_inside e, CD.bottomRule.card_inside e]

private theorem base (w : Witness P) (hm : ¬ w.HM ≤ w.D) (hq : w.q = 2)
    (safe : w.W ≤ w.D) (mv : ∀ X : Subgroup P, w.W ≤ C X → X ≤ w.N) :
    mass w.M = mass w.D ∧ w.D.relIndex w.HM = 2 ∧ Nat.card (cdK w.D) = 2 * Nat.card (cdK w.M) := by
  have idx : w.D.relIndex w.HM = 2 := by
    have le := relIndex_le_of_le_left (hle w.D) (rel_ne_zero _ w.HM)
    have nz := rel_ne_zero w.D w.HM
    have ne : w.D.relIndex w.HM ≠ 1 := mt relIndex_eq_one.mp hm
    change w.HD.relIndex w.HM = 2 at hq
    change w.D.relIndex w.HM ≤ w.HD.relIndex w.HM at le
    omega
  have c : w.W ≤ C w.D :=
    le_centralizer_iff.mpr (inf_le_right.trans (le_centralizer_iff.mp
      (show w.W ≤ C w.N from fun _ h => (mem_B.mp h).2.2)))
  have m : mass w.M = mass w.D :=
    le_antisymm (replace_pair safe c idx.le (fun X hx hc => le_inf hx (mv X hc)))
      (mass_mono inf_le_left)
  have h := card_rel (h_mono inf_le_left m.le)
  change w.HD.relIndex w.HM = 2 at hq
  rw [hq] at h
  refine ⟨m, idx, Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card w.HD from Nat.card_pos) ?_⟩
  rw [← mul_assoc, h]
  exact m.symm

private theorem line_data (w : Witness P) {I : Subgroup P}
    (ci : ∀ G, w.Intermediate G → cdK G = I)
    (gen : ∀ G, w.Intermediate G → cdH G ⊔ w.N = G)
    (mv : ∀ X : Subgroup P, w.W ≤ C X → X ≤ w.N)
    {G : Subgroup P} (g : w.Intermediate G) :
    mass G = mass w.N ∧ I ≤ cdK w.N ∧ cdK w.N = I ⊔ w.W ∧
    Nat.card (cdK w.N) = 2 * Nat.card I := by
  have idx : w.N.relIndex (cdH G) = 2 := by
    rw [← relIndex_sup_right, gen _ g]
    exact (w.index_line g).1
  have wn : w.W ≤ C w.N := fun _ h => (mem_B.mp h).2.2
  have m : mass G = mass w.N :=
    le_antisymm (replace_pair (centerRule.inside_le _) wn idx.le (fun X _ => mv X))
      (mass_mono g.1.le)
  have ik := (ci G g).ge.trans (k_mono g.1.le m.le)
  have nw : ¬ w.W ≤ I := by
    intro h
    have eq := relIndex_eq_one.mpr (mv _ ((h.trans (ci G g).ge).trans
      (le_centralizer_iff.mp (hc G))))
    omega
  have t := twice (show I < I ⊔ w.W from
    ⟨le_sup_left, fun h => nw (le_sup_right.trans h)⟩)
  have hg : w.N ⊓ cdH G ≤ C (I ⊔ w.W) := by
    apply le_centralizer_iff.mpr
    apply sup_le
    · rw [← ci G g]
      exact le_centralizer_iff.mp (inf_le_right.trans (hc G))
    · exact le_centralizer_iff.mp (inf_le_left.trans (le_centralizer_iff.mp wn))
  have hn : w.N ⊓ cdH G ≤ w.HN := by
    apply (pair inf_le_left ((sup_le ik (bk w.N)).trans (kle _)) hg).2
    rw [← m]
    unfold mass
    rw [ci _ g, ← card_inf w.N (cdH G), idx, mul_assoc]
    exact Nat.mul_le_mul_left _ t
  have card : Nat.card (cdK w.N) ≤ 2 * Nat.card I := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card w.HN from Nat.card_pos)
    change mass w.N ≤ _
    rw [← m]
    unfold mass
    rw [ci _ g, ← card_inf w.N (cdH G), idx, mul_assoc]
    exact Nat.mul_le_mul_right _ (card_le_of_le hn)
  have le := sup_le ik (bk w.N)
  exact ⟨m, ik, (eq_of_le_of_card_ge le (card.trans t)).symm,
    le_antisymm card (t.trans (card_le_of_le le))⟩

-- On the line containing H_M, the pair (H_M ⊔ H_N, K_M ⊓ K_N) optimizes.
private theorem common_le (w : Witness P) (hm : ¬ w.HM ≤ w.D) {I : Subgroup P}
    (md : mass w.M = mass w.D) (km : Nat.card (cdK w.D) = 2 * Nat.card (cdK w.M))
    (ik : I ≤ cdK w.N)
    {G : Subgroup P} (g : w.Intermediate G) (hg : w.HM ≤ G)
    (mg : mass G = mass w.N) (ci : cdK G = I) : I ≤ cdK w.M := by
  have mn := mass_iso w.iso.some
  have nd := mn.symm.trans md
  have kmd : cdK w.M ≤ cdK w.D := k_mono inf_le_left md.le
  have knd : cdK w.N ≤ cdK w.D := k_mono inf_le_right nd.le
  let J := cdK w.M ⊓ cdK w.N
  have half : Nat.card (cdK w.N) ≤ 2 * Nat.card J := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card (cdK w.M) from Nat.card_pos)
    have sub := card_le_of_le (sup_le kmd knd)
    rw [km] at sub
    refine (join_bound _ _).trans ((Nat.mul_le_mul_right _ sub).trans ?_)
    rw [mul_comm 2, mul_assoc]
  have large : 2 * Nat.card w.HN ≤ Nat.card (w.HM ⊔ w.HN : Subgroup P) :=
    twice ⟨le_sup_right, fun e => hm (le_inf (hle _) (le_sup_left.trans (e.trans (hle _))))⟩
  have commute : w.HM ⊔ w.HN ≤ C J := by
    apply sup_le
    · exact le_centralizer_iff.mp (inf_le_left.trans (le_centralizer_iff.mp (hc w.M)))
    · exact le_centralizer_iff.mp (inf_le_right.trans (le_centralizer_iff.mp (hc w.N)))
  have le : w.HM ⊔ w.HN ≤ cdH G := by
    apply (pair (sup_le hg ((hle _).trans g.1.le))
      (inf_le_right.trans ((kle _).trans g.1.le)) commute).2
    rw [mg]
    refine (Nat.mul_le_mul_left (Nat.card w.HN) half).trans ?_
    rw [← mul_assoc, mul_comm (Nat.card w.HN)]
    exact Nat.mul_le_mul_right _ large
  rw [k_eq w.M]
  refine le_inf (ik.trans (knd.trans ((kle _).trans inf_le_left))) ?_
  rw [← ci]
  exact le_centralizer_iff.mp (le_sup_left.trans (le.trans (hc G)))

private theorem fixed_eq {X I : Subgroup P} (hi : I ≤ cdK X)
    (hcard : Nat.card (cdK X) = 2 * Nat.card I) : X ⊓ C I = cdH X := by
  have h : cdH X ≤ X ⊓ C I :=
    le_inf (hle X) (le_centralizer_iff.mpr (hi.trans (le_centralizer_iff.mp (hc X))))
  apply le_antisymm _ h
  by_contra hn
  have t := twice (lt_of_le_not_ge h hn)
  apply hn
  apply (pair inf_le_left (hi.trans (kle X)) inf_le_right).2
  unfold mass
  rw [hcard, ← mul_assoc, mul_comm (Nat.card (cdH X))]
  exact Nat.mul_le_mul_right _ t

-- Rather than choosing odd lifts, use C(I) directly: it projects onto P/N,
-- and its intersections with M and N have equal orders, so it supplements both.
private theorem supplements (w : Witness P) {I : Subgroup P}
    (ci : ∀ G, w.Intermediate G → cdK G = I)
    (gen : ∀ G, w.Intermediate G → cdH G ⊔ w.N = G)
    (em : w.M ⊓ C I = w.HM) (en : w.N ⊓ C I = w.HN) :
    w.N ⊔ C I = ⊤ ∧ w.M ⊔ C I = ⊤ := by
  have n : w.N ⊔ C I = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨G, g, hx⟩ := w.covered x
    have le : G ≤ w.N ⊔ C I := by
      rw [← gen G g, ← ci G g]
      exact sup_le ((hc G).trans le_sup_right) le_sup_left
    exact le hx
  refine ⟨n, ?_⟩
  have hi : w.N.relIndex (C I) = 4 := by
    rw [← relIndex_sup_left, n, relIndex_top_right, w.indexN]
  have h := (card_inf w.M (C I)).trans (card_inf w.N (C I)).symm
  have iso : Nat.card w.HM = Nat.card w.HN := CD.topRule.card_inside w.iso.some
  rw [em, en, iso, hi] at h
  have idx := Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have prod := relIndex_mul_index (show w.M ≤ w.M ⊔ C I from le_sup_left)
  rw [relIndex_sup_left, idx, w.indexM] at prod
  exact index_eq_one.mp (by omega)

private def derivedK : Rule where
  obj G _ _ := ⁅(⊤ : Subgroup G), CD.bottomRule.obj G⁆
  transport := by
    intro G H _ _ _ _ e
    rw [map_commutator, CD.bottomRule.transport e, map_top_of_surjective _ e.surjective]

private theorem derived_eq (G : Subgroup P) : derivedK.inside G = ⁅G, cdK G⁆ := by
  change (⁅(⊤ : Subgroup G), CD.bottomRule.obj G⁆ : Subgroup G).map G.subtype = _
  have t : (⊤ : Subgroup G).map G.subtype = G := by
    apply le_antisymm (map_subtype_le _)
    exact fun x hx => ⟨⟨x, hx⟩, mem_top _, rfl⟩
  rw [map_commutator, t]
  rfl

omit [Finite P] in
private theorem same_comm {T X I : Subgroup P} (h : X ≤ T)
    (gen : ∀ z ∈ T, ∃ x ∈ X, ∃ y ∈ C I, x * y = z) : ⁅T, I⁆ = ⁅X, I⁆ := by
  refine le_antisymm (commutator_le.mpr ?_) (commutator_mono h le_rfl)
  intro z hz i hi
  obtain ⟨x, hx, y, hy, rfl⟩ := gen z hz
  have v := commutator_mem_commutator hx hi
  rw [commutatorElement_def] at v ⊢
  rw [mul_inv_rev, mul_assoc x y i, ← mem_centralizer_iff.mp hy _ hi,
    ← mul_assoc x i y, mul_assoc (x * i) y, ← mul_assoc y, mul_inv_cancel, one_mul]
  exact v

omit [Finite P] in
private theorem supplement_comm {X I : Subgroup P} [X.Normal] (gen : X ⊔ C I = ⊤) :
    ⁅X, I⁆ = ⁅(⊤ : Subgroup P), I⁆ := by
  exact (same_comm le_top fun z hz => mem_sup_of_normal_left.mp (gen.ge hz)).symm

-- Thus [P,I] is the same characteristic subgroup [X,K_X] in both kernels
-- and in each overgroup, contradicting minimality.
private theorem descend (w : Witness P) (c : w.Branch 1 1) {I : Subgroup P}
    (ci : ∀ G, w.Intermediate G → cdK G = I)
    (kn : cdK w.N = I ⊔ w.W) (ik : I ≤ cdK w.M)
    (em : w.M ⊓ C I = w.HM) (idx : w.D.relIndex w.HM = 2)
    (n : w.N ⊔ C I = ⊤) (m : w.M ⊔ C I = ⊤) : False := by
  let J := ⁅(⊤ : Subgroup P), I⁆
  have ne : J ≠ ⊥ := by
    intro eq
    have top := commutator_eq_bot_iff_le_centralizer.mp eq
    have t : w.HM = w.M := em.symm.trans (inf_eq_left.mpr (le_top.trans top))
    rw [t, Witness.D, inf_comm, rel_inf_of_le le_rfl, ← relIndex_sup_right, c.full,
      relIndex_top_right, w.indexN] at idx
    contradiction
  have dn : derivedK.inside w.N = J := by
    rw [derived_eq, kn, commutator_comm]
    have ce : w.W ≤ C w.N := fun _ h => (mem_B.mp h).2.2
    have : w.W.Normal := centerRule.inside_normal w.N
    have e : ⁅I ⊔ w.W, w.N⁆ = ⁅I, w.N⁆ := by
      apply same_comm le_sup_left
      intro z hz
      obtain ⟨x, hx, y, hy, he⟩ := mem_sup_of_normal_right.mp hz
      exact ⟨x, hx, y, ce hy, he⟩
    rw [e, commutator_comm]
    exact supplement_comm n
  have dm : derivedK.inside w.M = J := by
    have sub : J ≤ derivedK.inside w.M := by
      rw [derived_eq]
      exact (supplement_comm m).ge.trans (commutator_mono le_rfl ik)
    exact (eq_of_le_of_card_ge sub ((derivedK.card_inside w.iso.some).trans
      (congrArg (fun X : Subgroup P => Nat.card X) dn)).le).symm
  apply descent w c.minimal derivedK derivedK J ne dm dn
  intro G g
  have : G.Normal := normal_of_index_eq_two (w.index_line g).2
  rw [derived_eq, ci _ g]
  exact supplement_comm (top_unique (n.ge.trans (sup_le_sup_right g.1.le _)))

end L16

open L16 in
/-- [CLOSED-VERIFIED] c4/test1/report.md H2.8 ¶3–4: a line needs independent characters. -/
theorem leaf_L16 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 2) : False := by
  obtain ⟨T, t, _⟩ := w.covered 1
  let I := cdK T
  have ci : ∀ G, w.Intermediate G → cdK G = I := fun G g => common G T g t
  obtain ⟨_, gen⟩ := line_pair w hb common ci
  have mv := moving w c.rank.1 ci gen
  obtain ⟨md, idx, km⟩ := base w c.moving hq c.safe mv
  have g : w.Intermediate (w.HM ⊔ w.N) := by
    rcases w.imageM_cases c.moving with g | g
    · exact g
    rw [Witness.D, inf_comm, rel_inf_of_le (hle w.M), ← Subgroup.relIndex_sup_right, g,
      Subgroup.relIndex_top_right, w.indexN] at idx
    contradiction
  obtain ⟨mg, ik, kn, nk⟩ := line_data w ci gen mv g
  have im := common_le w c.moving md km ik g le_sup_left mg (ci _ g)
  have em := fixed_eq im ((CD.bottomRule.card_inside w.iso.some).trans nk)
  have en := fixed_eq ik nk
  obtain ⟨n, m⟩ := supplements w ci gen em en
  exact descend w c ci kn im em idx n m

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
