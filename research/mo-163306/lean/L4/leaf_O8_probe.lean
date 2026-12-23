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

namespace Escape

set_option linter.unusedSectionVars false
open Subgroup
open scoped commutatorElement

/-! H3.2. The intersection `L` of the largest elementary abelian subgroups
is intrinsic. To bound their order on every line it suffices to bound it on
one line not containing z, then transport the bound by isomorphism. -/

variable {X Y A H : Subgroup P} {x y z : P}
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
    (squareOn A).inside X ≤ Y ↔ ∀ x ∈ A.inside X, x^2 ∈ Y := by
  change (Subgroup.closure {x | ∃ y ∈ A.obj X, y^2 = x}).map X.subtype ≤ Y ↔ _
  rw [map_le_iff_le_comap, closure_le]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    rw [← map_pow]
    exact h (show x^2 ∈ {x | ∃ y ∈ A.obj X, y^2 = x} from ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    change X.subtype (x^2) ∈ Y
    rw [map_pow]
    exact h _ ⟨x,hx,rfl⟩

theorem common_zero (w : Witness P) (hm : IsMinWitness w) (A : Rule)
    (hg : ∀ G, w.Intermediate G → A.inside G = A.inside w.N)
    (inc : A.inside w.M ≤ A.inside w.N ∨ A.inside w.N ≤ A.inside w.M) :
    A.inside w.N = ⊥ := by
  have eq : A.inside w.M = A.inside w.N := by
    rcases inc with h | h
    · exact eq_of_le_of_card_ge h (A.card_inside w.iso.some).ge
    · exact (eq_of_le_of_card_ge h (A.card_inside w.iso.some).le).symm
  exact Classical.byContradiction fun he => descent w hm A A _ he eq rfl hg


end Escape

private theorem rel_ne_zero (X Y : Subgroup P) : X.relIndex Y ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := X.subgroupOf Y)
omit [Finite P] in
private theorem rel_inf_of_le {X Y Z : Subgroup P} (h : Z ≤ Y) :
    (X ⊓ Y).relIndex Z = X.relIndex Z := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_eq_right.mpr h,
    Subgroup.relIndex_eq_one.mpr h, mul_one]

def Witness.Rank (w : Witness P) (i j : ℕ) := w.r = i ∧ w.d = j

namespace L6

omit [Finite P] in
theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by
  have c := (X.subgroupOf Y).card_mul_index
  rw [← Subgroup.card_map_of_injective Y.subtype_injective,
    Subgroup.map_subgroupOf_eq_of_le h] at c
  exact c


end L6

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

private def cost (w : Witness P) (A : Subgroup P) : ℕ := by
  classical
  exact if A ≤ w.N then 1 else 4

private theorem cost_pos (w : Witness P) (A : Subgroup P) : 0 < cost w A := by
  unfold cost
  split <;> decide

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


end L10

namespace L12

private abbrev cent (A : Subgroup P) := Subgroup.centralizer (A : Set P)

omit [Finite P] in
private theorem cent_join {A B C : Subgroup P} (ha : A ≤ cent C) (hb : A ≤ cent B) :
    A ≤ cent (C ⊔ B) :=
  Subgroup.le_centralizer_iff.mpr (sup_le (Subgroup.le_centralizer_iff.mp ha)
    (Subgroup.le_centralizer_iff.mp hb))


end L12


namespace O4


open Subgroup

private theorem powIdx (w : Witness P) (X Y : Subgroup P) :
    ∃ n : ℕ, X.relIndex Y = 2 ^ n :=
  (w.two.to_subgroup Y).index (X.subgroupOf Y)

private theorem twoCoset {A X : Subgroup P} (h : A.relIndex X = 2)
    {x y : P} (hx : x ∈ X) (hy : y ∈ X) (a : x ∉ A) (b : y ∉ A) : x * y⁻¹ ∈ A := by
  obtain ⟨t,_,k⟩ := relIndex_eq_two_iff.mp h
  have l := ((k x hx).resolve_right (fun h => a h.1)).1
  have r := ((k y hy).resolve_right (fun h => b h.1)).1
  simpa [mul_assoc] using A.mul_mem l (A.inv_mem r)


end O4

namespace O4.Small

open Subgroup L10
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {w : Witness P} {A T X Y Z' S : Subgroup P} {m : ℕ}

private theorem reverse (h : Opt X m A T) (k : Opt X m Y Z') (b : Bound X m)
    (le : A ≤ Y) : Z' ≤ T := by
  have p := h.flip.join k.flip b
  rw [inf_eq_left.mpr le] at p
  exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos (p.eq.trans h.flip.eq.symm)).le).ge
private theorem product (A T : Subgroup P) [T.Normal] :
    Nat.card ↥(A ⊔ T) * Nat.card ↥(A ⊓ T) = Nat.card A * Nat.card T := by
  rw [← L6.card_rel (show T ≤ A ⊔ T from le_sup_right), relIndex_sup_right,
    mul_comm (Nat.card T), mul_right_comm, mul_comm (T.relIndex A), card_cut]

private theorem rest (h : Opt X m A T) (a : A ≤ Y) (t : T ≤ Y) : Opt Y m A T :=
  ⟨⟨a,t,h.cent⟩,h.eq⟩

private theorem determine [X.Normal] (l : A ≤ T)
    (i : A ⊓ X = T ⊓ X) (s : A ⊔ X = T ⊔ X) : A = T := by
  have p := product A X
  rw [i,s,product] at p
  exact eq_of_le_of_card_ge l (Nat.eq_of_mul_eq_mul_right Nat.card_pos p).le


end O4.Small

namespace N18

open Subgroup

omit [Finite P] in
private theorem card_inf_index (A B : Subgroup P) :
    Nat.card ↥(A ⊓ B) * A.relIndex B = Nat.card B := by
  rw [← subgroupOf_map_subtype, card_map_of_injective B.subtype_injective]
  exact card_mul_index _

private theorem growth (A B : Subgroup P) :
    Nat.card A * A.relIndex B ≤ Nat.card ↥(A ⊔ B) := by
  have h := card_inf_index A (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_left] at h
  exact (Nat.mul_le_mul_left _ (relIndex_le_of_le_right le_sup_right
    (rel_ne_zero A (A ⊔ B)))).trans_eq h

private theorem card_product (A B : Subgroup P) :
    Nat.card A * Nat.card B ≤ Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by
  calc
    _ = Nat.card A * A.relIndex B * Nat.card ↥(A ⊓ B) := by
      rw [mul_assoc, mul_comm (A.relIndex B), card_inf_index]
    _ ≤ _ := Nat.mul_le_mul_right _ (growth A B)

private theorem weight_product (A B : Subgroup P) :
    CD.weight A * CD.weight B ≤ CD.weight (A ⊔ B) * CD.weight (A ⊓ B) := by
  let CA := centralizer (A : Set P)
  let CB := centralizer (B : Set P)
  have h₁ : CA ⊓ CB ≤ centralizer (↑(A ⊔ B) : Set P) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right))
  have h₂ : CA ⊔ CB ≤ centralizer (↑(A ⊓ B) : Set P) :=
    sup_le (centralizer_le (show (↑(A ⊓ B) : Set P) ⊆ ↑A from fun _ h => h.1))
      (centralizer_le (show (↑(A ⊓ B) : Set P) ⊆ ↑B from fun _ h => h.2))
  have hc := card_product CA CB
  rw [mul_comm (Nat.card ↥(CA ⊔ CB))] at hc
  unfold CD.weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card ↥(A ⊔ B))]
  exact Nat.mul_le_mul (card_product A B) (hc.trans
    (Nat.mul_le_mul (card_le_of_le h₁) (card_le_of_le h₂)))

private theorem greatest_max (G : Type) [Group G] [Finite G] :
    CD.MaximalWeight (CD.greatest G) := by
  obtain ⟨T, ht⟩ := Finite.exists_max (CD.weight (P := G))
  let _ : Nonempty {X : Subgroup G // CD.MaximalWeight X} := ⟨⟨T, ht⟩⟩
  obtain ⟨⟨A, ha⟩, hmax⟩ := Finite.exists_max
    (fun X : {X : Subgroup G // CD.MaximalWeight X} => Nat.card X.val)
  have eq : CD.greatest G = A := by
    unfold CD.greatest
    refine le_antisymm (iSup_le fun B => iSup_le fun hb => ?_)
      (le_iSup_of_le A (le_iSup_of_le ha le_rfl))
    have hle : CD.weight A ≤ CD.weight (A ⊔ B) := by
      have pos : 0 < CD.weight B := Nat.mul_pos Nat.card_pos Nat.card_pos
      exact Nat.le_of_mul_le_mul_right ((weight_product A B).trans
        (Nat.mul_le_mul_left _ (hb (A ⊓ B)))) pos
    have hs : CD.MaximalWeight (A ⊔ B) := fun X => (ha X).trans hle
    have he := eq_of_le_of_card_ge (show A ≤ A ⊔ B from le_sup_left) (hmax ⟨_, hs⟩)
    exact le_sup_right.trans he.ge
  rw [eq]
  exact ha

private theorem cd_pair (X : Subgroup P) :
    ∃ K : Subgroup P, K ≤ X ∧ cdH X ≤ centralizer (K : Set P) ∧
      ∀ A B : Subgroup P, A ≤ X → B ≤ X → A ≤ centralizer (B : Set P) →
        Nat.card A * Nat.card B ≤ Nat.card (cdH X) * Nat.card K ∧
        (Nat.card (cdH X) * Nat.card K ≤ Nat.card A * Nat.card B → A ≤ cdH X) := by
  let H := CD.greatest X
  let C := centralizer (H : Set X)
  let K := C.map X.subtype
  refine ⟨K, map_subtype_le _, le_centralizer_iff.mpr ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg X.subtype (mem_centralizer_iff.mp hy x hx)
  intro A B ha hb hc
  have incl : B.subgroupOf X ≤ centralizer (A.subgroupOf X : Set X) := by
    intro y hy
    exact mem_centralizer_iff.mpr fun x hx =>
      Subtype.ext (mem_centralizer_iff.mp (le_centralizer_iff.mp hc hy) x hx)
  have hw : Nat.card (cdH X) * Nat.card K = CD.weight H := by
    change Nat.card ↥(H.map X.subtype) * Nat.card ↥(C.map X.subtype) = _
    rw [card_map_of_injective X.subtype_injective, card_map_of_injective X.subtype_injective]
    rfl
  have bound : Nat.card A * Nat.card B ≤ CD.weight (A.subgroupOf X) := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe ha).toEquiv,
      ← Nat.card_congr (subgroupOfEquivOfLe hb).toEquiv]
    exact Nat.mul_le_mul_left _ (card_le_of_le incl)
  rw [hw]
  refine ⟨bound.trans (greatest_max X _), fun hcard => ?_⟩
  have hmax : CD.MaximalWeight (A.subgroupOf X) :=
    fun Y => (greatest_max X Y).trans (hcard.trans bound)
  have sub : A.subgroupOf X ≤ CD.greatest X :=
    le_iSup_of_le _ (le_iSup_of_le hmax le_rfl)
  exact (map_subgroupOf_eq_of_le ha).ge.trans (map_mono sub)

private theorem line_moves (w : Witness P) (hd : w.d = 1) {G : Subgroup P}
    (hg : w.Intermediate G) (fixed : w.W ≤ centralizer (G : Set P)) : False := by
  have wg : w.W ≤ B G := by
    intro z hz
    obtain ⟨hn, h2, _⟩ := mem_B.mp hz
    exact mem_B.mpr ⟨hg.1.le hn, h2, fixed hz⟩
  have all_fixed (T : Subgroup P) (ht : w.Intermediate T) :
      w.W ≤ centralizer (T : Set P) := by
    by_cases h : B T ≤ w.N
    · have sub : B T ≤ w.W := by
        intro z hz
        exact mem_B.mpr ⟨h hz, (mem_B.mp hz).2.1, centralizer_le ht.1.le (mem_B.mp hz).2.2⟩
      obtain ⟨e⟩ := w.overIso G T hg.1 hg.2 ht.1 ht.2
      have eq := eq_of_le_of_card_ge sub
        ((card_le_of_le wg).trans (centerRule.card_inside e).le)
      exact fun _ hz => (mem_B.mp (eq.ge hz)).2.2
    · have hi : B T ⊔ w.N ≤ T := sup_le (centerRule.inside_le T) ht.1.le
      have prod := relIndex_mul_relIndex w.N (B T ⊔ w.N) T le_sup_right hi
      rw [(w.index_line ht).1] at prod
      have div : w.N.relIndex (B T ⊔ w.N) ∣ 2 := ⟨_, prod.symm⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp div with he | he
      · exact (h (le_sup_left.trans (relIndex_eq_one.mp he))).elim
      rw [he] at prod
      have le : T ≤ B T ⊔ w.N := relIndex_eq_one.mp (by omega)
      apply le_centralizer_iff.mpr
      apply le.trans
      refine sup_le ?_ (le_centralizer_iff.mp fun _ hz => (mem_B.mp hz).2.2)
      exact fun _ hz => centralizer_le ((centerRule.inside_le w.N).trans ht.1.le)
        (mem_B.mp hz).2.2
  have zero : w.d ≤ 0 := by
    apply w.lineMax_le
    intro T ht
    have le : w.W ≤ w.fixed T := le_inf le_rfl (all_fixed T ht)
    rw [relIndex_eq_one.mpr le]
    decide
  omega

private theorem gain (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    {A T : Subgroup P} (ht : T ≤ w.M) (hc : A ≤ centralizer (T : Set P)) :
    w.N.relIndex T ≤ A.relIndex w.SD := by
  have nz := rel_ne_zero A w.SD
  by_cases tn : T ≤ w.N
  · rw [relIndex_eq_one.mpr tn]
    omega
  have moved : w.N < T ⊔ w.N :=
    ⟨le_sup_right, fun h => tn (le_sup_left.trans h)⟩
  rw [← relIndex_sup_right]
  by_cases plane : T ⊔ w.N = ⊤
  · rw [plane, relIndex_top_right, w.indexN]
    have full : T ⊔ w.D = w.M := by
      apply le_antisymm (sup_le ht inf_le_left)
      intro x hx
      obtain ⟨t, ht', n, hn, rfl⟩ := mem_sup_of_normal_right.mp
        (show x ∈ T ⊔ w.N by rw [plane]; exact mem_top _)
      exact mul_mem (mem_sup_left ht') (mem_sup_right ⟨(w.M.mul_mem_cancel_left (ht ht')).mp hx, hn⟩)
    have incl : A ⊓ w.SD ≤ w.U := by
      intro z hz
      obtain ⟨hD, h2, hZ⟩ := mem_B.mp hz.2
      refine mem_B.mpr ⟨hD.1, h2, ?_⟩
      have le : T ⊔ w.D ≤ centralizer ({z} : Set P) :=
        sup_le (fun x hx => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (hc hz.1) x hx))
          (fun x hx => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp hZ x hx))
      rw [full] at le
      exact mem_centralizer_iff.mpr fun _ hx => mem_centralizer_singleton_iff.mp (le hx)
    have hi := relIndex_le_of_le_left incl (rel_ne_zero _ w.SD)
    rw [rel_inf_of_le le_rfl] at hi
    exact ((Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (rel_ne_zero w.U w.SD)).mp hs).trans hi
  · have hg : w.Intermediate (T ⊔ w.N) := ⟨moved, lt_top_iff_ne_top.mpr plane⟩
    rw [(w.index_line hg).1]
    by_contra! small
    have sa : w.SD ≤ A := relIndex_eq_one.mp (by omega)
    have ws : w.W ≤ w.SD := by
      intro z hz
      exact mem_B.mpr ⟨c.safe hz, (mem_B.mp hz).2.1, centralizer_le
        (show (w.D : Set P) ⊆ w.N from fun _ h => h.2) (mem_B.mp hz).2.2⟩
    apply line_moves w c.rank.2 hg
    exact le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp (ws.trans (sa.trans hc)))
      (le_centralizer_iff.mp fun _ hz => (mem_B.mp hz).2.2))

private abbrev replace (w : Witness P) (A : Subgroup P) := (A ⊓ w.D) ⊔ w.SD

private theorem replace_le (w : Witness P) (A : Subgroup P) : replace w A ≤ w.D :=
  sup_le inf_le_right (centerRule.inside_le _)

private theorem replace_commute (w : Witness P) {A T : Subgroup P}
    (hc : A ≤ centralizer (T : Set P)) :
    replace w A ≤ centralizer (replace w T : Set P) := by
  have cent (X : Subgroup P) (hx : X ≤ w.D) : w.SD ≤ centralizer (X : Set P) :=
    fun _ hz => centralizer_le hx (mem_B.mp hz).2.2
  refine sup_le (le_centralizer_iff.mpr ?_) (cent _ (replace_le w T))
  refine sup_le ?_ (cent _ inf_le_right)
  exact (inf_le_left.trans (le_centralizer_iff.mp hc)).trans
    (centralizer_le (show (↑(A ⊓ w.D) : Set P) ⊆ A from fun _ h => h.1))

private theorem replace_bound (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    {A T : Subgroup P} (ha : A ≤ w.M) (ht : T ≤ w.M)
    (hc : A ≤ centralizer (T : Set P)) :
    Nat.card A * Nat.card T ≤ Nat.card (replace w A) * Nat.card (replace w T) := by
  have loss (X : Subgroup P) (hx : X ≤ w.M) :
      Nat.card ↥(X ⊓ w.D) * w.N.relIndex X = Nat.card X := by
    have hi : w.D.relIndex X = w.N.relIndex X := by
      rw [show w.D = w.N ⊓ w.M from inf_comm _ _, rel_inf_of_le hx]
    rw [inf_comm X w.D, ← hi, card_inf_index]
  have grow (X Y : Subgroup P) (hy : Y ≤ w.M) (hxy : X ≤ centralizer (Y : Set P)) :
      Nat.card ↥(X ⊓ w.D) * w.N.relIndex Y ≤ Nat.card (replace w X) :=
    (Nat.mul_le_mul_left _ (gain w c hs hy (inf_le_left.trans hxy))).trans
      (growth (X ⊓ w.D) w.SD)
  calc
    _ = (Nat.card ↥(A ⊓ w.D) * w.N.relIndex T) *
        (Nat.card ↥(T ⊓ w.D) * w.N.relIndex A) := by
      rw [← loss A ha, ← loss T ht]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (grow A T ht hc) (grow T A ha (le_centralizer_iff.mp hc))

private theorem meet_le (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s) :
    w.HM ⊓ w.D ≤ w.HD := by
  obtain ⟨K, hk, hc, optM⟩ := cd_pair w.M
  obtain ⟨L, hl, hd, optD⟩ := cd_pair w.D
  have h₁ := (optM w.HD L ((CD.topRule.inside_le w.D).trans inf_le_left)
    (hl.trans inf_le_left) hd).1
  have h₂ := replace_bound w c hs (CD.topRule.inside_le w.M) hk hc
  exact le_sup_left.trans ((optD _ _ (replace_le w w.HM) (replace_le w K)
    (replace_commute w hc)).2 (h₁.trans h₂))

end N18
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


end L16

namespace O8

open Subgroup L16
open scoped commutatorElement
set_option maxHeartbeats 900000

variable {w : Witness P} {X Y : Subgroup P}

-- An optimal interval at equal measure with full projection lets us
-- compute [X,K_X] down in the smaller group.
private theorem down (inc : Y ≤ X) (gen : cdH X ⊔ Y = X)
    (k : cdK Y = cdK X ⊔ B Y) [Y.Normal] [X.Normal] :
    derivedK.inside X = derivedK.inside Y := by
  rw [derived_eq, derived_eq, k]
  have a : ⁅X, cdK X⁆ = ⁅Y, cdK X⁆ := by
    apply same_comm inc
    intro x hx
    obtain ⟨y, hy, h, hh, rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ Y ⊔ cdH X by rwa [sup_comm, gen])
    exact ⟨y, hy, h, hc X hh, rfl⟩
  rw [a, commutator_comm, commutator_comm Y]
  have : (B Y).Normal := centerRule.inside_normal _
  symm
  apply same_comm le_sup_left
  intro x hx
  obtain ⟨i, hi, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hx
  exact ⟨i, hi, b, (mem_B.mp hb).2.2, rfl⟩

private theorem bottom (inc : Y ≤ X) (gen : cdH X ⊔ Y = X)
    (m : mass X = mass Y) (idx : Nat.card (cdH Y) * 4 = Nat.card (cdH X))
    (big : 4 ≤ (B X).relIndex (B Y)) :
    cdK Y = cdK X ⊔ B Y ∧ (B X).relIndex (B Y) = 4 := by
  have b : cdK X ⊓ B Y ≤ B X := by
    intro x hx
    obtain ⟨hy, h2, hz⟩ := mem_B.mp hx.2
    refine mem_B.mpr ⟨inc hy, h2, ?_⟩
    have le : cdK X ⊓ B Y ≤ C (cdH X ⊔ Y) :=
      L12.cent_join (inf_le_left.trans (le_centralizer_iff.mp (hc X)))
        (fun _ h => (mem_B.mp h.2).2.2)
    rw [gen] at le
    exact le hx
  have t := relIndex_le_of_le_left b (rel_ne_zero _ (B Y))
  rw [rel_inf_of_le le_rfl] at t
  have low := (Nat.mul_le_mul_left _ t).trans (N18.growth (cdK X) (B Y))
  have le := sup_le (k_mono inc m.le) (bk Y)
  have size : Nat.card (cdK Y) = Nat.card (cdK X) * 4 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := cdH Y))
    rw [mul_comm (Nat.card (cdK X)), ← mul_assoc, idx]
    exact m.symm
  have eq : (B X).relIndex (B Y) = 4 := le_antisymm
    (Nat.le_of_mul_le_mul_left ((low.trans (card_le_of_le le)).trans_eq size) Nat.card_pos) big
  rw [eq, ← size] at low
  exact ⟨(eq_of_le_of_card_ge le low).symm, eq⟩

private theorem sq_down (inc : Y ≤ X) [Y.Normal] (k : cdK Y = cdK X ⊔ B Y)
    (m : mass X = mass Y) :
    (Escape.squareOn CD.bottomRule).inside X = (Escape.squareOn CD.bottomRule).inside Y := by
  refine le_antisymm ((Escape.squareOn_le _).mpr fun x hx =>
    (Escape.squareOn_le _).mp le_rfl x (k_mono inc m.le hx)) ?_
  apply (Escape.squareOn_le _).mpr
  have : (B Y).Normal := centerRule.inside_normal _
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp (k.le hx)
  have co : Commute a b := mem_centralizer_iff.mp (mem_B.mp hb).2.2 _
    (kle Y (k_mono inc m.le ha))
  rw [co.mul_pow, (mem_B.mp hb).2.1, mul_one]
  exact (Escape.squareOn_le CD.bottomRule).mp le_rfl a ha

private structure Data (w : Witness P) : Prop where
  hd : w.HD = w.D
  hm : w.HM = w.M
  hn : w.HN = w.N
  hg : ∀ G, w.Intermediate G → cdH G = G
  kd : cdK w.D = w.SD
  km : cdK w.M = w.U
  kn : cdK w.N = w.W
  kg : ∀ G, w.Intermediate G → cdK G = w.R
  md : mass w.M = mass w.D
  mg : ∀ G, w.Intermediate G → mass G = mass w.D
  uw : w.U ≤ w.SD
  ww : w.W ≤ w.SD
  idx : w.U.relIndex w.SD = 4
  rw' : w.R.relIndex w.W = 2
  cp : C w.D = w.SD

private theorem setup (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (cyclic : w.HN ⊔ w.D = w.N) :
    Data w := by
  obtain ⟨T, t, _⟩ := w.covered 1
  let I := cdK T
  have ci : ∀ G, w.Intermediate G → cdK G = I := fun G g => common G T g t
  obtain ⟨_, gen⟩ := line_pair w hb common ci
  have mv := moving w c.rank.1 ci gen
  have lines := fun {G} (g : w.Intermediate G) => line_data w ci gen mv g
  have md : mass w.M = mass w.D := le_antisymm
    ((N18.replace_bound w c hs (hle w.M) (kle w.M) (hc w.M)).trans
      (pair (N18.replace_le w _) (N18.replace_le w _) (N18.replace_commute w (hc w.M))).1)
    (mass_mono inf_le_left)
  have nd := (mass_iso w.iso.some).symm.trans md
  have size := card_rel (h_mono inf_le_left md.le)
  change w.HD.relIndex w.HM = 4 at hq
  rw [hq] at size
  have iso : Nat.card w.HM = Nat.card w.HN := CD.topRule.card_inside w.iso.some
  have full : w.HM ⊔ w.D = w.M := by
    have low := relIndex_le_of_le_left (N18.meet_le w c hs) (rel_ne_zero _ w.HM)
    rw [inf_comm, rel_inf_of_le le_rfl, hq] at low
    have h := relIndex_mul_relIndex _ _ _ (show w.D ≤ w.HM ⊔ w.D from le_sup_right)
      (sup_le (hle w.M) inf_le_left)
    have idx : w.D.relIndex w.M = 4 := by
      rw [Witness.D, inf_comm, rel_inf_of_le le_rfl, ← relIndex_sup_right, c.full,
        relIndex_top_right, w.indexN]
    rw [idx, relIndex_sup_right] at h
    have le := (Nat.mul_le_mul_right _ low).trans_eq h
    have ne := rel_ne_zero (w.HM ⊔ w.D) w.M
    exact le_antisymm (sup_le (hle _) inf_le_left) (relIndex_eq_one.mp (by omega))
  have big : 4 ≤ w.U.relIndex w.SD := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (rel_ne_zero w.U w.SD)).mp hs
  obtain ⟨km, idx⟩ := bottom inf_le_left full md size big
  have uw : w.U ≤ w.SD := fun _ hu =>
    mem_B.mpr ⟨kle _ (k_mono inf_le_left md.le (bk w.M hu)), (mem_B.mp hu).2.1,
      centralizer_le inf_le_left (mem_B.mp hu).2.2⟩
  have ww : w.W ≤ w.SD := fun _ hw =>
    mem_B.mpr ⟨c.safe hw, (mem_B.mp hw).2.1, centralizer_le inf_le_right (mem_B.mp hw).2.2⟩
  have idxN : w.W.relIndex w.SD = 4 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.W))
    rw [card_rel ww, ← show Nat.card w.U = Nat.card w.W from centerRule.card_inside w.iso.some,
      ← idx, card_rel uw]
  have kn := (bottom inf_le_right cyclic nd (size.trans iso) idxN.ge).1
  have gl (G : Subgroup P) (g : w.Intermediate G) : cdK w.N = cdK G ⊔ w.W := by
    rw [ci _ g]
    exact (lines g).2.2.1
  have dz := Escape.common_zero w c.minimal derivedK
    (fun G g => by
      have : G.Normal := normal_of_index_eq_two (w.index_line g).2
      exact down g.1.le (gen _ g) (gl G g))
    (Or.inl ((down inf_le_left full km).trans (down inf_le_right cyclic kn).symm).le)
  rw [derived_eq] at dz
  have hn : w.HN = w.N := by
    rw [h_eq]
    exact inf_eq_left.mpr (commutator_eq_bot_iff_le_centralizer.mp dz)
  have hm : w.HM = w.M := eq_of_le_of_card_ge (hle _)
    ((Nat.card_congr w.iso.some.toEquiv).trans (congrArg Nat.card hn).symm |>.trans iso.symm).le
  have hg (G : Subgroup P) (g : w.Intermediate G) : cdH G = G := by
    have a : w.N ≤ cdH G := hn.ge.trans (h_mono g.1.le (lines g).1.le)
    exact (sup_eq_left.mpr a).symm.trans (gen _ g)
  have hd : w.HD = w.D := by
    have h := N18.meet_le w c hs
    rw [hm, inf_eq_right.mpr (show w.D ≤ w.M from inf_le_left)] at h
    exact le_antisymm (hle _) h
  let Q := Escape.squareOn CD.bottomRule
  have sq := Escape.common_zero w c.minimal Q (fun G g => sq_down g.1.le (gl _ g) (lines g).1)
    (Or.inl ((sq_down inf_le_left km md).trans (sq_down inf_le_right kn nd).symm).le)
  have el {X : Subgroup P} (h : cdH X = X) (q : Q.inside X = ⊥) : cdK X = B X := by
    have hc' := le_centralizer_iff.mp (hc X)
    rw [h] at hc'
    exact le_antisymm (fun x hx => mem_B.mpr ⟨kle _ hx,
      mem_bot.mp ((Escape.squareOn_le CD.bottomRule).mp q.le x hx), hc' hx⟩) (bk _)
  have kd' := el hd ((sq_down inf_le_right kn nd).symm.trans sq)
  have km' := el hm ((sq_down inf_le_left km md).trans
    ((sq_down inf_le_right kn nd).symm.trans sq))
  have kn' := el hn sq
  have kg (G : Subgroup P) (g : w.Intermediate G) : cdK G = w.R := by
    have eq := el (hg _ g) ((sq_down g.1.le (gl _ g) (lines g).1).trans sq)
    refine le_antisymm (fun x hx => mem_B.mpr ⟨mem_top _, (mem_B.mp (eq.le hx)).2.1,
      mem_centralizer_iff.mpr ?_⟩) ?_
    · intro y _
      obtain ⟨H, h, hy⟩ := w.covered y
      exact mem_centralizer_iff.mp (le_centralizer_iff.mp (hc H)
        ((common G H g h).le hx)) y ((hg H h).ge hy)
    · have rn : w.R ≤ w.N := mv _ (fun _ hw => le_centralizer_iff.mp
        (show w.R ≤ C w.W from fun _ hr => centralizer_le le_top (mem_B.mp hr).2.2) hw)
      exact fun _ hr => eq.ge (mem_B.mpr ⟨g.1.le (rn hr), (mem_B.mp hr).2.1,
        centralizer_le le_top (mem_B.mp hr).2.2⟩)
  have rw' : w.R.relIndex w.W = 2 := by
    obtain ⟨k,h⟩ := O4.powIdx w w.R w.W
    have r := c.rank.1
    rw [Witness.r, h, Nat.log_pow (by decide : 1 < 2)] at r
    rwa [r, pow_one] at h
  have cn : C w.D ≤ w.N := mv _ (le_centralizer_iff.mp
    (centralizer_le (show (w.W : Set P) ⊆ w.D from c.safe)))
  have cp : C w.D = w.SD := by
    have le : w.SD ≤ C w.D := fun _ h => (mem_B.mp h).2.2
    have b := (pair (show w.D ≤ w.N from inf_le_right) cn (le_centralizer_iff.mp le_rfl)).1
    rw [nd, mass, hd, kd'] at b
    exact (eq_of_le_of_card_ge le (Nat.le_of_mul_le_mul_left b Nat.card_pos)).symm
  exact ⟨hd,hm,hn,hg,kd',km',kn',kg,md,fun G g => (lines g).1.trans nd,uw,ww,idx,rw',cp⟩

open L10

private theorem bd (X : Subgroup P) : Bound X (mass X) :=
  fun _ _ h => (pair h.left h.right (le_centralizer_iff.mp h.cent)).1

private theorem opt (X : Subgroup P) : Opt X (mass X) (cdH X) (cdK X) :=
  ⟨⟨hle _, kle _, le_centralizer_iff.mp (hc _)⟩, rfl⟩

private theorem Data.mopt (d : Data w) : Opt w.M (mass w.D) w.M w.U := by
  have p := opt w.M
  rwa [d.hm, d.km, d.md] at p

private theorem Data.nopt (d : Data w) : Opt w.N (mass w.D) w.N w.W := by
  have p := opt w.N
  rwa [d.hn, d.kn, (mass_iso w.iso.some).symm.trans d.md] at p

private theorem Data.dopt (d : Data w) : Opt w.D (mass w.D) w.D w.SD := by
  have p := opt w.D
  rwa [d.hd, d.kd] at p

private theorem Data.mb (d : Data w) : Bound w.M (mass w.D) := d.md ▸ bd w.M

private theorem Data.nb (d : Data w) : Bound w.N (mass w.D) :=
  ((mass_iso w.iso.some).symm.trans d.md) ▸ bd w.N

private theorem Data.rwle (d : Data w) : w.R ≤ w.W := by
  obtain ⟨G,g,_⟩ := w.covered 1
  exact (d.kg _ g).ge.trans ((k_mono g.1.le
    ((d.mg _ g).trans ((mass_iso w.iso.some).symm.trans d.md).symm).le).trans d.kn.le)

private theorem Data.rule (d : Data w) : w.R ≤ w.U := by
  intro x hx
  exact mem_B.mpr ⟨(centerRule.inside_le w.D (d.ww (d.rwle hx))).1,
    (mem_B.mp hx).2.1, centralizer_le le_top (mem_B.mp hx).2.2⟩

private theorem Data.u_idx (d : Data w) : w.R.relIndex w.U = 2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.R))
  rw [card_rel d.rule, ← d.rw', card_rel d.rwle]
  exact centerRule.card_inside w.iso.some

private theorem Data.uw_inf (d : Data w) (c : w.Branch 1 1) : w.U ⊓ w.W = w.R := by
  have ce := L12.cent_join (show w.U ⊓ w.W ≤ C w.M from inf_le_left.trans d.mopt.cent)
    (inf_le_right.trans d.nopt.cent)
  rw [c.full] at ce
  exact le_antisymm (fun x hx => mem_B.mpr ⟨mem_top _, (mem_B.mp hx.1).2.1, ce hx⟩)
    (le_inf d.rule d.rwle)

private theorem Data.sq_central (d : Data w) {u : P} (hu : u ∈ w.U) (g : P) :
    g^2 * u = u * g^2 := by
  by_cases r : u ∈ w.R
  · exact mem_centralizer_iff.mp (mem_B.mp r).2.2 _ (mem_top _)
  have cr : g * u * g⁻¹ ∉ w.R := by
    intro h
    have a := (centerRule.inside_normal (⊤ : Subgroup P)).conj_mem _ h g⁻¹
    exact r (by simpa [mul_assoc] using a)
  have cm : ⁅g,u⁆ ∈ w.R := O4.twoCoset d.u_idx
    ((centerRule.inside_normal w.M).conj_mem _ hu g) hu cr r
  have fixed : g * ⁅g,u⁆ * g⁻¹ = ⁅g,u⁆ :=
    mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp (mem_B.mp cm).2.2 _ (mem_top _))
  have h := (mem_B.mp cm).2.1
  have he : g^2 * u * (g^2)⁻¹ * u⁻¹ = 1 := by
    calc
      _ = (g * ⁅g,u⁆ * g⁻¹) * ⁅g,u⁆ := by rw [commutatorElement_def]; group
      _ = 1 := by rw [fixed, ← pow_two, h]
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

-- The even subgroup of N has precisely UW as its dual.
private theorem cyclic_pair (d : Data w) (c : w.Branch 1 1) :
    ∃ E, w.D < E ∧ E < w.N ∧ Opt w.N (mass w.D) E (w.U ⊔ w.W) := by
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨t, ht, ht2⟩ := w.square_outside c.full
  have odd : f t ^ 2 ≠ 1 := by rwa [← map_pow, ker]
  let E := w.N ⊓ even f
  have low : w.D < E := by
    refine ⟨le_inf inf_le_right (fun x hx => show f x ^ 2 = 1 by
      rw [(ker x).mpr hx.1, one_pow]), fun le => ht2 (le ?_).1⟩
    exact ⟨w.N.pow_mem ht 2, show f (t^2)^2 = 1 by
      rw [map_pow]; exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _⟩
  have high : E < w.N := ⟨inf_le_left, fun le => odd (le ht).2⟩
  have sub : w.U ⊔ w.W ≤ w.N := (sup_le d.uw d.ww).trans
    ((centerRule.inside_le w.D).trans inf_le_right)
  have cen : w.U ⊔ w.W ≤ C E := by
    refine sup_le ?_ (d.nopt.cent.trans (centralizer_le high.le))
    intro u hu
    apply mem_centralizer_iff.mpr
    intro x hx
    rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → b ^ 2 = 1 → b = 1 ∨ b = a ^ 2)
      (f t) (f x) odd hx.2 with a | a
    · exact mem_centralizer_iff.mp (d.mopt.cent hu) _ ((ker x).mp a)
    let L := centralizer ({u} : Set P)
    have l : t^2 ∈ L := mem_centralizer_singleton_iff.mpr (d.sq_central hu t)
    have xm := (ker (x * (t^2)⁻¹)).mp (by rw [map_mul,map_inv,map_pow,a,mul_inv_cancel])
    exact mem_centralizer_singleton_iff.mp ((L.mul_mem_cancel_right (L.inv_mem l)).mp
      (mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (d.mopt.cent hu) _ xm)))
  have pair' : Pair w.N E (w.U ⊔ w.W) := ⟨high.le,sub,cen⟩
  have ind : (even f).relIndex w.N = 2 := by
    refine relIndex_eq_two_iff.mpr ⟨t,ht,fun x _ => ?_⟩
    change Xor (f (x * t) ^ 2 = 1) (f x ^ 2 = 1)
    rw [map_mul]
    exact (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → Xor ((b * a) ^ 2 = 1) (b ^ 2 = 1)) _ _ odd
  have dbl : Nat.card E * 2 = Nat.card w.N := by rw [← ind]; exact card_cut _ _
  have step : w.W < w.U ⊔ w.W := by
    refine ⟨le_sup_right,fun h => ?_⟩
    have j := d.uw_inf c
    rw [inf_eq_left.mpr (le_sup_left.trans h)] at j
    have k := d.u_idx
    rw [j, relIndex_eq_one.mpr le_rfl] at k
    contradiction
  refine ⟨E, low, high, pair', le_antisymm (d.nb pair') ?_⟩
  rw [← d.nopt.eq, ← dbl, mul_assoc]
  exact Nat.mul_le_mul_left _ (twice step)

-- If there is no intermediate M-optimum then in an ascending
-- chain each coordinate can change its projection at most once.
private theorem plane_step (d : Data w) :
    (¬ ∃ A T, w.D < A ∧ A < w.M ∧ Opt w.M (mass w.D) A T) →
    ∀ {A T Y Z : Subgroup P}, Opt w.M (mass w.D) A T → Opt w.M (mass w.D) Y Z →
    A ≤ Y → (A ≤ w.N ↔ Y ≤ w.N) → A ⊔ w.D = Y ⊔ w.D := by
  intro none A T Y Z p q inc eq
  by_cases h : A ≤ w.N
  · rw [sup_eq_right.mpr (le_inf p.left h), sup_eq_right.mpr (le_inf q.left (eq.mp h))]
  have k := p.join (d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)) d.mb
  have lo : w.D < A ⊔ w.D := ⟨le_sup_right, fun e => h (le_sup_left.trans (e.trans inf_le_right))⟩
  have hi : w.M ≤ A ⊔ w.D := by
    by_contra hn
    exact none ⟨_,_,lo,⟨k.left,hn⟩,k⟩
  exact le_antisymm (sup_le_sup_right inc _) ((sup_le q.left inf_le_left).trans hi)

private theorem rank_one (d : Data w) (c : w.Branch 1 1) :
    ∃ A T, w.D < A ∧ A < w.M ∧ Opt w.M (mass w.D) A T := by
  by_contra none
  let m := mass w.D
  let mid (A : Subgroup P) := (A ⊓ w.D) ⊔ w.SD
  have sd : w.SD.Normal := centerRule.inside_normal _
  have cut {A T : Subgroup P} (p : Opt w.M m A T) :
      Opt w.D m (mid A) ((T ⊔ w.SD) ⊓ w.D) := by
    have k := d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)
    have q := (p.flip.join k.flip d.mb).flip.join k.flip d.mb
    exact O4.Small.rest q (sup_le inf_le_right (centerRule.inside_le _)) inf_le_right
  have project {A T Y Z : Subgroup P} {n : ℕ} (s : L10.Chain w.M m A T n Y Z) :
      ∃ k, L10.Chain w.D m (mid A) ((T ⊔ w.SD) ⊓ w.D) k (mid Y) ((Z ⊔ w.SD) ⊓ w.D) ∧
      n ≤ k + stage w Y Z := by
    induction s with
    | start p => exact ⟨0, .start (cut p), Nat.zero_le _⟩
    | @step j A T Y Z s q i e ih =>
      obtain ⟨k, t, lim⟩ := ih
      have inc : mid A ≤ mid Y := sup_le_sup_right (inf_le_inf_right _ i.le) _
      obtain ⟨le, eq⟩ := stage_step i.le e w
      rcases inc.eq_or_lt with h | h
      · have hlt : stage w A T < stage w Y Z := by
          refine lt_of_le_of_ne le ?_
          intro he
          obtain ⟨a, b⟩ := eq he
          have p := s.ends.2
          have hi := plane_step d none p q i.le (by unfold cost at a; split_ifs at a <;> tauto)
          have lo := plane_step d none q.flip p.flip e (by unfold cost at b; split_ifs at b <;> tauto)
          have r := d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)
          have u := p.flip.join r d.mb
          have v := q.flip.join r d.mb
          have eq' := le_antisymm (O4.Small.reverse v u d.mb lo.le)
            (O4.Small.reverse u v d.mb lo.ge)
          apply i.ne
          apply O4.Small.determine i.le _ hi
          apply O4.Small.determine (inf_le_inf_right _ i.le) _ h
          rwa [inf_assoc, inf_assoc, inf_eq_right.mpr d.dopt.right]
        have back := O4.Small.reverse t.ends.2 (cut q) (bd w.D) h.le
        have fw := O4.Small.reverse (cut q) t.ends.2 (bd w.D) h.ge
        rw [← h, le_antisymm back fw]
        exact ⟨k, t, by omega⟩
      · exact ⟨k+1, t.step (cut q) h (O4.Small.reverse t.ends.2 (cut q) (bd _) h.le), by omega⟩
  obtain ⟨E, lo, hi, p⟩ := cyclic_pair d c
  have short {A T : Subgroup P} (q : Opt w.D m A T) : w.SD ≤ A :=
    O4.Small.reverse q.flip d.dopt (bd _) q.right
  have ext {A T Y Z : Subgroup P} {n : ℕ} (s : L10.Chain w.D m A T n Y Z) :
      L10.Chain w.N m w.W w.N (n+3) w.N w.W := by
    have eq : w.U ⊔ w.W < w.SD := by
      have i := card_rel d.uw
      rw [d.idx] at i
      have : w.U.Normal := centerRule.inside_normal _
      have j := O4.Small.product w.W w.U
      rw [sup_comm, inf_comm, d.uw_inf c] at j
      have a := card_rel d.rwle
      rw [d.rw'] at a
      have h : Nat.card (w.U ⊔ w.W : Subgroup P) = Nat.card w.U * 2 := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := w.R))
        rw [j, ← a]; ac_rfl
      exact lt_of_le_of_ne (sup_le d.uw d.ww) (fun e => by
        rw [e] at h
        have : 0 < Nat.card w.U := Nat.card_pos
        omega)
    have l : w.W < A := lt_of_le_of_lt le_sup_right (eq.trans_le (short s.ends.1))
    have r : Y < E := s.ends.2.left.trans_lt lo
    exact (((s.enlarge inf_le_right).pre d.nopt.flip l (s.ends.1.right.trans inf_le_right)).step
      p r (O4.Small.reverse (s.ends.2.enlarge inf_le_right) p d.nb r.le)).step d.nopt hi
        (O4.Small.reverse p d.nopt d.nb hi.le)
  have unbounded (j : ℕ) : ∃ n A T Y Z, L10.Chain w.D m A T n Y Z ∧ j ≤ n := by
    induction j with
    | zero => exact ⟨0,_,_,_,_,.start d.dopt,le_rfl⟩
    | succ j ih =>
      obtain ⟨n,A,T,Y,Z,s,h⟩ := ih
      obtain ⟨k,r,l⟩ := project ((ext s).send w.iso.some.symm)
      have b := stage_le w (send w.iso.some.symm w.N) (send w.iso.some.symm w.W)
      exact ⟨k,_,_,_,_,r,by omega⟩
  obtain ⟨n,_,_,Y,_,s,h⟩ := unbounded (Nat.card P + 1)
  exact (Nat.not_succ_le_self _) (h.trans (s.length.trans Y.card_le_card_group))

end O8
