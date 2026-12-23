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

def El (X : Subgroup P) := ∀ x ∈ X, x ^ 2 = (1 : P)

theorem El.comm (h : El X) (hx : x ∈ X) (hy : y ∈ X) : x * y = y * x := by
  have inv {a : P} (ha : a ∈ X) : a⁻¹ = a :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h _ ha)
  rw [← inv (X.mul_mem hx hy), mul_inv_rev, inv hx, inv hy]

theorem card_index (h : A ≤ X) : A.relIndex X * Nat.card A = Nat.card X := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]
  exact (A.subgroupOf X).index_mul_card

theorem double_card (le : A ≤ X) (hx : x ∈ X) (hne : x ∉ A)
    (hc : ∀ y ∈ X, y ∈ A ∨ y * x ∈ A) : Nat.card X = 2 * Nat.card A := by
  have hi : A.relIndex X = 2 := by
    refine relIndex_eq_two_iff.mpr ⟨x, hx, fun y hy => ?_⟩
    rcases hc y hy with ha | ha
    · exact Or.inr ⟨ha, fun h => hne ((A.mul_mem_cancel_left ha).mp h)⟩
    · exact Or.inl ⟨ha, fun h => hne ((A.mul_mem_cancel_left h).mp ha)⟩
  rw [← card_index le, hi]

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
      inv_mem' := by
        intro a ha
        change a⁻¹ ∈ A ∨ a⁻¹ * x ∈ A
        rcases ha with ha | ha
        · exact Or.inl (A.inv_mem ha)
        · right
          have h := A.inv_mem ha
          rwa [move a ha, mul_inv_rev, inv_eq_of_mul_eq_one_right xx] at h }
  refine ⟨T, ?_, double_card (fun _ h => Or.inl h) (x := x)
    (Or.inr (by rw [xx]; exact A.one_mem)) hn (fun _ h => h), fun _ => Iff.rfl⟩
  intro y hy
  rcases hy with hy | hy
  · exact hA _ hy
  · have h := hA _ hy
    rwa [(show Commute y x from move y hy).mul_pow, hx, mul_one] at h

def Best (X A : Subgroup P) : Prop :=
  A ≤ X ∧ El A ∧ ∀ H : Subgroup P, H ≤ X → El H → Nat.card H ≤ Nat.card A

theorem exists_best (X : Subgroup P) : ∃ A, Best X A := by
  let T := {A : Subgroup P // A ≤ X ∧ El A}
  have : Nonempty T := ⟨⟨⊥, bot_le, by intro y hy; rw [mem_bot.mp hy, one_pow]⟩⟩
  obtain ⟨A, hA⟩ := Finite.exists_max (fun B : T => Nat.card B.val)
  exact ⟨A.val, A.property.1, A.property.2, fun H le el => hA ⟨H, le, el⟩⟩

def L (X : Subgroup P) : Subgroup P := ⨅ A, ⨅ _ : Best X A, A

theorem memL : x ∈ L X ↔ ∀ A, Best X A → x ∈ A := by simp [L]

theorem Lle (X : Subgroup P) : L X ≤ X := by
  obtain ⟨A, h⟩ := exists_best X
  exact fun _ hx => h.1 (memL.mp hx A h)

theorem Lel (X : Subgroup P) : El (L X) := by
  obtain ⟨A, h⟩ := exists_best X
  exact fun _ hx => h.2.1 _ (memL.mp hx A h)

theorem central_L (hx : x ∈ X) (h2 : x ^ 2 = 1)
    (hc : ∀ a ∈ X, a ^ 2 = 1 → a * x = x * a) : x ∈ L X := by
  apply memL.mpr
  intro A ha
  by_contra hn
  obtain ⟨T, ht, sz, m⟩ := extend ha.2.1 h2 (fun a h => hc a (ha.1 h) (ha.2.1 _ h)) hn
  have sub : T ≤ X := by
    intro y hy
    exact ((m y).mp hy).elim (fun h => ha.1 h) (fun h => (X.mul_mem_cancel_right hx).mp (ha.1 h))
  have := ha.2.2 T sub ht
  have : 0 < Nat.card A := Nat.card_pos
  omega

variable {Q : Type} [Group Q] [Finite Q]

theorem el_map (f : P →* Q) (h : El A) : El (A.map f) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [← map_pow, h a ha, map_one]

theorem el_sub (h : El A) : El (A.subgroupOf X) := by
  intro a ha
  exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact h a ha)

theorem top_best (A : Subgroup X) : Best ⊤ A ↔ Best X (A.map X.subtype) := by
  constructor
  · intro h
    refine ⟨map_subtype_le _, el_map _ h.2.1, ?_⟩
    intro H le el
    rw [card_map_of_injective X.subtype_injective, ← Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
    exact h.2.2 _ le_top (el_sub el)
  · intro h
    refine ⟨le_top, ?_, ?_⟩
    · intro a ha
      exact X.subtype_injective (by rw [map_pow, map_one]; exact h.2.1 _ ⟨a, ha, rfl⟩)
    · intro K _ el
      simpa only [card_map_of_injective X.subtype_injective] using
        h.2.2 _ (map_subtype_le K) (el_map X.subtype el)

theorem top_best_iso (e : P ≃* Q) (h : Best ⊤ A) : Best ⊤ (A.map e.toMonoidHom) := by
  refine ⟨le_top, el_map _ h.2.1, ?_⟩
  intro H _ el
  rw [card_map_of_injective e.injective]
  simpa only [card_map_of_injective (f := e.symm.toMonoidHom) e.symm.injective] using
    h.2.2 _ le_top (el_map e.symm.toMonoidHom el)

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

theorem core_eq (X : Subgroup P) : core.inside X = L X := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply memL.mpr
    intro A h
    exact show a ∈ A.subgroupOf X from memL.mp ha _ ((top_best _).mpr (by
      rw [map_subgroupOf_eq_of_le h.1]; exact h))
  · intro hx
    let a : X := ⟨x, Lle X hx⟩
    refine ⟨a, memL.mpr ?_, rfl⟩
    intro A h
    obtain ⟨b, hb, he⟩ := memL.mp hx _ ((top_best A).mp h)
    exact (show b = a from X.subtype_injective he) ▸ hb

theorem Lcard (e : X ≃* Y) : Nat.card (L X) = Nat.card (L Y) := by
  rw [← core_eq, ← core_eq]
  exact core.card_inside e

theorem Lnormal (X : Subgroup P) [X.Normal] : (L X).Normal := by
  rw [← core_eq]
  exact core.inside_normal _

theorem best_iso (e : X ≃* Y) (ha : Best X A) (hb : Best Y H) :
    Nat.card A = Nat.card H := by
  have hx : Best ⊤ (A.subgroupOf X) := (top_best _).mpr (by
    rw [map_subgroupOf_eq_of_le ha.1]; exact ha)
  have hy : Best ⊤ (H.subgroupOf Y) := (top_best _).mpr (by
    rw [map_subgroupOf_eq_of_le hb.1]; exact hb)
  have h := top_best_iso e hx
  have eq := le_antisymm (h.2.2 _ le_top hy.2.1) (hy.2.2 _ le_top h.2.1)
  rw [card_map_of_injective e.injective, Nat.card_congr (subgroupOfEquivOfLe ha.1).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe hb.1).toEquiv] at eq
  exact eq.symm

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
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    rw [← hf x, eq, hf y]
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj ⟨a, ha⟩
  have eq := hf y
  rw [hy] at eq
  exact hne (eq.symm ▸ (e y.val).property)

def CI (G : Type) [Group G] (x : G) : Prop := x ^ 2 = 1 ∧ ∀ y : G, y ^ 2 = 1 → y*x = x*y

theorem CI_map (e : X ≃* Y) (x : X) (h : CI X x) : CI Y (e x) := by
  refine ⟨by rw [← map_pow, h.1, map_one], ?_⟩
  intro b hb
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [← map_mul, ← map_mul, h.2 a (e.injective (by rw [map_pow, hb, map_one]))]

theorem sq_sub {a : X} : a ^ 2 = 1 ↔ (a : P) ^ 2 = 1 := by
  rw [← Subgroup.coe_pow, ← Subgroup.coe_one (H := X), Subtype.coe_inj]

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
    x ∈ w.M ∨ x*u ∈ w.M := by
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  rw [← ka, ← ka, map_mul]
  exact (by decide : ∀ i j : Four, i ≠ 1 → i ^ 2 = 1 → j ^ 2 = 1 → j = 1 ∨ j*i = 1)
    (a u) (a x) (mt (ka _).mp hu) (by rw [← map_pow, hu2, map_one])
    (by rw [← map_pow]; exact (ka _).mpr hx)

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
  have inj : Function.Injective (E ∘ f) := by
    intro a b hab
    have eq := E.injective hab
    have h := hf a
    rw [eq] at h
    rcases h with h | ⟨h, n⟩ <;> rcases hf b with j | ⟨j,m⟩
    · exact Subtype.ext (Subtype.ext (h.symm.trans j))
    · exact (m (h.symm ▸ a.val.property)).elim
    · exact (n (j.symm ▸ b.val.property)).elim
    · exact Subtype.ext (Subtype.ext (mul_right_cancel (h.symm.trans j)))
  intro x xm xp
  let b : S := ⟨⟨x,xm⟩, sq_sub.mpr xp⟩
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj (E b)
  have eq : f a = b := E.injective ha
  have h := hf a
  rw [eq] at h
  rcases h with h | ⟨h, _⟩
  · change x = _ at h
    exact Or.inl (h.symm ▸ a.val.property)
  · change x*z = _ at h
    exact Or.inr (h.symm ▸ w.N.mul_mem a.val.property un)

theorem pair_line (hg : w.Intermediate X) (hx : x ∈ X) (hy : y ∈ X)
    (xn : x ∉ w.N) (yn : y ∉ w.N) : x*y ∈ w.N := by
  obtain ⟨a, ha, h⟩ := relIndex_eq_two_iff.mp (w.index_line hg).1
  have m : x*a ∈ w.N := ((h x hx).resolve_right (fun z => xn z.1)).1
  have k : a⁻¹*y ∈ w.N := by
    have yn' : y⁻¹ ∉ w.N := fun e => yn (inv_mem_iff.mp e)
    simpa using w.N.inv_mem ((h _ (X.inv_mem hy)).resolve_right (fun z => yn' z.1)).1
  simpa using w.N.mul_mem m k

theorem product_D (w : Witness P) (m : x ∉ w.M) (n : y ∉ w.M)
    (mx : x ^ 2 = 1) (my : y ^ 2 = 1) : x*y ∈ w.M :=
  (even_part n my (show x ^ 2 ∈ w.M by rw [mx]; exact w.M.one_mem)).resolve_left m

def Thin (w : Witness P) (X : Subgroup P) : Prop :=
  ∀ A : Subgroup P, A ≤ X → El A → ∀ x ∈ A, x ∉ w.D → ∀ y ∈ A, y ∉ w.D → x*y ∈ w.D

theorem Thin.bound (t : Thin w X) (ha : A ≤ X) (ea : El A) :
    Nat.card A ≤ 2 * Nat.card (A ⊓ w.D : Subgroup P) := by
  by_cases h : A ≤ w.D
  · rw [inf_eq_left.mpr h]; omega
  obtain ⟨x, hx, xn⟩ := SetLike.not_le_iff_exists.mp h
  refine (double_card inf_le_left hx (fun h => xn h.2) ?_).le
  intro y hy
  by_cases yd : y ∈ w.D
  · exact Or.inl ⟨hy, yd⟩
  · exact Or.inr ⟨A.mul_mem hy hx, t _ ha ea _ hy yd _ hx xn⟩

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
  have e : Best w.D (A ⊓ w.D) := by
    refine ⟨inf_le_right, fun _ h' => ha.2.1 _ h'.1, ?_⟩
    intro K hk ek
    exact (h.2.2 K hk ek).trans (by omega)
  exact (memL.mp hx _ e).1

theorem append_best (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a) (h : Best w.D H) :
    ∃ T : Subgroup P, T ≤ X ∧ El T ∧ Nat.card T = 2 * Nat.card H ∧
      ∀ y, y ∈ T ↔ y ∈ H ∨ y*x ∈ H := by
  obtain ⟨T, e, s, m⟩ := extend h.2.1 h2 (fun a ha => hc a (h.1 ha) (h.2.1 _ ha))
    (fun he => hn (h.1 he))
  refine ⟨T, ?_, e, s, m⟩
  intro y hy
  exact ((m y).mp hy).elim (fun k => le (h.1 k)) (fun k => (X.mul_mem_cancel_right hx).mp (le (h.1 k)))

theorem thin_size (t : Thin w X) (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a) (h : Best w.D H)
    (A : Subgroup P) (ha : Best X A) : Nat.card A = 2 * Nat.card H := by
  obtain ⟨T, tl, te, ts, _⟩ := append_best le hx hn h2 hc h
  exact le_antisymm (t.max h ha.1 ha.2.1) (ts.symm.le.trans (ha.2.2 _ tl te))

theorem cutL (le : w.D ≤ X) (hx : x ∈ X) (hn : x ∉ w.D)
    (h2 : x^2 = 1) (hc : ∀ a ∈ w.D, a^2 = 1 → a*x = x*a)
    (sz : ∀ H, Best w.D H → ∀ A, Best X A → Nat.card A = 2 * Nat.card H)
    (hy : y ∈ L X) (yd : y ∈ w.D) : y ∈ L w.D := by
  apply memL.mpr
  intro H h
  obtain ⟨T, tl, te, ts, tm⟩ := append_best le hx hn h2 hc h
  obtain ⟨B, hb⟩ := exists_best X
  have ht : Best X T := ⟨tl, te, fun K kl ke => (hb.2.2 K kl ke).trans_eq
    ((sz H h B hb).trans ts.symm)⟩
  exact ((tm y).mp (memL.mp hy _ ht)).resolve_right (fun h' =>
    hn ((w.D.mul_mem_cancel_left yd).mp (h.1 h')))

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

theorem thinN : Thin w w.N := by
  intro A le el x hx xd y hy yd
  exact ⟨product_D w (fun h => xd ⟨h, le hx⟩) (fun h => yd ⟨h, le hy⟩) (el _ hx) (el _ hy),
    le (A.mul_mem hx hy)⟩

theorem thinM : Thin w w.M := by
  intro A le el x hx xd y hy yd
  have xm := (a.only _ (le hx) (el _ hx)).resolve_left (fun n => xd ⟨le hx,n⟩)
  have ym := (a.only _ (le hy) (el _ hy)).resolve_left (fun n => yd ⟨le hy,n⟩)
  refine ⟨le (A.mul_mem hx hy), ?_⟩
  have h := w.N.mul_mem xm ym
  rwa [← mul_assoc, mul_assoc x z y, ← a.zc y (le hy) (el _ hy), ← mul_assoc, mul_assoc,
    ← sq, a.z2, mul_one] at h

theorem off (hg : w.Intermediate X) (ho : z ∉ X) (hx : x ∈ X) (xn : x ∉ w.N)
    (h2 : x ^ 2 = 1) : x ∉ w.M := by
  intro xm
  exact ho ((X.mul_mem_cancel_left hx).mp (hg.1.le ((a.only _ xm h2).resolve_left xn)))

theorem thinOff (hg : w.Intermediate X) (ho : z ∉ X) : Thin w X := by
  intro A le el
  by_cases h : A ≤ w.N
  · exact a.thinN _ h el
  obtain ⟨v, hv, vn⟩ := SetLike.not_le_iff_exists.mp h
  have out (b : P) (hb : b ∈ A) (bn : b ∉ w.N) := a.off hg ho (le hb) bn (el _ hb)
  have mn (b : P) (hb : b ∈ A) (bd : b ∉ w.D) : b ∉ w.N := by
    intro bn
    exact out _ (A.mul_mem hb hv) (fun h => vn ((w.N.mul_mem_cancel_left bn).mp h))
      (product_D w (fun h => bd ⟨h,bn⟩) (out v hv vn) (el _ hb) (el _ hv))
  intro x hx xd y hy yd
  have xn := mn x hx xd
  have yn := mn y hy yd
  exact ⟨product_D w (out _ hx xn) (out _ hy yn) (el _ hx) (el _ hy),
    pair_line hg (le hx) (le hy) xn yn⟩

theorem sizeN (H : Subgroup P) (h : Best w.D H) (A : Subgroup P) (ha : Best w.N A) :
    Nat.card A = 2 * Nat.card H := thin_size a.thinN inf_le_right a.un a.ud a.u2 a.uD h A ha

theorem sizeM (H : Subgroup P) (h : Best w.D H) (A : Subgroup P) (ha : Best w.M A) :
    Nat.card A = 2 * Nat.card H := thin_size a.thinM inf_le_left a.hz a.zd a.z2 a.zD h A ha

theorem inclN : L w.D ≤ L w.N := by
  obtain ⟨H,h⟩ := exists_best w.D
  exact a.thinN.includeL h (a.sizeN _ h)

theorem inclM : L w.D ≤ L w.M := by
  obtain ⟨H,h⟩ := exists_best w.D
  exact a.thinM.includeL h (a.sizeM _ h)

theorem cutN (hx : x ∈ L w.N) (hd : x ∈ w.D) : x ∈ L w.D :=
  cutL inf_le_right a.un a.ud a.u2 a.uD a.sizeN hx hd

theorem cutM (hx : x ∈ L w.M) (hd : x ∈ w.D) : x ∈ L w.D :=
  cutL inf_le_left a.hz a.zd a.z2 a.zD a.sizeM hx hd

theorem uL : u ∈ L w.N := central_L a.un a.u2 (fun _ h _ => a.uc h)
theorem zL : z ∈ L w.M := central_L a.hz a.z2 a.zc

theorem partsN (hx : x ∈ L w.N) : x ∈ L w.D ∨ x*u ∈ L w.D := by
  have n := Lle _ hx
  rcases even_part a.um a.u2 (show x^2 ∈ w.M by rw [Lel _ _ hx]; exact w.M.one_mem) with m | m
  · exact Or.inl (a.cutN hx ⟨m,n⟩)
  · exact Or.inr (a.cutN ((L _).mul_mem hx a.uL) ⟨m,w.N.mul_mem n a.un⟩)

theorem partsM (hx : x ∈ L w.M) : x ∈ L w.D ∨ x*z ∈ L w.D := by
  have m := Lle _ hx
  rcases a.only x m (Lel _ _ hx) with n | n
  · exact Or.inl (a.cutM hx ⟨m,n⟩)
  · exact Or.inr (a.cutM ((L _).mul_mem hx a.zL) ⟨w.M.mul_mem m a.hz,n⟩)

theorem offLine : ∃ G, w.Intermediate G ∧ z ∉ G := by
  obtain ⟨G,hg,zg⟩ := w.covered z
  obtain ⟨x,_,xn⟩ := SetLike.exists_of_lt hg.2
  obtain ⟨H,hh,xh⟩ := w.covered x
  refine ⟨H,hh, fun zh => xn ?_⟩
  exact (G.mul_mem_cancel_right zg).mp (hg.1.le
    (pair_line hh xh zh (fun h => xn (hg.1.le h)) a.zn))

theorem sizeG (hg : w.Intermediate X) (H : Subgroup P) (h : Best w.D H)
    (A : Subgroup P) (ha : Best X A) : Nat.card A = 2 * Nat.card H := by
  obtain ⟨G,g,o⟩ := a.offLine
  obtain ⟨K,k⟩ := exists_best G
  obtain ⟨e⟩ := w.overIso _ _ hg.1 hg.2 g.1 g.2
  rw [best_iso e ha k]
  exact thin_size (a.thinOff g o) (inf_le_right.trans g.1.le) (g.1.le a.un) a.ud a.u2 a.uD h K k

theorem onL (hg : w.Intermediate X) (hz : z ∈ X) : L X ≤ L w.D := by
  intro b hb
  have bn : b ∈ w.N := by
    obtain ⟨K,k⟩ := exists_best w.N
    obtain ⟨H,h⟩ := exists_best w.D
    have kt : Best X K := ⟨k.1.trans hg.1.le, k.2.1, by
      intro T tl te
      obtain ⟨A,ha⟩ := exists_best X
      exact (ha.2.2 T tl te).trans_eq ((a.sizeG hg H h A ha).trans (a.sizeN H h K k).symm)⟩
    exact k.1 (memL.mp hb _ kt)
  obtain ⟨H,h⟩ := exists_best w.D
  have le : w.D ≤ X := inf_le_right.trans hg.1.le
  obtain ⟨T, tl, te, ts, tm⟩ := append_best le hz a.zd a.z2 a.zD h
  obtain ⟨A,ha⟩ := exists_best X
  have ht : Best X T := ⟨tl,te, fun K kl ke =>
    (ha.2.2 K kl ke).trans_eq ((a.sizeG hg H h A ha).trans ts.symm)⟩
  have bd := h.1 (((tm b).mp (memL.mp hb _ ht)).resolve_right
    (fun h' => a.zn ((w.N.mul_mem_cancel_left bn).mp (h.1 h').2)))
  exact cutL le hz a.zd a.z2 a.zD (a.sizeG hg) hb bd

theorem commonL (hg : w.Intermediate X) : L X = L w.D := by
  obtain ⟨G,g,o⟩ := a.offLine
  obtain ⟨Y,k,zy⟩ := w.covered z
  obtain ⟨H,h⟩ := exists_best w.D
  have inc := (a.thinOff g o).includeL h (a.sizeG g H h)
  by_cases hz : z ∈ X
  · obtain ⟨i⟩ := w.overIso _ _ g.1 g.2 hg.1 hg.2
    exact eq_of_le_of_card_ge (a.onL hg hz) ((card_le_of_le inc).trans_eq (Lcard i))
  · obtain ⟨i⟩ := w.overIso _ _ hg.1 hg.2 k.1 k.2
    exact (eq_of_le_of_card_ge ((a.thinOff hg hz).includeL h (a.sizeG hg H h))
      ((Lcard i).le.trans (card_le_of_le (a.onL k zy)))).symm

end Axis

theorem bracket (hx : x ∈ X) (hy : y ∈ Y) : ⁅x,y⁆ ∈ ⁅X,Y⁆ :=
  commutator_le.mp le_rfl _ hx _ hy

theorem norm_bracket (X : Subgroup P) [X.Normal] (hx : x ∈ X) (y : P) : ⁅y,x⁆ ∈ X :=
  commutator_le_right ⊤ X (bracket (mem_top _) hx)

theorem old (w : Witness P) (x y : P) : ⁅x,y⁆ ∈ w.D := by
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨b, _, kb⟩ := quotient_map w.N w.klein.some
  refine ⟨(ka _).mp ?_, (kb _).mp ?_⟩ <;>
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem split2 (hg : w.Intermediate X) (hx : x ∉ X) (y : P) : y ∈ X ∨ y*x ∈ X := by
  by_cases hy : y ∈ X
  · exact Or.inl hy
  obtain ⟨a,h⟩ := index_eq_two_iff.mp (w.index_line hg).2
  have m : y*a ∈ X := ((h y).resolve_right (fun z => hy z.1)).1
  have k : a⁻¹*x ∈ X := by
    have xn : x⁻¹ ∉ X := fun e => hx (inv_mem_iff.mp e)
    simpa using X.inv_mem ((h _).resolve_right (fun z => xn z.1)).1
  exact Or.inr (by simpa using X.mul_mem m k)

theorem rule_mem (A : Rule) (e : X ≃* Y) (x : X) :
    (e x : P) ∈ A.inside Y ↔ (x : P) ∈ A.inside X := by
  change e x ∈ (A.inside Y).subgroupOf Y ↔ x ∈ (A.inside X).subgroupOf X
  rw [A.inside_subgroupOf, A.inside_subgroupOf, ← A.transport e, mem_map_equiv, e.symm_apply_apply]

theorem Lmem (e : X ≃* Y) (x : X) :
    (e x : P) ∈ L Y ↔ (x : P) ∈ L X := by
  rw [← core_eq, ← core_eq]; exact rule_mem _ _ _

def Fix (x : P) (A : Subgroup P) := ∀ l ∈ A, l*x = x*l

theorem Fix.mul (hx : Fix x A) (hy : Fix y A) : Fix (x*y) A := by
  intro a ha
  rw [← mul_assoc, hx _ ha, mul_assoc, hy _ ha, mul_assoc]

theorem Fix.inv (hx : Fix x A) : Fix x⁻¹ A := by
  intro a ha
  exact (show Commute a x from hx _ ha).inv_right

theorem fix_map (e : X ≃* Y) (x : X) (h : Fix (x : P) (L X)) : Fix (e x : P) (L Y) := by
  intro l hl
  obtain ⟨y, he⟩ := e.surjective ⟨l,Lle _ hl⟩
  have eq : (e y : P) = l := congrArg Y.subtype he
  rw [← eq] at hl ⊢
  have c : y*x = x*y := Subtype.ext (h _ ((Lmem e _).mp hl))
  exact congrArg Y.subtype (by rw [← map_mul, ← map_mul, c] : e y * e x = e x * e y)

def Test (X : Subgroup P) (x : P) :=
  x ^ 2 = 1 ∧ Fix x (L X) ∧ ∀ g ∈ X, ⁅g,x⁆ ∈ L X

theorem test_map (e : X ≃* Y) (x : X) (t : Test X x) : Test Y (e x) := by
  refine ⟨sq_sub.mp (by rw [← map_pow, (sq_sub (a := x)).mpr t.1, map_one]), fix_map e x t.2.1, ?_⟩
  intro g hg
  obtain ⟨b, he⟩ := e.surjective ⟨g,hg⟩
  have h := (Lmem e ⁅b,x⁆).mpr (by
    change X.subtype ⁅b,x⁆ ∈ L X
    rw [map_commutatorElement]; exact t.2.2 _ b.property)
  change Y.subtype (e ⁅b,x⁆) ∈ L Y at h
  rw [map_commutatorElement, map_commutatorElement, he] at h
  exact h

theorem mul_bracket (x y z : P) : ⁅x*y,z⁆ = x*⁅y,z⁆*x⁻¹ * ⁅x,z⁆ := by
  simp only [commutatorElement_def]; group

theorem bracket_mul (x y z : P) : ⁅x,y*z⁆ = ⁅x,y⁆ * (y*⁅x,z⁆*y⁻¹) := by
  simp only [commutatorElement_def]; group

theorem flip_mem (h : ⁅x,y⁆ ∈ A) : ⁅y,x⁆ ∈ A :=
  commutatorElement_inv x y ▸ A.inv_mem h

/-! H3.3–4. The central lifts give square containment. Comparing the
orders of `F X = Φ(X) L(X)` on the kernels avoids choosing a generator
of N/D in the split quotient. Squaring F again gives a common descent. -/

structure Nice (w : Witness P) (x : P) : Prop where
  sq : x ^ 2 ∈ L w.D
  fix : Fix x (L w.D)
  central : ∀ g : P, ⁅g,x⁆ ∈ L w.D

theorem Nice.mul (h : Nice w x) (k : Nice w y) : Nice w (x*y) := by
  have := Lnormal w.D
  let π := QuotientGroup.mk' (L w.D)
  have ker (v : P) : π v = 1 ↔ v ∈ L w.D := QuotientGroup.eq_one_iff _
  refine ⟨?_, h.fix.mul k.fix, ?_⟩
  · have hc : Commute (π x) (π y) := commutatorElement_eq_one_iff_mul_comm.mp (by
      rw [← map_commutatorElement]; exact (ker _).mpr (k.central x))
    rw [← ker, map_pow, map_mul, hc.mul_pow, ← map_pow, ← map_pow,
      (ker _).mpr h.sq, (ker _).mpr k.sq, mul_one]
  · intro g
    rw [bracket_mul]
    exact (L w.D).mul_mem (h.central g) ((Lnormal w.D).conj_mem _ (k.central g) x)

namespace Axis
variable (a : Axis w u z)
include a

theorem znice : Nice w z := by
  refine ⟨by rw [a.z2]; exact (L _).one_mem, fun l hl => a.zD l (Lle _ hl) (Lel _ l hl), ?_⟩
  intro g
  have := Lnormal w.M
  exact a.cutM (norm_bracket _ a.zL _) (old w _ _)

theorem unice : Nice w u := by
  refine ⟨by rw [a.u2]; exact (L _).one_mem, fun l hl => a.uc (Lle _ hl).2, ?_⟩
  intro g
  have := Lnormal w.N
  exact a.cutN (norm_bracket _ a.uL _) (old w _ _)

theorem ztest (hg : w.Intermediate X) : Test X z := by
  unfold Test
  rw [a.commonL hg]
  exact ⟨a.z2,a.znice.fix,fun g _ => a.znice.central g⟩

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
    have bn : (b : P) ∈ w.N := by
      by_contra bn
      exact ho ((X.mul_mem_cancel_left b.property).mp
        (hg.1.le (pair_line k bg zh bn a.zn)))
    exact ⟨⟨b,bg⟩, back k zh _ bn hb,rfl⟩
  obtain ⟨b,hb,bo⟩ := move e (tr k hg e) sub ⟨z,zh⟩ (src k) ho
  exact ⟨b,b.property,fun h => bo (k.1.le h),hb⟩

theorem backTest (hg : w.Intermediate X) (hk : w.Intermediate Y)
    (hy : z ∈ Y) (hb : Test X x) : Test Y x := by
  unfold Test at hb ⊢
  rw [a.commonL hg] at hb
  rw [a.commonL hk]
  refine ⟨hb.1,hb.2.1,?_⟩
  intro g h
  by_cases n : g ∈ w.N
  · exact hb.2.2 _ (hg.1.le n)
  have hgz := hb.2.2 _ (hg.1.le (pair_line hk h hy n a.zn))
  rw [mul_bracket] at hgz
  exact ((L w.D).mul_mem_cancel_left
    ((Lnormal w.D).conj_mem _ (flip_mem (a.znice.central x)) g)).mp hgz

theorem liftTest (hg : w.Intermediate X) (ho : z ∉ X) :
    ∃ b ∈ X, b ∉ w.N ∧ Test X b :=
  a.move_line hg ho Test (fun _ _ e => test_map e) (fun h => a.ztest h)
    (fun h hz _ _ => a.backTest hg h hz)

theorem off_noncomm (hg : w.Intermediate X) (ho : z ∉ X) (hx : x ∈ X)
    (xn : x ∉ w.N) (xp : x ^ 2 = 1) (yn : y ∈ w.N) (ym : y ∉ w.M) (yp : y ^ 2 = 1) :
    x*y ≠ y*x := by
  intro c
  have m := product_D w (a.off hg ho hx xn xp) ym xp yp
  exact a.off hg ho (X.mul_mem hx (hg.1.le yn))
    (fun n => xn ((w.N.mul_mem_cancel_right yn).mp n))
    (by rw [(show Commute x y from c).mul_pow, xp, yp, mul_one]) m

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
  have uh : u ∈ B H := by
    refine mem_B.mpr ⟨k.1.le a.un,a.u2,mem_centralizer_iff.mpr ?_⟩
    intro y yh
    by_cases yn : y ∈ w.N
    · exact a.uc yn
    have t := a.uc (pair_line k yh zh yn a.zn)
    rw [mul_assoc y, c, ← mul_assoc, ← mul_assoc, mul_left_inj] at t
    exact t
  have ug : u ∈ B G := eq.symm ▸ uh
  exact a.off_noncomm g o bg bn bt.1 a.un a.um a.u2
    (mem_centralizer_iff.mp (mem_B.mp ug).2.2 _ bg)

theorem globalTest (hg : w.Intermediate X) (ho : z ∉ X) (t : Test X x) :
    Nice w x := by
  unfold Test at t
  rw [a.commonL hg] at t
  refine ⟨by rw [t.1]; exact (L _).one_mem,t.2.1,?_⟩
  intro y
  rcases split2 hg ho y with hy | hy
  · exact t.2.2 _ hy
  have h := t.2.2 _ hy
  rw [mul_bracket] at h
  exact ((L w.D).mul_mem_cancel_left
    ((Lnormal w.D).conj_mem _ (flip_mem (a.znice.central x)) y)).mp h

theorem niceG (hg : w.Intermediate X) : ∃ x ∈ X, x ∉ w.N ∧ Nice w x := by
  by_cases h : z ∈ X
  · exact ⟨z,h,a.zn,a.znice⟩
  obtain ⟨b,bg,bn,bt⟩ := a.liftTest hg h
  exact ⟨b,bg,bn,a.globalTest hg h bt⟩

theorem niceM (x : P) (hx : x ∈ w.M) :
    ∃ b ∈ w.M, Nice w b ∧ x*b ∈ w.D := by
  by_cases xn : x ∈ w.N
  · exact ⟨1,w.M.one_mem,⟨by simp,by intro l _; simp,by intro g; simp [commutatorElement_def]⟩,
      by rw [mul_one]; exact ⟨hx,xn⟩⟩
  obtain ⟨G,g,xg⟩ := w.covered x
  obtain ⟨b,bg,bn,bt⟩ := a.niceG g
  have n := pair_line g xg bg xn bn
  rcases even_part a.um a.u2 (Lle _ bt.sq).1 with m | m
  · exact ⟨b,m,bt,w.M.mul_mem hx m,n⟩
  · exact ⟨b*u,m,bt.mul a.unice,w.M.mul_mem hx m,by rw [← mul_assoc]; exact w.N.mul_mem n a.un⟩

end Axis

theorem Nice.square (h : Nice w x) (y : P) (hl : L w.D ≤ A) :
    (y*x)^2 ∈ A ↔ y^2 ∈ A := by
  have := Lnormal w.D
  let π := QuotientGroup.mk' (L w.D)
  have c : Commute (π y) (π x) := commutatorElement_eq_one_iff_mul_comm.mp (by
    rw [← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).mpr (h.central y))
  have eq : π ((y*x)^2) = π (y^2) := by
    rw [map_pow,map_mul,c.mul_pow,← map_pow,← map_pow,
      show π (x^2) = 1 from (QuotientGroup.eq_one_iff _).mpr h.sq,mul_one]
  have mem := hl (QuotientGroup.eq.mp eq)
  constructor
  · intro k
    exact (A.mul_mem_cancel_left (A.inv_mem k)).mp mem
  · intro k
    exact inv_mem_iff.mp ((A.mul_mem_cancel_right k).mp mem)

def joinRule (A C : Rule) : Rule where
  obj G _ _ := A.obj G ⊔ C.obj G
  transport := by
    intro G H _ _ _ _ e
    rw [Subgroup.map_sup, A.transport e, C.transport e]

abbrev F (X : Subgroup P) := squareRule.inside X ⊔ L X

theorem F_eq (X : Subgroup P) : (joinRule squareRule core).inside X = F X := by
  unfold F
  rw [← core_eq]
  exact Subgroup.map_sup _ _ _

theorem F_le (X : Subgroup P) : F X ≤ X := sup_le (squareRule.inside_le _) (Lle X)
theorem Fs (hx : x ∈ X) : x^2 ∈ F X := mem_sup_left (square_le.mp le_rfl _ hx)
theorem Fl (hx : x ∈ L X) : x ∈ F X := mem_sup_right hx

theorem Fcard (e : X ≃* Y) : Nat.card (F X) = Nat.card (F Y) := by
  rw [← F_eq, ← F_eq]; exact Rule.card_inside _ e

namespace Axis
variable (a : Axis w u z)
include a

theorem fdn : F w.D ≤ F w.N := by
  refine sup_le (square_le.mpr ?_) (a.inclN.trans le_sup_right)
  exact fun _ hx => Fs hx.2

theorem fdm : F w.D ≤ F w.M := by
  refine sup_le (square_le.mpr ?_) (a.inclM.trans le_sup_right)
  exact fun _ hx => Fs hx.1

theorem sqM : squareRule.inside w.M ≤ F w.D := by
  apply square_le.mpr
  intro x hx
  obtain ⟨b,_,bt,bd⟩ := a.niceM x hx
  exact (bt.square x le_sup_right).mp (Fs bd)

theorem partsFM (hx : x ∈ F w.M) : x ∈ F w.D ∨ x*z ∈ F w.D := by
  have := Lnormal w.M
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_right.mp hx
  rcases a.partsM hc with h | h
  · exact Or.inl ((F _).mul_mem (a.sqM hb) (Fl h))
  · exact Or.inr (by rw [mul_assoc]; exact (F _).mul_mem (a.sqM hb) (Fl h))

theorem partsFN (hx : x ∈ F w.N) : x ∈ F w.D ∨ x*u ∈ F w.D := by
  have msz := double_card a.fdm (Fl a.zL) (fun h => a.zd (F_le _ h)) (fun _ h => a.partsFM h)
  have sz := (Fcard w.iso.some).symm.trans msz
  by_cases d : x ∈ F w.D
  · exact Or.inl d
  let T := F w.D
  have hi : T.relIndex (F w.N) = 2 := Nat.eq_of_mul_eq_mul_right
    (show 0 < Nat.card T from Nat.card_pos) ((card_index a.fdn).trans sz)
  obtain ⟨b,_,k⟩ := relIndex_eq_two_iff.mp hi
  have ub : u⁻¹*b ∈ T := ((k _ ((F _).inv_mem (Fl a.uL))).resolve_right
    (fun h => a.ud (F_le _ (inv_mem_iff.mp h.1)))).1
  have xb : x*b ∈ T := ((k _ hx).resolve_right (fun h => d h.1)).1
  exact Or.inr (by simpa using T.mul_mem xb (T.inv_mem ub))

theorem squareG (hg : w.Intermediate X) : squareRule.inside X ≤ F w.N := by
  apply square_le.mpr
  intro x hx
  by_cases xn : x ∈ w.N
  · exact Fs xn
  obtain ⟨b,bg,bn,bt⟩ := a.niceG hg
  exact (bt.square x (a.inclN.trans le_sup_right)).mp (Fs (pair_line hg hx bg xn bn))

theorem commonF (hg : w.Intermediate X) : F X = F w.N := by
  have le := a.squareG hg
  have l := a.commonL hg
  apply le_antisymm (sup_le le (l.le.trans (a.inclN.trans le_sup_right)))
  have fin : F w.D ≤ F X := by
    refine sup_le (square_le.mpr ?_) (l.ge.trans le_sup_right)
    exact fun _ h => Fs (hg.1.le h.2)
  have sqn : squareRule.inside w.N ≤ F X := square_le.mpr (fun _ h => Fs (hg.1.le h))
  have fu : u ∈ F X := by
    obtain ⟨t,tn,tm⟩ := w.square_outside (by
      by_contra h
      exact leaf_L2 w w.ne h)
    have ft : t^2 ∈ F X := Fs (hg.1.le tn)
    have td := (a.partsFN (Fs tn)).resolve_left (fun h => tm (F_le _ h).1)
    exact ((F X).mul_mem_cancel_left ft).mp (fin td)
  refine sup_le sqn ?_
  intro x hx
  rcases a.partsN hx with h | h
  · exact fin (Fl h)
  · exact ((F X).mul_mem_cancel_right fu).mp (fin (Fl h))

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

abbrev FR := joinRule squareRule core

theorem squareF_le : (squareOn FR).inside X ≤ Y ↔ ∀ x ∈ F X, x^2 ∈ Y := by
  rw [squareOn_le, F_eq]

theorem common_zero (w : Witness P) (hm : IsMinWitness w) (A : Rule)
    (hg : ∀ G, w.Intermediate G → A.inside G = A.inside w.N)
    (inc : A.inside w.M ≤ A.inside w.N ∨ A.inside w.N ≤ A.inside w.M) :
    A.inside w.N = ⊥ := by
  have eq : A.inside w.M = A.inside w.N := by
    rcases inc with h | h
    · exact eq_of_le_of_card_ge h (A.card_inside w.iso.some).ge
    · exact (eq_of_le_of_card_ge h (A.card_inside w.iso.some).le).symm
  exact Classical.byContradiction fun he => descent w hm A A _ he eq rfl hg

theorem Axis.fel (a : Axis w u z) (hm : IsMinWitness w) : El (F w.N) := by
  have he : (squareOn FR).inside w.N = ⊥ := by
    apply common_zero w hm
    · intro G hg
      apply le_antisymm
      · rw [squareF_le, a.commonF hg]; exact squareF_le.mp le_rfl
      · rw [squareF_le, ← a.commonF hg]; exact squareF_le.mp le_rfl
    · right
      refine squareF_le.mpr (fun x hx => ?_)
      rcases a.partsFN hx with h | h
      · exact squareF_le.mp le_rfl _ (a.fdm h)
      · have k := squareF_le.mp (le_refl ((squareOn FR).inside w.M)) _ (a.fdm h)
        rw [(show Commute x u from a.uc (F_le _ hx)).mul_pow, a.u2, mul_one] at k
        exact k
  exact fun x hx => mem_bot.mp (squareF_le.mp he.le _ hx)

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

theorem memJ : x ∈ J X ↔ x ∈ X ∧ Fix x (L X) := by
  rw [← core_eq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.property,?_⟩
    rintro _ ⟨l,hl,rfl⟩
    exact congrArg X.subtype (mem_centralizer_iff.mp hy _ hl)
  · rintro ⟨hx,hc⟩
    refine ⟨⟨x,hx⟩,mem_centralizer_iff.mpr ?_,rfl⟩
    intro l hl
    exact Subtype.ext (hc _ ⟨l,hl,rfl⟩)

theorem delta_eq (X : Subgroup P) : Delta X = ⁅J X,F X⁆ := by
  rw [← F_eq]
  exact map_commutator _ _ _

theorem delta_in (h : x ∈ J X) (k : y ∈ F X) : ⁅x,y⁆ ∈ Delta X := by
  rw [delta_eq]; exact bracket h k

theorem delta_le : Delta X ≤ Y ↔ ∀ x ∈ J X, ∀ y ∈ F X, ⁅x,y⁆ ∈ Y := by
  rw [delta_eq, commutator_le]

namespace Axis
variable (a : Axis w u z)
include a

theorem memJN : x ∈ J w.N ↔ x ∈ w.N ∧ Fix x (L w.D) := by
  rw [memJ]
  refine ⟨fun h => ⟨h.1,fun _ hl => h.2 _ (a.inclN hl)⟩, ?_⟩
  rintro ⟨xn,xc⟩
  refine ⟨xn,?_⟩
  intro l hl
  rcases a.partsN hl with h | h
  · exact xc _ h
  · have c := xc _ h
    rwa [mul_assoc, ← a.uc xn, ← mul_assoc, ← mul_assoc, mul_left_inj] at c

theorem deltaSub (hg : w.Intermediate X) : Delta w.N ≤ Delta X := by
  rw [delta_eq,delta_eq,a.commonF hg]
  refine commutator_mono ?_ le_rfl
  intro x hx
  rw [memJ,a.commonL hg]
  exact ⟨hg.1.le (a.memJN.mp hx).1,(a.memJN.mp hx).2⟩

theorem deltaM (hg : w.Intermediate X) (ho : z ∉ X) (hm : IsMinWitness w) :
    Delta w.M ≤ Delta X := by
  apply delta_le.mpr
  intro x hx y hy
  have xl : Fix x (L w.D) := fun _ hl => (memJ.mp hx).2 _ (a.inclM hl)
  have xz := (memJ.mp hx).2 _ a.zL
  have red (b : P) (hb : b ∈ F w.D) : ⁅x,b⁆ ∈ Delta X := by
    have bf : b ∈ F X := by rw [a.commonF hg]; exact a.fdn hb
    rcases split2 hg ho x with h | h
    · exact delta_in (memJ.mpr ⟨h,by rw [a.commonL hg]; exact xl⟩) bf
    · have k := delta_in (memJ.mpr ⟨h,by rw [a.commonL hg]; exact xl.mul a.znice.fix⟩) bf
      rwa [mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (a.zF hm _ hb).symm,
        mul_one,mul_inv_cancel,one_mul] at k
  rcases a.partsFM hy with h | h
  · exact red _ h
  · have k := red _ h
    rwa [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr xz.symm,
      mul_one,mul_inv_cancel,mul_one] at k

theorem delta_strict (hg : w.Intermediate X) (hm : IsMinWitness w) :
    ¬ Delta X ≤ Delta w.N := by
  intro le
  have common (G : Subgroup P) (k : w.Intermediate G) : Delta G = Delta w.N := by
    obtain ⟨e⟩ := w.overIso _ _ k.1 k.2 hg.1 hg.2
    exact (eq_of_le_of_card_ge (a.deltaSub k)
      ((DR.card_inside e).le.trans (card_le_of_le le))).symm
  obtain ⟨G,g,o⟩ := a.offLine
  have zero := common_zero w hm DR common (Or.inl ((a.deltaM g o hm).trans (common G g).le))
  obtain ⟨H,k,zh⟩ := w.covered z
  have t := delta_in (memJ.mpr ⟨zh,by rw [a.commonL k]; exact a.znice.fix⟩)
    (show u ∈ F H by rw [a.commonF k]; exact Fl a.uL)
  rw [common H k, show Delta w.N = ⊥ from zero, mem_bot] at t
  exact a.uz (commutatorElement_eq_one_iff_mul_comm.mp t)

end Axis

def OneImage (x : P) (A : Subgroup P) :=
  ∀ a ∈ A, ∀ b ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,b⁆ = 1 ∨ ⁅x,a⁆ = ⁅x,b⁆

theorem oneMap (R : Rule) (e : X ≃* Y) (x : X) (h : OneImage (x : P) (R.inside X)) :
    OneImage (e x : P) (R.inside Y) := by
  intro a ha b hb
  obtain ⟨y,he⟩ := e.surjective ⟨a,R.inside_le _ ha⟩
  obtain ⟨t,ke⟩ := e.surjective ⟨b,R.inside_le _ hb⟩
  have ey : (e y : P) = a := congrArg Y.subtype he
  have et : (e t : P) = b := congrArg Y.subtype ke
  rw [← ey] at ha ⊢
  rw [← et] at hb ⊢
  have k := h _ ((rule_mem R e _).mp ha) _ ((rule_mem R e _).mp hb)
  change ⁅X.subtype x,X.subtype y⁆ = 1 ∨ ⁅X.subtype x,X.subtype t⁆ = 1 ∨
      ⁅X.subtype x,X.subtype y⁆ = ⁅X.subtype x,X.subtype t⁆ at k
  let f := Y.subtype.comp e.toMonoidHom
  change ⁅f x,f y⁆ = 1 ∨ ⁅f x,f t⁆ = 1 ∨ ⁅f x,f y⁆ = ⁅f x,f t⁆
  simp only [← map_commutatorElement] at k ⊢
  rcases k with k | k | k
  · left
    rw [X.subtype_injective (k.trans (map_one X.subtype).symm),map_one]
  · right; left
    rw [X.subtype_injective (k.trans (map_one X.subtype).symm),map_one]
  · exact Or.inr (Or.inr (congrArg f (X.subtype_injective k)))

structure Direction (w : Witness P) (u x : P) : Prop where
  out : x ∉ w.N
  inv : x^2 = 1
  nice : Nice w x
  nonzero : ⁅x,u⁆ ≠ 1
  small : ∀ f ∈ F w.N, ⁅x,f⁆ = 1 ∨ ⁅x,f⁆ = ⁅x,u⁆

theorem reduced (h : x * y = y * x) : x * y * x⁻¹ = y := by rw [h,mul_inv_cancel_right]

theorem oneImage_of_two (A : Subgroup P) (r : P)
    (h : ∀ a ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,a⁆ = r) : OneImage x A := by
  intro y hy z hz
  rcases h _ hy with h₁ | h₁
  · exact Or.inl h₁
  rcases h _ hz with h₂ | h₂
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (h₁.trans h₂.symm))

namespace Axis
variable (a : Axis w u z)
include a

theorem zdir (hm : IsMinWitness w) : Direction w u z := by
  refine ⟨a.zn,a.z2,a.znice,mt commutatorElement_eq_one_iff_mul_comm.mp a.uz,?_⟩
  intro f hf
  rcases a.partsFN hf with h | h
  · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (a.zF hm _ h).symm)
  · right
    have eq : f*u*u = f := by rw [mul_assoc, ← sq, a.u2,mul_one]
    have c : (f*u)*⁅z,u⁆ = ⁅z,u⁆*(f*u) :=
      (a.fel hm).comm ((F _).mul_mem hf (Fl a.uL)) (a.fdn (Fl (a.unice.central z)))
    conv_lhs => rw [← eq]
    rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (a.zF hm _ h).symm,
      reduced c,one_mul]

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
      (t : p X b) : p G b := by
    refine ⟨a.backTest hg k gz t.1,?_⟩
    rw [a.commonF k,← a.commonF hg]; exact t.2
  obtain ⟨b,bg,bn,bt,bo⟩ := a.move_line hg h p tr src back
  have nz := mt commutatorElement_eq_one_iff_mul_comm.mp
    (a.off_noncomm hg h bg bn bt.1 a.un a.um a.u2)
  refine ⟨b,bg,bn,bt.1,a.globalTest hg h bt,nz,?_⟩
  rw [a.commonF hg] at bo
  intro f hf
  exact (bo f hf u (Fl a.uL)).imp_right (fun k => k.resolve_left nz)

theorem delta_bound (hg : w.Intermediate X) (hx : x ∈ X) (r : Direction w u x)
    (sub : Delta w.N ≤ A) (rx : ⁅x,u⁆ ∈ A) : Delta X ≤ A := by
  apply delta_le.mpr
  intro y hy f hf
  rw [a.commonF hg] at hf
  rw [memJ, a.commonL hg] at hy
  by_cases n : y ∈ w.N
  · exact sub (delta_in (a.memJN.mpr ⟨n,hy.2⟩) hf)
  have j := a.memJN.mpr ⟨pair_line hg hy.1 hx n r.out,hy.2.mul r.nice.fix⟩
  have k := sub (delta_in j hf)
  have fx := flip_mem (r.nice.central f)
  have c : y*⁅x,f⁆ = ⁅x,f⁆*y := (hy.2 _ fx).symm
  rw [mul_bracket, reduced c] at k
  have k' : ⁅x,f⁆ ∈ A := (r.small _ hf).elim
    (fun e => e.symm ▸ A.one_mem) (fun e => e.symm ▸ rx)
  exact (A.mul_mem_cancel_left k').mp k

theorem notDelta (hg : w.Intermediate X) (hm : IsMinWitness w) (hx : x ∈ X)
    (r : Direction w u x) : ⁅x,u⁆ ∉ Delta w.N :=
  fun h => a.delta_strict hg hm (a.delta_bound hg hx r le_rfl h)

theorem deltaParts (hg : w.Intermediate X) (hm : IsMinWitness w) (hx : x ∈ X)
    (r : Direction w u x) (h : y ∈ Delta X) :
    y ∈ Delta w.N ∨ y*⁅x,u⁆ ∈ Delta w.N := by
  have sub : Delta w.N ≤ F w.N := by
    have : (F w.N).Normal := by rw [← F_eq]; exact Rule.inside_normal _ _
    rw [delta_eq]; exact commutator_le_right _ _
  have rx := a.fdn (Fl (a.unice.central x))
  obtain ⟨T,_,_,m⟩ := extend (A := Delta w.N) (fun _ h => a.fel hm _ (sub h))
    (a.fel hm _ rx) (fun _ hd => (a.fel hm).comm (sub hd) rx) (a.notDelta hg hm hx r)
  have le : Delta w.N ≤ T := fun _ hd => (m _).mpr (Or.inl hd)
  have rt : ⁅x,u⁆ ∈ T := (m _).mpr (Or.inr (by
    rw [← sq,a.fel hm _ rx]; exact (Delta _).one_mem))
  exact (m _).mp (a.delta_bound hg hx r le rt h)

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
  have no : ⁅x,u⁆ ∉ Delta H := by
    intro d
    rcases a.deltaParts k hm yh q d with d | d
    · exact a.notDelta hg hm hx r d
    · rw [eq] at d
      obtain ⟨G,g,zh⟩ := w.covered z
      exact a.notDelta g hm zh (a.zdir hm) d
  constructor
  · intro f hf
    have h := (r.small f (a.fdn hf)).resolve_right (by
      intro e
      have j : x*z ∈ J H := memJ.mpr ⟨bh,by
        rw [a.commonL k]; exact r.nice.fix.mul a.znice.fix⟩
      have d := delta_in j (show f ∈ F H by rw [a.commonF k]; exact a.fdn hf)
      rw [mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (a.zF hm _ hf).symm,
        mul_one,mul_inv_cancel,one_mul,e] at d
      exact no d)
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  · intro e
    exact q.nonzero (mul_left_cancel (eq.trans (e.symm.trans (mul_one _).symm)))

end Axis

theorem br_mul (x y z : P) :
    ⁅x*y,z⁆ = ⁅x,⁅y,z⁆⁆ * (⁅y,z⁆ * ⁅x,z⁆) := by
  rw [mul_bracket,commutatorElement_def x ⁅y,z⁆]; group

theorem action_mul (hx : x ∈ X) (hy : y ∈ X) : ⁅x,y⁆ ∈ F X := by
  have eq : ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y^2)⁻¹ := by
    simp only [commutatorElement_def,sq]; group
  rw [eq]
  exact (F X).mul_mem ((F X).mul_mem (Fs hx) (Fs (X.mul_mem (X.inv_mem hx) hy)))
    ((F X).inv_mem (Fs hy))

def Sym (w : Witness P) (u x : P) : Prop :=
  (∀ n ∈ w.N, ⁅n,x⁆ ∈ L w.D) ∧
  (∀ n ∈ w.N, ∀ m ∈ w.N, ⁅n,⁅m,x⁆⁆ = ⁅m,⁅n,x⁆⁆) ∧
  (∀ n ∈ w.N, n^2 ∈ w.M → ⁅n,⁅n,x⁆⁆ = 1) ∧
  (∀ n ∈ w.N, n^2 ∉ w.M → ⁅n,⁅n,x⁆⁆ = ⁅x,u⁆)

theorem cutF (a : Axis w u z) (h : x ∈ F w.N) (m : x ∈ w.M) : x ∈ F w.D := by
  rcases a.partsFN h with k | k
  · exact k
  · exact (a.um ((w.M.mul_mem_cancel_left m).mp (F_le _ k).1)).elim

theorem symm_dir (a : Axis w u z) (hm : IsMinWitness w) (r : Direction w u x)
    (f : Fix x (F w.D)) : Sym w u x := by
  have fix (y : P) (h : y ∈ F w.D) (m : P) : ⁅y*m,x⁆ = ⁅m,x⁆ := by
    rw [mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (f _ h),mul_one]
    exact reduced ((a.fel hm).comm (a.fdn h) (a.fdn (Fl (r.nice.central m))))
  have diag (n : P) : ⁅n,⁅n,x⁆⁆ = ⁅n^2,x⁆ := by
    rw [sq,br_mul,← sq,Lel _ _ (r.nice.central n),mul_one]
  refine ⟨fun n _ => r.nice.central n,?_,?_,?_⟩
  · intro n hn m hm'
    have h := fix _ (cutF a (action_mul hn hm') (old w n m).1) (m*n)
    rw [show ⁅n,m⁆*(m*n) = n*m by rw [commutatorElement_def]; group,
      br_mul n,br_mul m,(Lel w.D).comm (r.nice.central m) (r.nice.central n),mul_left_inj] at h
    exact h
  · intro n hn he
    rw [diag,commutatorElement_eq_one_iff_mul_comm]
    exact f _ (cutF a (Fs hn) he)
  · intro n hn ho
    have v := (a.partsFN (Fs hn)).resolve_left (fun h => ho (F_le _ h).1)
    have eq := fix _ v u
    rw [mul_assoc, ← sq, a.u2, mul_one] at eq
    rw [diag,eq,← commutatorElement_inv x u]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact Lel _ _ (a.unice.central x))

abbrev C (w : Witness P) (X : Subgroup P) :=
  X ⊓ Subgroup.centralizer (L w.D : Set P)

theorem memC : x ∈ C w X ↔ x ∈ X ∧ Fix x (L w.D) :=
  ⟨fun h => ⟨h.1,mem_centralizer_iff.mp h.2⟩,fun h => ⟨h.1,mem_centralizer_iff.mpr h.2⟩⟩

theorem even_J (a : Axis w u z) (hm : IsMinWitness w) (h : x ∈ J w.N) :
    x^2 ∈ w.M := by
  obtain ⟨n,c⟩ := a.memJN.mp h
  by_contra ho
  have eq := (symm_dir a hm (a.zdir hm) (a.zF hm)).2.2.2 _ n ho
  exact (a.zdir hm).nonzero (eq.symm.trans
    (commutatorElement_eq_one_iff_mul_comm.mpr (c _ (a.znice.central x)).symm))

namespace Axis
variable (a : Axis w u z)
include a

theorem sizeJ (hm : IsMinWitness w) : Nat.card (J w.N) = 2 * Nat.card (C w w.D) := by
  have le : C w w.D ≤ J w.N := by
    intro x hx
    exact a.memJN.mpr ⟨(memC.mp hx).1.2,(memC.mp hx).2⟩
  refine double_card le (a.memJN.mpr ⟨a.un,a.unice.fix⟩) (fun h => a.ud (memC.mp h).1) ?_
  intro x hx
  obtain ⟨n,c⟩ := a.memJN.mp hx
  rcases even_part a.um a.u2 (even_J a hm hx) with m | m
  · exact Or.inl (memC.mpr ⟨⟨m,n⟩,c⟩)
  · exact Or.inr (memC.mpr ⟨⟨m,w.N.mul_mem n a.un⟩,c.mul a.unice.fix⟩)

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
  have hi : (C w w.D).relIndex (C w w.M) = 4 := by
    rw [← eq,← relIndex_inf_mul_relIndex,inf_idem,relIndex_eq_one.mpr le_rfl,mul_one,i]
  exact (card_index (show C w w.D ≤ C w w.M by rw [← eq]; exact inf_le_right)).symm.trans
    (by rw [hi])

theorem memJM : x ∈ J w.M ↔ x ∈ C w w.M ∧ ⁅x,z⁆ = 1 := by
  rw [memJ,memC,commutatorElement_eq_one_iff_mul_comm]
  refine ⟨fun h => ⟨⟨h.1,fun _ hl => h.2 _ (a.inclM hl)⟩,(h.2 _ a.zL).symm⟩,?_⟩
  rintro ⟨⟨xm,xc⟩,cz⟩
  refine ⟨xm,?_⟩
  intro l hl
  rcases a.partsM hl with h | h
  · exact xc _ h
  · have c := xc _ h
    rwa [mul_assoc, ← cz, ← mul_assoc, ← mul_assoc, mul_left_inj] at c

theorem kernel (full : w.M ⊔ w.N = ⊤) (hm : IsMinWitness w) :
    ∃ s ∈ C w w.M, ⁅s,z⁆ ≠ 1 ∧ ∀ x ∈ C w w.M, ⁅x,z⁆ = 1 ∨ ⁅x,z⁆ = ⁅s,z⁆ := by
  have le : J w.M ≤ C w w.M := fun _ h => (a.memJM.mp h).1
  have size : Nat.card (C w w.M) = 2 * Nat.card (J w.M) := by
    have e : Nat.card (J w.M) = Nat.card (J w.N) := Rule.card_inside _ w.iso.some
    rw [a.sizeC full,e,a.sizeJ hm]; ring
  have idx : (J w.M).relIndex (C w w.M) = 2 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((card_index le).trans size)
  obtain ⟨s,hs,h⟩ := relIndex_eq_two_iff.mp idx
  have sn : s ∉ J w.M := by
    intro j
    rcases h 1 (C w w.M).one_mem with k | k
    · exact k.2 (J w.M).one_mem
    · exact k.2 (by simpa using j)
  refine ⟨s,hs,fun e => sn (a.memJM.mpr ⟨hs,e⟩),?_⟩
  intro x hx
  rcases h x hx with k | k
  · have v := (a.memJM.mp k.1).2
    rw [mul_bracket,reduced ((memC.mp hx).2 _ (a.znice.central s)).symm] at v
    right
    exact (inv_eq_of_mul_eq_one_right v).symm.trans
      (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact Lel _ _ (a.znice.central s)))
  · exact Or.inl (a.memJM.mp k.1).2

end Axis

/-! H3.7. The kernel line cannot be generated by rank-one images on
`L N`: otherwise `lines` is a common nontrivial characteristic value. -/

theorem OneImage.map {x : P} (h : OneImage x A) (f : P →* Q) :
    OneImage (f x) (A.map f) := by
  rintro _ ⟨y,hy,rfl⟩ _ ⟨t,ht,rfl⟩
  simp only [← map_commutatorElement]
  rcases h _ hy _ ht with e | e | e
  · exact Or.inl (by rw [e,map_one])
  · exact Or.inr (Or.inl (by rw [e,map_one]))
  · exact Or.inr (Or.inr (by rw [e]))

theorem OneImage.pull (f : P →* Q) (hf : Function.Injective f) (h : OneImage (f x) (A.map f)) :
    OneImage x A := by
  intro y hy t ht
  have u := h _ (mem_map_of_mem f hy) _ (mem_map_of_mem f ht)
  simp only [← map_commutatorElement] at u
  rcases u with e | e | e
  · exact Or.inl (hf (e.trans (map_one f).symm))
  · exact Or.inr (Or.inl (hf (e.trans (map_one f).symm)))
  · exact Or.inr (Or.inr (hf e))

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
    ∀ x ∈ X, OneImage x (L X) → ∀ y ∈ L X, ⁅x,y⁆ ∈ A := by
  rw [← core_eq]
  change (Subgroup.closure {v | ∃ x : X, OneImage x (core.obj X) ∧
    ∃ y ∈ core.obj X, ⁅x,y⁆ = v}).map X.subtype ≤ A ↔ _
  rw [map_le_iff_le_comap, closure_le]
  constructor
  · rintro h x hx o _ ⟨y,hy,rfl⟩
    let b : X := ⟨x,hx⟩
    have u : OneImage b (core.obj X) := OneImage.pull X.subtype X.subtype_injective o
    change ⁅X.subtype b,X.subtype y⁆ ∈ A
    rw [← map_commutatorElement]
    exact h (show ⁅b,y⁆ ∈ {v | ∃ x : X, OneImage x (core.obj X) ∧
      ∃ y ∈ core.obj X, ⁅x,y⁆ = v} from ⟨b,u,y,hy,rfl⟩)
  · rintro h _ ⟨b,u,y,hy,rfl⟩
    change X.subtype ⁅b,y⁆ ∈ A
    rw [map_commutatorElement]
    exact h _ b.property (u.map X.subtype) _ (mem_map_of_mem _ hy)

theorem lines_in (hx : x ∈ X) (o : OneImage x (L X)) (hy : y ∈ L X) :
    ⁅x,y⁆ ∈ lines.inside X := lines_le.mp le_rfl _ hx o _ hy

theorem fix_shift (h : Fix y A) (x : P) (l : P) (hl : l ∈ A) : ⁅x*y,l⁆ = ⁅x,l⁆ := by
  rw [mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (h l hl).symm,
    mul_one,mul_inv_cancel,one_mul]

theorem OneImage.shift (h : OneImage x A) (k : Fix y A) : OneImage (x*y) A := by
  intro l hl t ht
  rw [fix_shift k _ _ hl,fix_shift k _ _ ht]
  exact h _ hl _ ht

theorem OneImage.restrict (h : OneImage x X) (le : A ≤ X) : OneImage x A :=
  fun _ hl _ ht => h _ (le hl) _ (le ht)

theorem action_z (a : Axis w u z) (h : Fix x (L w.D)) (hl : y ∈ L w.M) :
    ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = ⁅x,z⁆ := by
  rcases a.partsM hl with k | k
  · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (h _ k).symm)
  · right
    have eq : y*z*z = y := by rw [mul_assoc,← sq,a.z2,mul_one]
    conv_lhs => rw [← eq]
    rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (h _ k).symm,
      reduced ((Lel w.D).comm k (a.znice.central x)),one_mul]

namespace Axis
variable (a : Axis w u z)
include a

theorem oneN (xn : x ∈ w.N) (h : OneImage x (L w.D)) : OneImage x (L w.N) := by
  have reduce (y : P) (hy : y ∈ L w.N) : ∃ b ∈ L w.D, ⁅x,y⁆ = ⁅x,b⁆ := by
    rcases a.partsN hy with k | k
    · exact ⟨y,k,rfl⟩
    · exact ⟨y*u,k,by rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (a.uc xn),
        mul_one,mul_inv_cancel,mul_one]⟩
  intro y hy b hb
  obtain ⟨l,hl,ey⟩ := reduce y hy
  obtain ⟨m,hk,eb⟩ := reduce b hb
  rw [ey,eb]; exact h l hl m hk

theorem linesG (hg : w.Intermediate X) : lines.inside X = lines.inside w.N := by
  apply le_antisymm
  · rw [lines_le,a.commonL hg]
    intro b bg o l hl
    by_cases n : b ∈ w.N
    · exact lines_in n (a.oneN n o) (a.inclN hl)
    obtain ⟨y,yg,yn,ynice⟩ := a.niceG hg
    have n' := pair_line hg bg yg n yn
    rw [← fix_shift ynice.fix b _ hl]
    exact lines_in n' (a.oneN n' (o.shift ynice.fix)) (a.inclN hl)
  · apply lines_le.mpr
    intro b bn o l hl
    have h (t : P) (ht : t ∈ L w.D) : ⁅b,t⁆ ∈ lines.inside X :=
      lines_in (hg.1.le bn) (by rw [a.commonL hg]; exact o.restrict a.inclN)
        (by rw [a.commonL hg]; exact ht)
    rcases a.partsN hl with k | k
    · exact h l k
    · have eq := h _ k
      rwa [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (a.uc bn),
        mul_one,mul_inv_cancel,mul_one] at eq

theorem line_forbidden (full : w.M ⊔ w.N = ⊤) (hm : IsMinWitness w) :
    ∃ s ∈ C w w.M, ⁅s,z⁆ ≠ 1 ∧ (∀ x ∈ C w w.M, ⁅x,z⁆ = 1 ∨ ⁅x,z⁆ = ⁅s,z⁆) ∧
      ⁅s,z⁆ ∉ lines.inside w.N := by
  obtain ⟨s,hs,sn,sk⟩ := a.kernel full hm
  refine ⟨s,hs,sn,sk,?_⟩
  intro sin
  have le : lines.inside w.M ≤ lines.inside w.N := by
    apply lines_le.mpr
    intro x xm o y hy
    by_cases c : Fix x (L w.D)
    · rcases action_z a c hy with k | k
      · rw [k]; exact (lines.inside _).one_mem
      rw [k]
      exact (sk x (memC.mpr ⟨xm,c⟩)).elim (fun e => e.symm ▸ (lines.inside w.N).one_mem)
        (fun e => e.symm ▸ sin)
    unfold Fix at c
    push Not at c
    obtain ⟨l,hl,ne⟩ := c
    have nz : ⁅x,l⁆ ≠ 1 := fun e => ne (commutatorElement_eq_one_iff_mul_comm.mp e).symm
    rcases (o y hy l (a.inclM hl)).imp_right (fun k => k.resolve_left nz) with e | e
    · rw [e]; exact (lines.inside _).one_mem
    obtain ⟨b,_,bt,bd⟩ := a.niceM _ xm
    rw [e,← fix_shift bt.fix x _ hl]
    exact lines_in bd.2 (a.oneN bd.2 ((o.restrict a.inclM).shift bt.fix)) (a.inclN hl)
  have zero := common_zero w hm lines (fun _ h => a.linesG h) (Or.inl le)
  rw [zero,mem_bot] at sin
  exact sn sin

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
    have c : Fix m (L w.D) := by
      intro l hl
      have k := h l (a.inclN hl)
      rw [tl hl,br hmm (Lle _ hl).1] at k
      exact (commutatorElement_eq_one_iff_mul_comm.mp
        (inj (old w m l).1 w.M.one_mem (k.trans one.symm))).symm
    obtain ⟨b,bm,rfl⟩ := sur (Lle _ hv)
    rw [br hmm bm]
    rcases action_z a c ((lmem bm).mp hv) with k | k
    · exact Or.inl (by rw [k,one])
    · rw [k]
      rcases sk m (memC.mpr ⟨hmm,c⟩) with j | j
      · exact Or.inl (by rw [j,one])
      · exact Or.inr (congrArg ψ j)
  · intro b hb eq
    by_cases m : b ∈ w.M
    · exact forbid ((inj m (Lle _ pL).1 eq) ▸ hb)
    · exact pn (eq.symm.trans (dif_neg m))
  · intro n v _ hv
    have := Lnormal w.N
    exact a.cutN (norm_bracket _ hv n) (old w _ _)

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

theorem vdec (i : ℕ) : f.V (i+1) ⊆ f.V i := by
  induction i with
  | zero =>
    rintro _ ⟨v,h,rfl⟩; exact f.toV v h
  | succ i ih => exact Set.image_mono ih

theorem vsub (h : v ∈ f.V i) : v ∈ L w.N := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (f.vdec i h)

theorem kmono : Monotone f.K := by
  apply monotone_nat_of_le_succ
  intro i n h
  exact ⟨h.1,fun v hv => h.2 v (f.vdec i hv)⟩

theorem subeven (h : f.Even i) (le : j ≤ i) : f.Even j :=
  fun _ k => h _ (f.kmono le k)

theorem base_even : f.Even 0 := by
  intro n h
  exact f.even n h.1 (fun v hv => (commutatorElement_eq_one_iff_mul_comm.mp (h.2 v hv)).symm)

theorem unψ (hx : x ∈ L w.D) (h : f.ψ x = 1) : x = 1 :=
  (f.inj _ hx 1 (h.trans f.one.symm)).elim id id

theorem stepK (hn : n ∈ w.N) (hb : b ∈ w.N) (h : Shift w f.ψ f.T n b) :
    n ∈ f.K (i+1) ↔ b ∈ f.K i := by
  constructor
  · intro k
    refine ⟨hb,?_⟩
    intro v hv
    apply f.unψ (f.output hb (f.vsub hv))
    rw [← h _ (f.vsub hv)]
    exact k.2 _ ⟨v,hv,rfl⟩
  · intro k
    refine ⟨hn,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [h _ (f.vsub hv),k.2 _ hv,f.one]

theorem sk : f.s ∈ f.K 1 := by
  refine ⟨f.sn,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact f.kill _ hv

theorem new_op (h : f.Even i) : ∃ n ∈ f.K (i+1), n ∉ f.K i := by
  induction i with
  | zero =>
    obtain ⟨v,hv,vo⟩ := f.proper
    exact ⟨f.s,f.sk,fun hk => f.ne ((f.act _ hv vo).symm.trans (hk.2 _ hv))⟩
  | succ i ih =>
    obtain ⟨d,k,dk⟩ := ih (f.subeven h (Nat.le_succ i))
    obtain ⟨g,gn,u⟩ := f.up _ k.1 (h _ k)
    exact ⟨g,(f.stepK gn k.1 u).mpr k,fun hk => dk ((f.stepK gn k.1 u).mp hk)⟩

theorem first_odd : ∃ i, f.Even i ∧ ∃ n ∈ f.K (i+1), n^2 ∉ w.M := by
  classical
  have ex : ∃ i, ∃ n ∈ f.K i, n^2 ∉ w.M := by
    by_contra! h
    have strict : StrictMono f.K := by
      apply strictMono_nat_of_lt_succ
      intro i
      obtain ⟨n,k,o⟩ := f.new_op (i := i) (h i)
      exact ⟨f.kmono (Nat.le_succ i),fun le => o (le k)⟩
    obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f.K
    exact ne (strict.injective eq)
  have spec := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he] at spec
    obtain ⟨n,k,o⟩ := spec
    exact (o (f.base_even _ k)).elim
  | succ i =>
    rw [he] at spec
    refine ⟨i,?_,spec⟩
    intro n hn
    exact Classical.byContradiction fun o =>
      Nat.find_min ex (show i < Nat.find ex by rw [he]; omega) ⟨n,hn,o⟩

theorem diag_line (k : n ∈ f.K (i+1)) (h : v ∈ f.V i) :
    ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.coeff i := by
  induction i generalizing n v with
  | zero =>
    exact f.ker _ k.1 (fun y hy => k.2 _ ⟨y,hy,rfl⟩) _ h
  | succ i ih =>
    obtain ⟨d,dn,r⟩ := f.down _ k.1
    obtain ⟨b,hb,rfl⟩ := h
    rw [r _ (f.vsub hb),coeff_succ]
    rcases ih ((f.stepK k.1 dn r).mp k) hb with eq | eq
    · exact Or.inl ((congrArg f.ψ eq).trans f.one)
    · exact Or.inr (congrArg f.ψ eq)

theorem next (k : n ∈ f.K (i+1)) (o : n ∉ f.K i)
    (h : v ∈ f.V i) (c : ⁅n,v⁆ = 1) : v ∈ f.V (i+1) := by
  induction i generalizing n v with
  | zero =>
    by_contra vo
    apply o
    refine ⟨k.1,?_⟩
    intro y hy
    by_cases yo : y ∈ f.V 1
    · exact k.2 _ yo
    have u := k.2 _ (f.coset _ h vo _ hy yo)
    rwa [bracket_mul,c,mul_one,mul_inv_cancel,mul_one] at u
  | succ i ih =>
    obtain ⟨d,dn,r⟩ := f.down _ k.1
    obtain ⟨b,hb,rfl⟩ := h
    rw [r _ (f.vsub hb)] at c
    have eq := f.unψ (f.output dn (f.vsub hb)) c
    exact ⟨b,ih ((f.stepK k.1 dn r).mp k) (fun h => o ((f.stepK k.1 dn r).mpr h)) hb eq,rfl⟩

-- If a whole kernel has at most the binary line p as its image on an
-- exterior vector, one can correct successive lifts by s to fix that vector.
theorem correct (hv : v ∈ L w.N) (vo : v ∉ f.V 1) (gn : n ∈ w.N) (dn : b ∈ w.N)
    (r : Shift w f.ψ f.T n b) (h : ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.p) :
    ∃ g ∈ w.N, Shift w f.ψ f.T g b ∧ ⁅g,v⁆ = 1 := by
  rcases h with h | h
  · exact ⟨n,gn,r,h⟩
  refine ⟨f.s*n,w.N.mul_mem f.sn gn,?_,?_⟩
  · intro y hy
    rw [br_mul,r _ hy,f.sk.2 _ (f.inside (f.output dn hy)),f.kill _ hy,mul_one,one_mul]
  · have h2 := Lel _ _ (f.vsub (i := 1) f.sp)
    rw [br_mul,h,f.sk.2 _ f.sp,f.act _ hv vo,one_mul,← sq,h2]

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
    · have small (y : P) (hy : y ∈ f.V 1) : ⁅m,y⁆ = 1 ∨ ⁅m,y⁆ = f.coeff (i+1) := by
        obtain ⟨l,hl,rfl⟩ := hy
        rw [q _ hl,coeff_succ]
        rcases h l hl with e | e
        · exact Or.inl (by rw [e,f.one])
        · exact Or.inr (congrArg f.ψ e)
      intro y hy
      by_cases yo : y ∈ f.V 1
      · exact small _ yo
      have k := small _ (f.coset _ hv vo _ hy yo)
      rwa [bracket_mul,c,mul_one,mul_inv_cancel,mul_one] at k
    · rw [q _ ht,et,coeff_succ]

theorem no_jump (he : f.Even i) (hv : v ∈ L w.N)
    (h : ∀ n ∈ f.K (i+1), ⁅n,v⁆ = 1 ∨ ⁅n,v⁆ = f.coeff (i+1)) : v ∈ f.V (i+1) := by
  induction i generalizing v with
  | zero =>
    by_contra vo
    have eq := (h _ f.sk).resolve_left (by rw [f.act _ hv vo]; exact f.ne)
    have e := (f.act _ hv vo).symm.trans eq
    obtain ⟨n,k,o,y,hy,ey⟩ := f.realize he hv vo (fun n k => (h n k).imp_right
      (fun a => a.trans e.symm))
    exact f.forbidden _ (lines_in k.1 (oneImage_of_two _ _ o) hy) ((congrArg f.ψ ey).trans e.symm)
  | succ i ih =>
    by_cases m : v ∈ f.V 1
    · obtain ⟨b,hb,rfl⟩ := m
      refine ⟨b,ih (f.subeven he (Nat.le_succ i)) hb ?_,rfl⟩
      intro n k
      obtain ⟨g,gn,r⟩ := f.up _ k.1 (he _ k)
      have a := h _ ((f.stepK gn k.1 r).mpr k)
      rw [r _ hb,coeff_succ _ (i+1)] at a
      rcases a with e | e
      · exact Or.inl (f.unψ (f.output k.1 hb) e)
      · exact (f.inj _ (f.output k.1 hb) _ e).symm
    · have eq := (h _ (f.kmono (by omega : 1 ≤ i+1+1) f.sk)).resolve_left
        (by rw [f.act _ hv m]; exact f.ne)
      have e := (f.act _ hv m).symm.trans eq
      obtain ⟨n,k,o,y,hy,ey⟩ := f.realize he hv m (fun n k => (h n k).imp_right
        (fun a => a.trans e.symm))
      exact (f.forbidden _ (lines_in k.1 (oneImage_of_two _ _ o) hy)
        ((congrArg f.ψ ey).trans e.symm)).elim

theorem level (sym : Sym w u x) (he : f.Even i)
    (prev : ∀ n ∈ f.K i, ⁅n,x⁆ ∈ f.V i) (n : P) (kn : n ∈ f.K (i+1)) :
    ⁅n,x⁆ ∈ f.V i := by
  cases i with
  | zero => exact f.incl (sym.1 _ kn.1)
  | succ j =>
    apply f.no_jump (f.subeven he (Nat.le_succ j)) (f.incl (sym.1 _ kn.1))
    intro y ky
    rw [sym.2.1 _ ky.1 _ kn.1]
    exact f.diag_line kn (prev _ ky)

-- The symmetry and vanishing diagonal force all even commutators into
-- the next flag term, independently of the choice of exterior lift.
theorem lower (sym : Sym w u x) (he : f.Even i) : ∀ n ∈ f.K i, ⁅n,x⁆ ∈ f.V i := by
  induction i with
  | zero =>
    intro n k
    exact f.incl (sym.1 _ k.1)
  | succ i ih =>
    have e := f.subeven he (Nat.le_succ i)
    have red := f.level sym e (ih e)
    intro n kn
    by_cases old : n ∈ f.K i
    · obtain ⟨m,k,o⟩ := f.new_op e
      apply f.next k o (red _ kn)
      rw [sym.2.1 _ k.1 _ kn.1]
      exact old.2 _ (red _ k)
    · exact f.next kn old (red _ kn) (sym.2.2.1 _ kn.1 (he _ kn))

theorem odd (sym : Sym w u x) (r : Direction w u x) (he : f.Even i)
    (k : n ∈ f.K (i+1)) (o : n^2 ∉ w.M) : ⁅x,u⁆ = f.coeff i := by
  have d := f.diag_line k (f.level sym he (f.lower sym he) _ k)
  rw [sym.2.2.2 _ k.1 o] at d
  exact d.resolve_left r.nonzero

theorem contradiction (f : Frame w) (a : Axis w u z) (hm : IsMinWitness w) : False := by
  obtain ⟨i,he,n,k,o⟩ := f.first_odd
  obtain ⟨G,hg,ho⟩ := a.offLine
  obtain ⟨b,hb,r⟩ := a.directions hg hm
  obtain ⟨fix,ne⟩ := a.offF hg ho hm hb r
  have d := f.odd (symm_dir a hm r fix) r he k o
  have t := f.odd (symm_dir a hm (a.zdir hm) (a.zF hm)) (a.zdir hm) he k o
  exact ne (d.trans t.symm)

end Frame
end Escape

/-- [CLOSED-VERIFIED] cosci/c4/test3/report.md H3.2–H3.8, escaping W. -/
theorem leaf_L3 (w : Witness P) (hmin : IsMinWitness w) (h : w.M ⊔ w.N = ⊤)
    (escape : ¬ w.W ≤ w.D) : False := by
  obtain ⟨u,z,a⟩ := Escape.axes escape
  obtain ⟨f⟩ := a.frame hmin h
  exact f.contradiction a hmin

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

namespace L6

-- No exponent restriction is needed: use the subgroup generated by all
-- abelian subgroups whose order reaches a fixed threshold.
def abelian (A : Subgroup P) : Prop := A ≤ Subgroup.centralizer (A : Set P)

omit [Finite P] in
theorem abelian_map {Q : Type} [Group Q] (f : P →* Q) {A : Subgroup P}
    (ha : abelian A) : abelian (A.map f) := by
  rintro _ ⟨x, hx, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp (ha hx) y hy]

def generated (n : ℕ) (G : Type) [Group G] : Subgroup G :=
  ⨆ A : Subgroup G, ⨆ _ : abelian A ∧ n ≤ Nat.card A, A

omit [Finite P] in
theorem generated_map {Q : Type} [Group Q] (n : ℕ) (e : P ≃* Q) :
    (generated n P).map e.toMonoidHom ≤ generated n Q := by
  unfold generated
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro A
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro ha
  have hm : abelian (A.map e.toMonoidHom) ∧ n ≤ Nat.card (A.map e.toMonoidHom) :=
    ⟨abelian_map _ ha.1, by rw [Subgroup.card_map_of_injective e.injective]; exact ha.2⟩
  exact le_iSup_of_le _ (le_iSup_of_le hm le_rfl)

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
    have hc : n ≤ Nat.card (A.subgroupOf X) := by
      rw [← Subgroup.card_map_of_injective X.subtype_injective,
        Subgroup.map_subgroupOf_eq_of_le hAX]
      exact hn
    have hh := h (A.subgroupOf X)
    rw [Subgroup.map_iSup, iSup_le_iff] at hh
    simpa only [Subgroup.map_subgroupOf_eq_of_le hAX] using hh ⟨ha', hc⟩
  · intro h A
    rw [Subgroup.map_iSup, iSup_le_iff]
    intro ha
    exact h _ (Subgroup.map_subtype_le A) (abelian_map _ ha.1)
      (by rw [Subgroup.card_map_of_injective X.subtype_injective]; exact ha.2)

omit [Finite P] in
theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by
  have c := (X.subgroupOf Y).card_mul_index
  rw [← Subgroup.card_map_of_injective Y.subtype_injective,
    Subgroup.map_subgroupOf_eq_of_le h] at c
  exact c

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
  have ab : abelian (C ⊔ w.W) := by
    apply sup_le
    · apply Subgroup.le_centralizer_iff.mpr
      exact sup_le (ca.trans (ha.trans (Subgroup.centralizer_le ca)))
        (wc.trans (Subgroup.centralizer_le cn))
    · exact wc.trans (Subgroup.centralizer_le (sup_le cn wn))
  have hle := (bound _ (sup_le cn wn) ab).trans hn
  rw [← card_rel (show C ≤ C ⊔ w.W from le_sup_left), ← card_rel ca] at hle
  have ci : C.relIndex (C ⊔ w.W) ≤ C.relIndex A :=
    Nat.le_of_mul_le_mul_left hle Nat.card_pos
  have eq : C.relIndex A = w.N.relIndex A := rel_inf_of_le le_rfl
  rw [eq] at ci
  exact (Subgroup.relIndex_le_of_le_left ca (rel_ne_zero _ _)).trans
    ((Subgroup.relIndex_le_of_le_right le_sup_right (rel_ne_zero _ _)).trans ci)

theorem fixed_le (w : Witness P) {A G : Subgroup P} (ha : abelian A)
    (h : G ≤ A ⊔ w.N) : (w.fixed G).relIndex w.W ≤ A.relIndex w.W := by
  have incl : A ⊓ w.W ≤ w.fixed G := by
    intro z hz
    have c : A ⊔ w.N ≤ Subgroup.centralizer ({z} : Set P) := by
      apply sup_le
      · intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp (ha hz.1) x hx)
      · intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp (mem_B.mp hz.2).2.2 x hx)
    exact ⟨hz.2, Subgroup.mem_centralizer_iff.mpr fun _ hx =>
      Subgroup.mem_centralizer_singleton_iff.mp (c (h hx))⟩
  have hi := Subgroup.relIndex_le_of_le_left incl (rel_ne_zero _ w.W)
  rwa [rel_inf_of_le le_rfl] at hi

theorem high_line (w : Witness P) (hd : 2 ≤ w.d) :
    ∃ G, w.Intermediate G ∧ 2 < (w.fixed G).relIndex w.W := by
  by_contra! low
  have h : w.d ≤ 1 := by
    apply w.lineMax_le
    intro G hg
    exact (Nat.log_mono_right (low G hg)).trans (by decide)
  omega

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
  have le : (rule n).inside w.N ≤ (rule n).inside G := by
    apply inside_le.mpr
    intro A an ha hn
    exact inside_le.mp le_rfl A (an.trans hg.1.le) ha hn
  obtain ⟨e⟩ := w.overIso G H hg.1 hg.2 hh.1 hh.2
  exact (Subgroup.eq_of_le_of_card_ge le
    (((rule n).card_inside e).le.trans (Subgroup.card_le_of_le incl))).symm

theorem no_plane (w : Witness P) (hr : 3 ≤ w.r) {n : ℕ}
    (bound : ∀ B : Subgroup P, B ≤ w.N → abelian B → Nat.card B ≤ n)
    {A : Subgroup P} (ha : abelian A) (hn : n ≤ Nat.card A) (plane : A ⊔ w.N = ⊤) :
    False := by
  have cent : w.fixed ⊤ ≤ w.R := by
    intro z hz
    exact mem_B.mpr ⟨Subgroup.mem_top _, (mem_B.mp hz.1).2.1, hz.2⟩
  have cost : w.N.relIndex A = 4 := by
    rw [← Subgroup.relIndex_sup_right, plane, Subgroup.relIndex_top_right, w.indexN]
  have hi := (Subgroup.relIndex_le_of_le_left cent (rel_ne_zero _ w.W)).trans
    ((fixed_le w ha plane.ge).trans (replacement w bound ha hn))
  rw [cost] at hi
  have h : w.r ≤ 2 := (Nat.log_mono_right hi).trans (by decide)
  omega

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
  have incl : (L6.rule n).inside w.M ≤ J := by
    apply L6.inside_le.mpr
    intro A _ ha hn
    by_cases an : A ≤ w.N
    · exact L6.inside_le.mp le_rfl A an ha hn
    have line : w.Intermediate (A ⊔ w.N) :=
      ⟨⟨le_sup_right, fun le => an (le_sup_left.trans le)⟩,
        lt_top_iff_ne_top.mpr (L6.no_plane w large.2 bound ha hn)⟩
    exact L6.inside_le.mp (lines _ line).le A le_sup_left ha hn
  have eq := Subgroup.eq_of_le_of_card_ge incl ((L6.rule n).card_inside w.iso.some).ge
  exact descent w hmin (L6.rule n) (L6.rule n) J nt eq rfl lines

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

private theorem intoK {X A : Subgroup P} (a : A ≤ X) (h : comm (cdH X) A) :
    A ≤ cdK X := by
  intro z hz
  refine ⟨⟨z, a hz⟩, mem_centralizer_iff.mpr ?_, rfl⟩
  intro u hu
  exact Subtype.ext (mem_centralizer_iff.mp (h hz) u ⟨u, hu, rfl⟩)

private theorem centerK (X : Subgroup P) : B X ≤ cdK X := by
  apply intoK (centerRule.inside_le X)
  exact fun _ h => centralizer_le (CD.topRule.inside_le X) (mem_B.mp h).2.2

private theorem stationary_eq (w : Witness P) (h : w.HM ≤ w.D) :
    w.HM = w.HN ∧ cdK w.M = cdK w.N := by
  have e := CD.topRule.card_inside w.iso.some
  have f := CD.bottomRule.card_inside w.iso.some
  have hn : w.HM ≤ w.N := h.trans inf_le_right
  have kn := (val_pair _).trans hn
  have l := (pair hn kn (kcomm _)).2 (by unfold val; exact (congrArg₂ (· * ·) e f).ge)
  have eq : w.HM = w.HN := eq_of_le_of_card_ge l.1 e.ge
  exact ⟨eq, eq_of_le_of_card_ge (intoK kn (by change comm w.HN _; rw [← eq]; exact kcomm _)) f.ge⟩

private theorem line_gen (w : Witness P) {G A : Subgroup P} (hg : w.Intermediate G)
    (a : A ≤ G) (out : ¬ A ≤ w.N) : A ⊔ w.N = G := by
  have le := sup_le a hg.1.le
  have e := relIndex_mul_relIndex w.N (A ⊔ w.N) G le_sup_right le
  rw [(w.index_line hg).1] at e
  have ne : w.N.relIndex (A ⊔ w.N) ≠ 1 :=
    fun h => out (le_sup_left.trans (relIndex_eq_one.mp h))
  have ht := (Nat.dvd_prime Nat.prime_two).mp (show w.N.relIndex (A ⊔ w.N) ∣ 2 from
    ⟨_, e.symm⟩)
  rw [ht.resolve_left ne] at e
  exact le_antisymm le (relIndex_eq_one.mp (by omega))

-- An extra central involution on one line forces equality of the square
-- subgroups on every line, which is incompatible with the cyclic quotient.
private theorem no_extra (w : Witness P) (c : w.Safe) {G : Subgroup P}
    (hg : w.Intermediate G) : B G ≤ w.N := by
  by_contra ex
  have sg := w.squares_of_extra_center hg ex
  have sm : squareRule.inside w.M ≤ squareRule.inside w.N := by
    apply square_le.mpr
    intro x _
    obtain ⟨H, hh, hx⟩ := w.covered x
    have sub : squareRule.inside w.N ≤ squareRule.inside H :=
      square_le.mpr fun y hy => square_le.mp le_rfl y (hh.1.le hy)
    have e := (w.overIso H G hh.1 hh.2 hg.1 hg.2).some
    have eq := eq_of_le_of_card_ge sub
      ((squareRule.card_inside e).le.trans (card_le_of_le sg))
    exact eq.ge (square_le.mp le_rfl x hx)
  have e := eq_of_le_of_card_ge sm (squareRule.card_inside w.iso.some).ge
  obtain ⟨x, hx, h⟩ := w.square_outside c.full
  exact h (square_le.mp (e.ge.trans (squareRule.inside_le _)) x hx)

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
  have r0 : w.W ≤ w.R := by
    intro z hz
    refine mem_B.mpr ⟨mem_top _, (mem_B.mp hz).2.1, mem_centralizer_iff.mpr ?_⟩
    intro x _
    obtain ⟨H, hh, hx⟩ := w.covered x
    exact mem_centralizer_iff.mp (mem_B.mp ((all H hh).ge hz)).2.2 x hx
  unfold Witness.r at hr
  rw [relIndex_eq_one.mpr r0] at hr
  exact (by decide : ¬ 1 ≤ Nat.log 2 1) hr

private theorem fixed_only (w : Witness P) (c : w.Safe) (hr : 1 ≤ w.r)
    {G A : Subgroup P} (hg : w.Intermediate G) (a : A ≤ G) (h : comm A w.W) :
    A ≤ w.N := by
  by_contra out
  apply moves w c hr hg
  rw [← line_gen w hg a out]
  apply le_centralizer_iff.mpr
  exact sup_le (le_centralizer_iff.mp h) (le_centralizer_iff.mp
    (show comm w.N w.W from fun _ hz => (mem_B.mp hz).2.2))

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
  have lower : val G ≤ Nat.card (repl w (cdH G)) * Nat.card (repl w (cdK G)) := by
    have hk := gain (CD.topRule.inside_le G) (kcomm G)
    have hh := gain (CD.bottomRule.inside_le G) (le_centralizer_iff.mp (kcomm G))
    have cards (A : Subgroup P) : Nat.card A = Nat.card (w.N ⊓ A : Subgroup P) * w.N.relIndex A :=
      by rw [← inf_relIndex_right, card_idx inf_le_right]
    unfold val
    rw [cards (cdH G), cards (cdK G), ← card_idx (show w.N ⊓ cdH G ≤ repl w (cdH G) from le_sup_left),
      ← card_idx (show w.N ⊓ cdK G ≤ repl w (cdK G) from le_sup_left), mul_mul_mul_comm,
      mul_mul_mul_comm (Nat.card ↥(w.N ⊓ cdH G : Subgroup P)) _ (Nat.card ↥(w.N ⊓ cdK G : Subgroup P))
        ((w.N ⊓ cdK G).relIndex (repl w (cdK G)))]
    exact Nat.mul_le_mul_left _ (by rw [mul_comm]; exact Nat.mul_le_mul hh hk)
  have hn := (CD.topRule.inside_le w.N).trans hg.1.le
  have kn := (CD.bottomRule.inside_le w.N).trans hg.1.le
  have best := pair hn kn (kcomm w.N)
  have eq : val G = val w.N := le_antisymm (lower.trans hv.1) best.1
  have l := (best.2 eq.le).1
  have sub := (hv.2 (eq.ge.trans lower)).1
  have he : w.N ⊓ cdH G = w.HN := le_antisymm (le_sup_left.trans sub)
    (le_inf (CD.topRule.inside_le _) l)
  have kg := kcomm G
  have kn' : cdK G ≤ w.N := fixed_only w c hr hg (CD.bottomRule.inside_le G)
    ((centerK _).trans ((val_pair _).trans (l.trans (le_centralizer_iff.mp kg))))
  have kl : cdK G ≤ cdK w.N := intoK kn' (kg.trans (centralizer_le l))
  have top : repl w (cdH G) = w.HN := le_antisymm sub (he.ge.trans le_sup_left)
  rw [top] at lower
  have bot : repl w (cdK G) = cdK G ⊔ w.W := by unfold repl; rw [inf_eq_right.mpr kn']
  rw [bot, eq] at lower
  exact ⟨eq, he, kl, eq_of_le_of_card_ge (sup_le kl (centerK _))
    (Nat.le_of_mul_le_mul_left lower Nat.card_pos)⟩

-- An element fixing even an index-two subgroup of the least member
-- already belongs to the greatest member.
private theorem strict {X A : Subgroup P} (a : A ≤ cdK X) (idx : A.relIndex (cdK X) ≤ 2)
    {x : P} (hx : x ∈ X) (ha : x ∈ centralizer (A : Set P)) : x ∈ cdH X := by
  let T := X ⊓ centralizer (A : Set P)
  have ht : cdH X ≤ T := le_inf (CD.topRule.inside_le _)
    (le_centralizer_iff.mp (a.trans (kcomm X)))
  have xt : x ∈ T := ⟨hx, ha⟩
  by_cases le : T ≤ cdH X
  · exact le xt
  have nz := rel_ne_zero (cdH X) T
  have ne : (cdH X).relIndex T ≠ 1 := mt relIndex_eq_one.mp le
  have hi : A.relIndex (cdK X) ≤ (cdH X).relIndex T := by omega
  have p := pair (show T ≤ X from inf_le_left) (a.trans (CD.bottomRule.inside_le _))
    (le_centralizer_iff.mp (show T ≤ centralizer (A : Set P) from inf_le_right))
  apply (p.2 ?_).1 xt
  unfold val
  rw [← card_idx ht, ← card_idx a, ← mul_assoc, mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)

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
  have out : ¬ cdH G ≤ w.N := by
    intro ll
    have kg := le_antisymm kl (relIndex_eq_one.mp (hi.trans (relIndex_eq_one.mpr ll)))
    have nz : cdK w.N ≠ ⊥ := fun h =>
      w.W_nontrivial c.full (eq_bot_iff.mpr ((centerK _).trans h.le))
    apply descent w c.minimal CD.bottomRule CD.bottomRule (cdK w.N) nz ek rfl
    intro H hh
    have e := CD.bottomRule.card_inside (w.overIso G H hg.1 hg.2 hh.1 hh.2).some
    exact eq_of_le_of_card_ge (line_eq w c hr hh).2.2.1
      ((congrArg (fun A : Subgroup P => Nat.card A) kg.symm).trans e).le
  exact ⟨hg, he, kl, span, bound, out, line_gen w hg (CD.topRule.inside_le G) out⟩

open scoped commutatorElement

omit [Finite P] in
private theorem comm_join {A B C T : Subgroup P} [T.Normal]
    (a : ⁅A, C⁆ ≤ T) (b : ⁅B, C⁆ ≤ T) : ⁅A ⊔ B, C⁆ ≤ T := by
  let f := QuotientGroup.mk' T
  have iff (X : Subgroup P) : ⁅X, C⁆ ≤ T ↔ X.map f ≤ centralizer (C.map f : Set (P ⧸ T)) := by
    rw [← commutator_eq_bot_iff_le_centralizer, ← map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [iff, Subgroup.map_sup]
  exact sup_le ((iff _).mp a) ((iff _).mp b)

omit [Finite P] in
private theorem comm_join' {A B C T : Subgroup P} [T.Normal]
    (a : ⁅C, A⁆ ≤ T) (b : ⁅C, B⁆ ≤ T) : ⁅C, A ⊔ B⁆ ≤ T := by
  rw [commutator_comm] at a b ⊢
  exact comm_join a b

private def commRule : Rule where
  obj G _ _ := ⁅(⊤ : Subgroup G), CD.bottomRule.obj G⁆
  transport := by
    intro G H _ _ _ _ e
    rw [map_commutator, CD.bottomRule.transport e, map_top_of_surjective _ e.surjective]

private theorem commRule_eq (X : Subgroup P) :
    commRule.inside X = ⁅X, cdK X⁆ := by
  change (⁅(⊤ : Subgroup X), CD.bottomRule.obj X⁆).map X.subtype = _
  rw [map_commutator, ← MonoidHom.range_eq_map, range_subtype]
  rfl

private theorem line_comm {w : Witness P} {G : Subgroup P} (l : Line w G) :
    ⁅G, cdK G⁆ = ⁅w.N, cdK w.N⁆ := by
  have : G.Normal := normal_of_index_eq_two (w.index_line l.inter).2
  have : (cdK G).Normal := CD.bottomRule.inside_normal _
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  apply le_antisymm
  · have h : ⁅cdH G, cdK G⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp (kcomm G))
    have le := comm_join (h.le.trans (bot_le : (⊥ : Subgroup P) ≤ ⁅w.N, cdK w.N⁆))
      (commutator_mono le_rfl l.sub)
    rwa [l.gen] at le
  · have h : ⁅w.N, w.W⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff.mp (show comm w.N w.W from fun _ hz => (mem_B.mp hz).2.2))
    rw [← l.span]
    exact comm_join' (commutator_mono l.inter.1.le le_rfl) (h.le.trans bot_le)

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
  have h : (delta w x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK w.N) := by
    ext a
    rw [MonoidHom.mem_ker, mem_subgroupOf, mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm.trans eq_comm
  rw [← index_ker, h]
  rfl

private theorem delta_small {w : Witness P} {G : Subgroup P} (l : Line w G)
    {x : P} (hx : x ∈ cdH G) : Nat.card (delta w x).range ≤ 2 := by
  have le : cdK G ≤ centralizer ({x} : Set P) := fun _ h =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (kcomm G h) x hx).symm
  rw [delta_card]
  exact (relIndex_le_of_le_left le (rel_ne_zero _ _)).trans l.index

private theorem delta_large (w : Witness P) {x : P} (hx : x ∈ w.N) (out : x ∉ w.HN) :
    2 < Nat.card (delta w x).range := by
  rw [delta_card]
  by_contra! small
  have h := strict (show centralizer ({x} : Set P) ⊓ cdK w.N ≤ cdK w.N from inf_le_right)
    (by rw [inf_relIndex_right]; exact small) hx
  exact out (h (mem_centralizer_iff.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.1))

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
  have n : x⁻¹ * g ∈ w.N := by
    have h := w.N.mul_mem (coset x xg out) (w.N.inv_mem (coset g hg gn))
    simpa [mul_assoc] using h
  have cz : Commute (x⁻¹ * g) z := mem_centralizer_iff.mp wc _ n
  refine MonoidHom.mem_range.mpr ⟨⟨z, centerK _ hz⟩, ?_⟩
  change ⁅x, z⁆ = ⁅g, z⁆
  have eq := congrArg (fun t : P => x * t * x⁻¹) cz.mul_inv_cancel
  simp only [mul_inv_rev, inv_inv] at eq
  group at eq
  simp only [zpow_neg_one] at eq
  rw [commutatorElement_def, commutatorElement_def, eq]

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
  have idx : A.relIndex (A ⊔ C) ≤ Nat.card C := by
    rw [relIndex_sup_left, ← inf_relIndex_right]
    exact Nat.le_of_dvd Nat.card_pos ⟨Nat.card (A ⊓ C : Subgroup P),
      by rw [mul_comm, card_idx inf_le_right]⟩
  exact (card_le_of_le le).trans (by
    rw [← card_idx (show A ≤ A ⊔ C from le_sup_left)]
    exact Nat.mul_le_mul (line_bound (ls _ hg)) (idx.trans (line_bound (ls _ hh))))

private theorem line_action {w : Witness P} {G : Subgroup P} (l : Line w G) :
    ⁅cdH G, cdK w.N⁆ ≤ ⁅(⊤ : Subgroup P), w.W⁆ := by
  have : w.W.Normal := centerRule.inside_normal _
  have h : ⁅cdH G, cdK G⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp (kcomm G))
  rw [← l.span]
  exact comm_join' (h.le.trans bot_le) (commutator_mono le_top le_rfl)

-- All exterior lifts in the three greatest members have the same nonzero
-- even image in P/M. Their product lies in N but not in its greatest member.
private theorem triple (w : Witness P) (h : w.HM ≤ w.D) (eh : w.HM = w.HN)
    (ek : cdK w.M = cdK w.N) (ls : ∀ G, w.Intermediate G → Line w G) :
    ∃ y ∈ w.N, y ∉ w.HN ∧ (delta w y).range ≤ ⁅(⊤ : Subgroup P), w.W⁆ := by
  obtain ⟨f, hf, kf⟩ := quotient_map w.N w.klein.some
  obtain ⟨a, _, ka⟩ := quotient_map w.M w.cyclic.some
  have hn : w.HN ≤ w.M := eh.ge.trans (h.trans inf_le_left)
  have lift (u : Klein) (hu : u ≠ 1) :
      ∃ G x, Line w G ∧ x ∈ cdH G ∧ f x = u ∧ a x ≠ 1 ∧ a x ^ 2 = 1 := by
    obtain ⟨G, hg, mem⟩ := klein_line w f hf kf u hu
    have l := ls G hg
    obtain ⟨x, hx, out⟩ := SetLike.not_le_iff_exists.mp l.out
    have fx := ((mem x).mp (CD.topRule.inside_le G hx)).resolve_left (mt (kf x).mp out)
    refine ⟨G, x, l, hx, fx, ?_, ?_⟩
    · intro one
      have km : cdK G ≤ cdK w.M := l.sub.trans ek.ge
      have idx : (cdK G).relIndex (cdK w.M) ≤ 2 := by rw [ek]; exact l.index
      have xm := strict km idx ((ka x).mp one) (le_centralizer_iff.mp (kcomm G) hx)
      exact out (h xm).2
    · have n : x ^ 2 ∈ w.N := (kf _).mp (by
        rw [map_pow]; exact (by decide : ∀ z : Klein, z ^ 2 = 1) _)
      rw [← map_pow]
      exact (ka _).mpr (hn (l.meet.le ⟨n, (cdH G).pow_mem hx _⟩))
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : Klein, u ≠ 1 ∧ v ≠ 1 ∧ u * v ≠ 1 := by decide
  obtain ⟨G, x, lx, hx, fx, ax, sx⟩ := lift u hu
  obtain ⟨H, z, lz, hz, fz, az, sz⟩ := lift v hv
  obtain ⟨L, t, lt, ht, ft, at', st⟩ := lift (u * v) huv
  refine ⟨x * z * t, (kf _).mp ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, fx, fz, ft]
    exact (by decide : ∀ k : Klein, k * k = 1) _
  · intro mem
    have e := (ka _).mpr (hn mem)
    rw [map_mul, map_mul] at e
    exact (by decide : ∀ b c d : Four, b ≠ 1 → b ^ 2 = 1 → c ≠ 1 → c ^ 2 = 1 →
      d ≠ 1 → d ^ 2 = 1 → b * c * d ≠ 1) _ _ _ ax sx az sz at' st e
  · have : w.W.Normal := centerRule.inside_normal _
    have le := comm_join (comm_join (line_action lx) (line_action lz)) (line_action lt)
    have y : x * z * t ∈ (cdH G ⊔ cdH H) ⊔ cdH L :=
      mul_mem (mem_sup_left (mul_mem (mem_sup_left hx) (mem_sup_right hz))) (mem_sup_right ht)
    rintro _ ⟨b, rfl⟩
    exact le (commutator_mem_commutator y b.property)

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
  have act : ⁅(⊤ : Subgroup P), w.W⁆ ≤ ⁅w.N, cdK w.N⁆ := by
    rw [← e]
    rintro _ ⟨b, rfl⟩
    exact commutator_mem_commutator yn b.property
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  apply commutator_le.mpr
  intro x _ b hb
  obtain ⟨G, hg, hx⟩ := w.covered x
  have l := ls G hg
  have le' := comm_join ((line_action l).trans act) (le_refl ⁅w.N, cdK w.N⁆)
  rw [l.gen] at le'
  exact le' (commutator_mem_commutator hx hb)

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
  have nz : commRule.inside w.N ≠ ⊥ := by
    rw [commRule_eq]
    intro h
    have cy := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h yn
    exact out (strict le_rfl (by rw [Subgroup.relIndex_eq_one.mpr le_rfl]; decide) yn cy)
  apply descent w c.minimal commRule commRule (commRule.inside w.N) nz _ rfl
  · intro G hg
    rw [commRule_eq, commRule_eq, line_comm (ls G hg)]
  · apply Subgroup.eq_of_le_of_card_ge _ (commRule.card_inside w.iso.some).ge
    rw [commRule_eq, commRule_eq, ek]
    exact transport w ls yn out le

theorem split_N7 (w : Witness P) (small : w.SmallRanks) :
    w.Rank 2 2 ∨ w.Rank 2 1 ∨ w.Rank 1 1 := small

theorem split_N8 (w : Witness P) (c : w.Branch 2 2) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

namespace L8

omit [Finite P] in
private theorem card_rel {X Y : Subgroup P} (h : X ≤ Y) :
    Nat.card X * X.relIndex Y = Nat.card Y := by
  have eq := (X.subgroupOf Y).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at eq
  exact eq

private theorem span_line (w : Witness P) {G X : Subgroup P} (hg : w.Intermediate G)
    (hx : X ≤ G) (out : ¬ X ≤ w.N) : X ⊔ w.N = G := by
  have le := sup_le hx hg.1.le
  have line : w.Intermediate (X ⊔ w.N) :=
    ⟨⟨le_sup_right, fun h => out (le_sup_left.trans h)⟩, le.trans_lt hg.2⟩
  have i := Subgroup.relIndex_mul_index le
  rw [(w.index_line hg).2, (w.index_line line).2] at i
  exact le_antisymm le (Subgroup.relIndex_eq_one.mp (by omega))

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
    · have comm : w.W ≤ Subgroup.centralizer (H : Set P) := by
        apply Subgroup.le_centralizer_iff.mpr
        rw [← span_line w hh (centerRule.inside_le _) inside]
        apply sup_le
        · exact fun z hz => Subgroup.centralizer_le
            ((centerRule.inside_le w.N).trans hh.1.le) (mem_B.mp hz).2.2
        · exact Subgroup.le_centralizer_iff.mp fun z hz => (mem_B.mp hz).2.2
      have fix : w.W ≤ w.fixed H := le_inf le_rfl comm
      rw [Subgroup.relIndex_eq_one.mpr fix]
      simp
  rw [hd] at ub
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ub).trans
    (Nat.pow_log_le_self _ (rel_ne_zero _ _))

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
    have h : G ≤ Subgroup.centralizer ({z} : Set P) := by
      rw [← span_line w hg hx out]
      exact sup_le
        (fun x h => Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp (comm hz.1.2) x h))
        (fun x h => Subgroup.mem_centralizer_singleton_iff.mpr
          (Subgroup.mem_centralizer_iff.mp (mem_B.mp hz.2).2.2 x h))
    exact Subgroup.mem_centralizer_iff.mpr fun x hx' =>
      Subgroup.mem_centralizer_singleton_iff.mp (h hx')
  have i := Subgroup.relIndex_le_of_le_left incl (rel_ne_zero _ w.W)
  rw [rel_inf_of_le le_rfl] at i
  have cost := Subgroup.relIndex_le_of_le_right hx (rel_ne_zero w.N _)
  rw [(w.index_line hg).1] at cost
  exact (lt_of_le_of_lt cost (by decide : 2 < 4)).trans_le
    (((fixed_index w hd hg).trans i).trans
      (Subgroup.relIndex_le_of_le_right le_sup_right (rel_ne_zero _ _)))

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
  have old (Z : Subgroup P) : Nat.card ↥(w.N ⊓ Z) * w.N.relIndex Z = Nat.card Z := by
    have eq := card_rel (show w.N ⊓ Z ≤ Z from inf_le_right)
    rw [rel_inf_of_le le_rfl] at eq
    exact eq
  have new (Z : Subgroup P) :
      Nat.card ↥(w.N ⊓ Z) * gain w Z = Nat.card (replaceIn w Z) :=
    card_rel (show w.N ⊓ Z ≤ replaceIn w Z from le_sup_left)
  rw [← old X, ← old Y, ← new X, ← new Y, mul_mul_mul_comm,
    mul_mul_mul_comm _ (gain w X), mul_comm (gain w X)]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_lt_of_le ix iy (Nat.pos_of_ne_zero (rel_ne_zero _ _)))
    (Nat.mul_pos Nat.card_pos Nat.card_pos)

private theorem bound (w : Witness P) {T : Subgroup w.M} (ht : CD.MaximalWeight T)
    {X Y : Subgroup P} (hx : X ≤ w.N) (hy : Y ≤ w.N)
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    Nat.card X * Nat.card Y ≤ CD.weight T := by
  have sub : Y.subgroupOf w.N ≤ Subgroup.centralizer (X.subgroupOf w.N : Set w.N) := by
    intro y hy'
    exact Subgroup.mem_centralizer_iff.mpr fun x hx' =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp (comm hy') x hx')
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hx).toEquiv,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hy).toEquiv]
  refine (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le sub)).trans ?_
  change CD.weight (X.subgroupOf w.N) ≤ CD.weight T
  rw [← CD.weight_map w.iso.some.symm]
  exact ht _

private theorem replacement_comm (w : Witness P) {X Y : Subgroup P}
    (comm : Y ≤ Subgroup.centralizer (X : Set P)) :
    replaceIn w Y ≤ Subgroup.centralizer (replaceIn w X : Set P) := by
  have cent : w.W ≤ Subgroup.centralizer (w.N : Set P) :=
    fun z hz => (mem_B.mp hz).2.2
  apply sup_le
  · apply Subgroup.le_centralizer_iff.mpr
    exact sup_le
      (inf_le_right.trans ((Subgroup.le_centralizer_iff.mp comm).trans
        (Subgroup.centralizer_le inf_le_right)))
      (cent.trans (Subgroup.centralizer_le inf_le_left))
  · exact cent.trans (Subgroup.centralizer_le (show replaceIn w X ≤ w.N from
      sup_le inf_le_left (centerRule.inside_le _)))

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
  have comm : S.map w.M.subtype ≤ Subgroup.centralizer (T.map w.M.subtype : Set P) := by
    rintro _ ⟨s, hs', rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨t, ht', rfl⟩
    exact congrArg w.M.subtype (Subgroup.mem_centralizer_iff.mp hs' t ht')
  have better := L8.improve w c.rank.2 line (le T ht) (le S hs) out comm
  rw [Subgroup.card_map_of_injective w.M.subtype_injective,
    Subgroup.card_map_of_injective w.M.subtype_injective] at better
  have sub (X : Subgroup P) : L8.replaceIn w X ≤ w.N :=
    sup_le inf_le_left (centerRule.inside_le _)
  exact better.not_ge (L8.bound w ht (sub _) (sub _) (L8.replacement_comm w comm))

theorem split_N9 (w : Witness P) (c : w.Branch 2 2) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

namespace CD

private theorem maximal_centralizer {X : Subgroup P} (hx : MaximalWeight X) :
    MaximalWeight (Subgroup.centralizer (X : Set P)) := by
  let C := Subgroup.centralizer (X : Set P)
  have h : X ≤ Subgroup.centralizer (C : Set P) := by
    intro x hX
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (Subgroup.mem_centralizer_iff.mp hy x hX).symm
  intro Y
  apply (hx Y).trans
  unfold weight
  rw [mul_comm (Nat.card X)]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le h)

private theorem into_cdH {N : Subgroup P} {X : Subgroup N} (hx : MaximalWeight X) :
    X.map N.subtype ≤ cdH N := by
  apply Subgroup.map_mono
  change X ≤ greatest N
  exact le_iSup_of_le X (le_iSup_of_le hx le_rfl)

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
  have hmax : MaximalWeight (A.subgroupOf M) := by
    intro Y
    rw [← weight_map e Y]
    apply (hx _).trans
    have ca : Nat.card (A.subgroupOf M) = Nat.card X :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe ha).toEquiv).trans
        (Subgroup.card_map_of_injective N.subtype_injective)
    have cb : Nat.card (B.subgroupOf M) = Nat.card C :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hb).toEquiv).trans
        (Subgroup.card_map_of_injective N.subtype_injective)
    unfold weight
    rw [ca]
    exact Nat.mul_le_mul_left _ (cb.ge.trans (Subgroup.card_le_of_le comm))
  have incl := into_cdH hmax
  rw [Subgroup.map_subgroupOf_eq_of_le ha] at incl
  exact incl

end CD

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 application via H2.6. -/
theorem leaf_L9 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (trivial : w.HN ≤ w.D) : False := by
  have eq : w.HN = w.HM := CD.cdH_eq_of_le_iso w.iso.some (trivial.trans inf_le_left)
  exact c.moving (eq.ge.trans trivial)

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

/-- [CLOSED-VERIFIED] L3/leaf_O1_draft.md §§1–4 and L3/leaf_O1_review.md: plane transport at r = 2. -/
theorem leaf_O1 (w : Witness P) (c : w.Branch 2 2)
    (plane : w.HM ⊔ w.N = ⊤) (middle : w.imageN = 2) : False := by
  sorry

theorem split_N10 (w : Witness P) : w.HP ≤ w.N ∨ ¬ w.HP ≤ w.N := Classical.em _

namespace CD

private theorem maximal_le_top_inside {A : Subgroup P} (hA : MaximalWeight A) :
    A ≤ cdH (⊤ : Subgroup P) := by
  let e : (⊤ : Subgroup P) ≃* P := Subgroup.topEquiv
  change A ≤ (topRule.obj (⊤ : Subgroup P)).map e.toMonoidHom
  rw [topRule.transport e]
  exact le_iSup_of_le A (le_iSup_of_le hA le_rfl)

private theorem weight_le_ambient (X : Subgroup P) (A : Subgroup X) :
    weight A ≤ weight (A.map X.subtype) := by
  unfold weight
  rw [Subgroup.card_map_of_injective X.subtype_injective]
  apply Nat.mul_le_mul_left
  rw [← Subgroup.card_map_of_injective X.subtype_injective]
  apply Subgroup.card_le_of_le
  rintro _ ⟨x, hx, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg X.subtype (Subgroup.mem_centralizer_iff.mp hx y hy)

private theorem weight_le_inside {A X : Subgroup P} (ha : A ≤ X)
    (hc : Subgroup.centralizer (A : Set P) ≤ X) :
    weight A ≤ weight (A.subgroupOf X) := by
  unfold weight
  apply Nat.mul_le_mul
  · rw [← Subgroup.card_map_of_injective X.subtype_injective]
    exact Subgroup.card_le_of_le fun x hx => ⟨⟨x, ha hx⟩, hx, rfl⟩
  · rw [← Subgroup.card_map_of_injective X.subtype_injective]
    apply Subgroup.card_le_of_le
    intro x hx
    refine ⟨⟨x, hc hx⟩, Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
    intro y hy
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx y hy)

end CD

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.6: H_P ≤ N forces H_M ≤ D. -/
theorem leaf_L11 (w : Witness P) (c : w.Branch 2 1) (stationary : w.HP ≤ w.N) :
    False := by
  classical
  let _ := Fintype.ofFinite (Subgroup P)
  obtain ⟨A, _, h⟩ := Finset.exists_max_image (Finset.univ : Finset (Subgroup P))
    CD.weight Finset.univ_nonempty
  have hA : CD.MaximalWeight A := fun Y => h Y (Finset.mem_univ Y)
  -- A maximizing pair in P lies entirely in N, so M attains the ambient maximum too.
  have bound := CD.weight_le_inside ((CD.maximal_le_top_inside hA).trans stationary)
    ((CD.maximal_le_top_inside (CD.maximal_centralizer hA)).trans stationary)
  apply c.moving
  refine le_inf (CD.topRule.inside_le _) ?_
  change (CD.greatest w.M).map w.M.subtype ≤ w.N
  unfold CD.greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro B
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hB
  apply le_trans _ stationary
  apply CD.maximal_le_top_inside
  intro Y
  apply (hA Y).trans
  apply bound.trans
  rw [← CD.weight_map w.iso.some.symm (A.subgroupOf w.N)]
  exact (hB _).trans (CD.weight_le_ambient w.M B)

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
    have hmem : x ^ 2 ∈ w.transportedJoin f := by
      refine Subgroup.mem_sup_right ⟨y ^ 2, hd, ?_⟩
      change (f (y ^ 2) : P) = x ^ 2
      rw [map_pow, hy, Subgroup.coe_pow]
    exact (le hmem).1
  rcases upper.eq_or_lt with full | mid
  · exact (Classical.em w.abelianD).elim (fun h => .inl ⟨full, h⟩)
      (fun h => .inr (.inl ⟨full, h⟩))
  · exact .inr (.inr ((Classical.em w.abelianD).imp (fun h => ⟨lower, mid, h⟩)
      (fun h => ⟨lower, mid, h⟩)))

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
    _ ≤ _ := by
      rw [← L6.card_rel (show cdK w.M ≤ cdK w.M ⊔ w.W from le_sup_left)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain)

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
  have fy : (f y : P) ^ 2 ∈ w.M := by
    rw [← Subgroup.coe_pow, ← map_pow]
    apply kn
    apply (Escape.rule_mem CD.bottomRule f (y ^ 2)).mpr
    rw [Subgroup.coe_pow]
    exact sqD _ hy
  obtain ⟨g, _, kg⟩ := quotient_map w.M w.cyclic.some
  apply hsq
  change (d * (f y : P)) ^ 2 ∈ w.M
  rw [← kg, map_pow, map_mul, (kg _).mpr hd.1, one_mul, ← map_pow]
  exact (kg _).mpr fy

namespace O3I

open Subgroup Escape
open scoped commutatorElement Pointwise
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {A C H X Y M N D F T : Subgroup P} {g x y z : P}

-- Use labels from all optimal commuting pairs, not just from maximal
-- elementary groups. This also detects a breadth-one action on D itself.
private def PairAt (k : ℕ) (A C : Subgroup P) : Prop :=
  C ≤ L12.cent A ∧ Nat.card A * Nat.card C = k

private abbrev opt (A C : Subgroup P) := PairAt (L12.mass (⊤ : Subgroup P)) A C

private theorem bound (h : C ≤ L12.cent A) :
    Nat.card A * Nat.card C ≤ L12.mass (⊤ : Subgroup P) :=
  (L12.pair_bound ⟨le_top, le_top, h⟩).1

private theorem dual (h : opt A C) : opt C A :=
  ⟨le_centralizer_iff.mp h.1, (mul_comm _ _).trans h.2⟩

private theorem cent_eq (h : opt A C) : L12.cent A = C :=
  (eq_of_le_of_card_ge h.1 (Nat.le_of_mul_le_mul_left
    ((bound (show L12.cent A ≤ L12.cent A from le_rfl)).trans h.2.ge) Nat.card_pos)).symm

private theorem squeeze {a b k : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hk : 0 < k)
    (h : k*k ≤ a*b) : a = k ∧ b = k := by
  exact ⟨le_antisymm ha (Nat.le_of_mul_le_mul_right
    (h.trans (Nat.mul_le_mul_left a hb)) hk), le_antisymm hb (Nat.le_of_mul_le_mul_left
    (h.trans (Nat.mul_le_mul_right b ha)) hk)⟩

private theorem exchange (ac : opt A C) (xy : opt X Y) :
    opt (A ⊓ X) (C ⊔ Y) ∧ opt (A ⊔ X) (C ⊓ Y) ∧
    Nat.card A * Nat.card X = Nat.card (A ⊓ X : Subgroup P) * Nat.card (A ⊔ X : Subgroup P) := by
  have l : C ⊔ Y ≤ L12.cent (A ⊓ X) :=
    sup_le (ac.1.trans (centralizer_le inf_le_left)) (xy.1.trans (centralizer_le inf_le_right))
  have r : C ⊓ Y ≤ L12.cent (A ⊔ X) :=
    L12.cent_join (inf_le_left.trans ac.1) (inf_le_right.trans xy.1)
  have e := Nat.mul_le_mul (L12.card_join A X) (L12.card_join C Y)
  rw [mul_mul_mul_comm, ac.2, xy.2, mul_comm (Nat.card ↥(C ⊓ Y : Subgroup P)),
    mul_mul_mul_comm (Nat.card ↥(A ⊓ X : Subgroup P))] at e
  have pos : 0 < L12.mass (⊤ : Subgroup P) := by
    rw [← ac.2]; exact Nat.mul_pos Nat.card_pos Nat.card_pos
  obtain ⟨el, er⟩ := squeeze (bound l) (bound r) pos e
  refine ⟨⟨l, el⟩, ⟨r, er⟩, le_antisymm (L12.card_join A X) ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.card_pos (α := C)) (Nat.card_pos (α := Y)))
  apply (Nat.mul_le_mul_left _ (L12.card_join C Y)).trans
  rw [mul_comm (Nat.card ↥(C ⊓ Y : Subgroup P)), mul_mul_mul_comm, el, er,
    mul_mul_mul_comm (Nat.card A), ac.2, xy.2]

private theorem pair_map {Q : Type} [Group Q] [Finite Q] {k : ℕ}
    (f : P →* Q) (hf : Function.Injective f) (h : PairAt k A C) :
    PairAt k (A.map f) (C.map f) := by
  refine ⟨?_, by rw [card_map_of_injective hf, card_map_of_injective hf, h.2]⟩
  rintro _ ⟨c,hc,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  rw [← map_mul, ← map_mul, mem_centralizer_iff.mp (h.1 hc) a ha]

private def labels (k : ℕ) : Rule where
  obj G _ _ := closure {v | ∃ (A C : Subgroup G), PairAt k A C ∧
    ∃ x : G, OneImage x A ∧ ∃ a ∈ A, ⁅x,a⁆ = v}
  transport := by
    intro G H _ _ _ _ e
    rw [MonoidHom.map_closure]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨A,C,p,x,h,y,hy,rfl⟩,rfl⟩
      exact ⟨_,_,pair_map e.toMonoidHom e.injective p,e x,h.map e.toMonoidHom,
        e y,mem_map_of_mem _ hy,(map_commutatorElement e.toMonoidHom _ _).symm⟩
    · rintro ⟨A,C,p,x,h,y,hy,rfl⟩
      exact ⟨e.symm ⁅x,y⁆,⟨_,_,pair_map e.symm.toMonoidHom e.symm.injective p,
        e.symm x,h.map e.symm.toMonoidHom,e.symm y,mem_map_of_mem _ hy,
        (map_commutatorElement e.symm.toMonoidHom _ _).symm⟩,e.apply_symm_apply _⟩

private abbrev K (X : Subgroup P) := (labels (L12.mass (⊤ : Subgroup P))).inside X

private theorem labels_le : K X ≤ H ↔
    ∀ (A C : Subgroup P), opt A C → A ≤ X → C ≤ X →
      ∀ x ∈ X, OneImage x A → ∀ a ∈ A, ⁅x,a⁆ ∈ H := by
  unfold K Rule.inside labels
  simp only [map_le_iff_le_comap, closure_le]
  constructor
  · intro h A C p ax cx x hx o a ha
    have pa : PairAt (L12.mass (⊤ : Subgroup P)) (A.subgroupOf X) (C.subgroupOf X) := by
      refine ⟨?_, by rw [Nat.card_congr (subgroupOfEquivOfLe ax).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe cx).toEquiv, p.2]⟩
      intro c hc
      exact mem_centralizer_iff.mpr fun b hb =>
        Subtype.ext (mem_centralizer_iff.mp (p.1 hc) b hb)
    let b : X := ⟨x,hx⟩
    have ob : OneImage b (A.subgroupOf X) := OneImage.pull X.subtype X.subtype_injective
      (by rw [map_subgroupOf_eq_of_le ax]; exact o)
    change ⁅X.subtype b,X.subtype ⟨a,ax ha⟩⁆ ∈ H
    rw [← map_commutatorElement]
    exact h (show ⁅b,(⟨a,ax ha⟩ : X)⁆ ∈ {v | ∃ (A C : Subgroup X),
      PairAt (L12.mass (⊤ : Subgroup P)) A C ∧
      ∃ x : X, OneImage x A ∧ ∃ y ∈ A, ⁅x,y⁆ = v} from
      ⟨_,_,pa,b,ob,_,mem_subgroupOf.mpr ha,rfl⟩)
  · rintro h _ ⟨A,C,p,x,o,y,hy,rfl⟩
    rw [mem_comap, map_commutatorElement]
    exact h _ _ (pair_map X.subtype X.subtype_injective p) (map_subtype_le _)
      (map_subtype_le _) _ x.property (o.map X.subtype) _ (mem_map_of_mem _ hy)

private theorem Kmono (h : X ≤ Y) : K X ≤ K Y :=
  labels_le.mpr fun A C p a c x hx o y hy =>
    labels_le.mp le_rfl A C p (a.trans h) (c.trans h) _ (h hx) o _ hy

private theorem right_fix (h : ⁅x,y⁆ = 1) (g : P) : ⁅x,g*y⁆ = ⁅x,g⁆ := by
  rw [bracket_mul, h, mul_one, mul_inv_cancel, mul_one]

private theorem propagate {w : Witness P} (p : opt w.N w.W)
    (small : ∀ x : P, ∀ a ∈ w.W, ⁅x,a⁆ ∈ K w.N) (X : Subgroup P) :
    K X ≤ K w.N := by
  have : w.W.Normal := centerRule.inside_normal _
  apply labels_le.mpr
  intro A C ac _ _ g _ o a ha
  by_cases h : g ∈ L12.cent (A ⊓ w.W)
  · rw [cent_eq (exchange ac (dual p)).1, sup_comm] at h
    obtain ⟨d,hd,b,hb,rfl⟩ := mem_sup_of_normal_left.mp h
    have cb : Fix b A := mem_centralizer_iff.mp (ac.1 hb)
    rw [fix_shift cb d a ha]
    have od : OneImage d A := by
      intro u hu v hv
      simpa only [fix_shift cb d u hu, fix_shift cb d v hv] using o u hu v hv
    by_cases hd' : d ∈ L12.cent (A ⊓ w.N)
    · rw [cent_eq (exchange ac p).1, sup_comm] at hd'
      obtain ⟨s,hs,c,hc,rfl⟩ := mem_sup_of_normal_left.mp hd'
      rw [fix_shift (show Fix c A from mem_centralizer_iff.mp (ac.1 hc)) s a ha]
      exact flip_mem (small a s hs)
    obtain ⟨u,hu,hu'⟩ : ∃ u ∈ A ⊓ w.N, ⁅d,u⁆ ≠ 1 := by
      by_contra! k
      exact hd' (mem_centralizer_iff.mpr fun u hu =>
        (commutatorElement_eq_one_iff_mul_comm.mp (k u hu)).symm)
    rcases od a ha u hu.1 with e | e | e
    · rw [e]; exact one_mem _
    · contradiction
    rw [e]
    have pair := (exchange (exchange ac p).1 (dual p)).2.1
    apply labels_le.mp (le_refl (K w.N)) _ _ pair
      (sup_le inf_le_right (centerRule.inside_le _)) inf_le_right d hd _ u (mem_sup_left hu)
    have lift (v : P) (hv : v ∈ (A ⊓ w.N) ⊔ w.W) : ∃ y ∈ A, ⁅d,v⁆ = ⁅d,y⁆ := by
      obtain ⟨y,hy,s,hs,rfl⟩ := mem_sup_of_normal_right.mp hv
      exact ⟨y,hy.1,right_fix (commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (p.1 hs) d hd)) y⟩
    intro v hv r hr
    obtain ⟨v',hv',ev⟩ := lift v hv
    obtain ⟨r',hr',er⟩ := lift r hr
    rw [ev,er]
    exact od _ hv' _ hr'
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ A ⊓ w.W, ⁅g,u⁆ ≠ 1 := by
    by_contra! k
    exact h (mem_centralizer_iff.mpr fun u hu =>
      (commutatorElement_eq_one_iff_mul_comm.mp (k u hu)).symm)
  rcases o a ha u hu.1 with e | e | e
  · rw [e]; exact one_mem _
  · contradiction
  · rw [e]; exact small _ _ hu.2

private theorem factors (eq : Nat.card A * Nat.card C =
    Nat.card (A ⊓ C : Subgroup P) * Nat.card (A ⊔ C : Subgroup P)) (hx : x ∈ A ⊔ C) :
    ∃ a ∈ A, ∃ c ∈ C, a*c = x := by
  classical
  let R := A ⊔ C
  let f : A × C → R := fun p =>
    ⟨(p.1 : P) * p.2, R.mul_mem (mem_sup_left p.1.property) (mem_sup_right p.2.property)⟩
  let t (p : A × C) := Classical.choose (show ∃ q, f q = f p from ⟨p,rfl⟩)
  have ht (p : A × C) : (t p).1.val * (t p).2.val = p.1.val * p.2.val :=
    congrArg R.subtype (Classical.choose_spec (show ∃ q, f q = f p from ⟨p,rfl⟩))
  have he (p : A × C) : (t p).1.val⁻¹ * p.1.val ∈ A ⊓ C := by
    refine ⟨A.mul_mem (A.inv_mem (t p).1.property) p.1.property, ?_⟩
    have e : (t p).1.val⁻¹ * p.1.val = (t p).2.val * p.2.val⁻¹ := by
      rw [← mul_inv_eq_iff_eq_mul.mpr (ht p).symm, inv_mul_cancel_left]
    rw [e]
    exact C.mul_mem (t p).2.property (C.inv_mem p.2.property)
  let j : A × C → ↥(A ⊓ C : Subgroup P) × R :=
    fun p => (⟨_,he p⟩,f p)
  have inj : Function.Injective j := by
    intro p q h
    have same : f p = f q := congrArg Prod.snd h
    have tt : t p = t q := by unfold t; simp only [same]
    have e : (t p).1.val⁻¹ * p.1.val = (t q).1.val⁻¹ * q.1.val :=
      congrArg (fun r => (r.1 : P)) h
    rw [tt,mul_right_inj] at e
    have e' : p.1.val * p.2.val = q.1.val * q.2.val := congrArg R.subtype same
    rw [e,mul_right_inj] at e'
    exact Prod.ext (Subtype.ext e) (Subtype.ext e')
  have surj := Finite.surjective_of_injective_of_card_le inj
    (by rw [Nat.card_prod,Nat.card_prod]; exact eq.ge)
  obtain ⟨p,hp⟩ := surj (1,⟨x,hx⟩)
  exact ⟨_,p.1.property,_,p.2.property,congrArg (fun r => (r.2 : P)) hp⟩

private theorem center_opt (p : opt X (B X)) (q : opt Y (B Y))
    (h : B X ≤ Y) (k : B Y ≤ X) :
    opt (X ⊓ Y) (B (X ⊓ Y)) ∧
    ∀ s ∈ B (X ⊓ Y), ∃ a ∈ B X, ∃ b ∈ B Y, a*b = s := by
  have t := (exchange p q).1
  have e : B (X ⊓ Y) = B X ⊔ B Y := by
    apply le_antisymm
    · rw [← cent_eq t]
      exact fun _ hz => (mem_B.mp hz).2.2
    · apply sup_le
      · exact fun _ hz => mem_B.mpr ⟨⟨(mem_B.mp hz).1,h hz⟩,(mem_B.mp hz).2.1,
          centralizer_le inf_le_left (mem_B.mp hz).2.2⟩
      · exact fun _ hz => mem_B.mpr ⟨⟨k hz,(mem_B.mp hz).1⟩,(mem_B.mp hz).2.1,
          centralizer_le inf_le_right (mem_B.mp hz).2.2⟩
  rw [e]
  exact ⟨t,fun _ hs => factors (exchange (dual p) (dual q)).2.2 hs⟩

private theorem el_join (a : El A) (c : El C) (h : C ≤ L12.cent A) :
    El (A ⊔ C) ∧ ∀ x ∈ A ⊔ C, ∃ y ∈ A, ∃ z ∈ C, y*z = x := by
  let T : Subgroup P :=
    { carrier := {x | ∃ y ∈ A, ∃ z ∈ C, y*z = x}
      one_mem' := ⟨1,A.one_mem,1,C.one_mem,one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨r,hr,s,hs,rfl⟩
        refine ⟨_,A.mul_mem hu hr,_,C.mul_mem hv hs,?_⟩
        rw [mul_assoc, ← mul_assoc r, mem_centralizer_iff.mp (h hv) r hr, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro _ ⟨u,hu,v,hv,rfl⟩
        exact ⟨_,A.inv_mem hu,_,C.inv_mem hv, by
          rw [mul_inv_rev,mem_centralizer_iff.mp (h (C.inv_mem hv)) _ (A.inv_mem hu)]⟩ }
  have le : A ⊔ C ≤ T := sup_le
    (fun y hy => ⟨y,hy,1,C.one_mem,mul_one _⟩) (fun z hz => ⟨1,A.one_mem,z,hz,one_mul _⟩)
  refine ⟨?_,fun _ hx => le hx⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := le hx
  have comm : Commute y z := mem_centralizer_iff.mp (h hz) _ hy
  rw [comm.mul_pow,a _ hy,c _ hz,one_mul]

-- Restrict a maximum elementary subgroup to an optimal subgroup X and
-- adjoin its elementary centre. Equality forces an exact stabilizer.
private theorem replace (p : opt X (B X)) (b : Best ⊤ F) :
    Best ⊤ ((F ⊓ X) ⊔ B X) ∧ opt (F ⊓ B X) (F ⊔ X) ∧
    Nat.card F * Nat.card X = Nat.card (F ⊓ X : Subgroup P) * Nat.card (F ⊔ X : Subgroup P) := by
  have e := (el_join (show El (F ⊓ X) from fun _ h => b.2.1 _ h.1)
    (show El (B X) from fun _ h => (mem_B.mp h).2.1)
    (p.1.trans (centralizer_le inf_le_right))).1
  have h := b.2.2 _ le_top e
  have a := L12.card_join (F ⊓ X) (B X)
  rw [inf_assoc, inf_eq_right.mpr (centerRule.inside_le X)] at a
  have low := a.trans (Nat.mul_le_mul_left _ h)
  have com : F ⊔ X ≤ L12.cent (F ⊓ B X) := by
    apply le_centralizer_iff.mpr
    exact L12.cent_join (fun y hy => mem_centralizer_iff.mpr fun _ ht =>
      b.2.1.comm ht hy.1) (inf_le_right.trans p.1)
  have bd := (bound com).trans p.2.ge
  have k := L12.card_join F X
  have ke : Nat.card F * Nat.card X =
      Nat.card (F ⊓ X : Subgroup P) * Nat.card (F ⊔ X : Subgroup P) := by
    apply le_antisymm k
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := B X))
    rw [mul_right_comm, mul_assoc (Nat.card F)]
    apply (Nat.mul_le_mul_right _ low).trans
    rw [mul_comm _ (Nat.card F),mul_assoc]
    exact Nat.mul_le_mul_left _ bd
  have eq : Nat.card (F ⊓ B X : Subgroup P) * Nat.card (F ⊔ X : Subgroup P) =
      Nat.card X * Nat.card (B X) := by
    apply le_antisymm bd
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := F))
    rw [← mul_assoc,ke,mul_right_comm,← mul_assoc,mul_comm (Nat.card F)]
    exact Nat.mul_le_mul_right _ low
  have ge : Nat.card F ≤ Nat.card ((F ⊓ X) ⊔ B X : Subgroup P) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := F ⊓ B X))
    apply le_trans _ a
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := F ⊔ X))
    rw [mul_right_comm,eq,mul_right_comm (Nat.card ↥(F ⊓ X : Subgroup P)),← ke]
    exact le_of_eq (by ring)
  exact ⟨⟨le_top,e,fun _ l t => (b.2.2 _ l t).trans ge⟩,⟨com,eq.trans p.2⟩,ke⟩

private theorem global (p : opt X (B X)) (b : Best X F) : Best ⊤ F := by
  obtain ⟨A,a⟩ := exists_best (⊤ : Subgroup P)
  have e := (replace p a).1
  exact ⟨le_top,b.2.1,fun _ l t => (e.2.2 _ l t).trans
    (b.2.2 _ (sup_le inf_le_right (centerRule.inside_le _)) e.2.1)⟩

-- Ambient subgroups are kept in P throughout the induction. In
-- particular "maximum" and the common weight do not need rebasing.
private structure LocalData (M N : Subgroup P) (z : P) where
  m : opt M (B M)
  n : opt N (B N)
  u : B M ≤ N
  w : B N ≤ M
  f : M ≃* N
  α : N →* Four
  ker : ∀ a : N, α a = 1 ↔ (a : P) ∈ M
  odd : ∃ a : N, α a ^ 2 ≠ 1
  bracket : ∀ a b : M, (⁅a,b⁆ : M).val ∈ N
  scalar : ∀ x ∈ M, ∀ s ∈ B N, ⁅x,s⁆ = 1 ∨ ⁅x,s⁆ = z
  outside : z ∉ K N
  hit : ∀ x ∈ M, ∃ y ∈ M, ∃ n ∈ N, ∃ F, Best ⊤ F ∧ y*n ∈ F ∧ x⁻¹*y ∈ N

namespace LocalData

variable (l : LocalData M N z)
include l

private theorem s : opt (M ⊓ N) (B (M ⊓ N)) :=
  (center_opt l.m l.n l.u l.w).1

private theorem action (hx : x ∈ M) (hs : y ∈ B (M ⊓ N)) :
    ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (center_opt l.m l.n l.u l.w).2 _ hs
  have comm : Commute a b := (mem_centralizer_iff.mp (l.m.1 ha) b (l.w hb)).symm
  rw [comm.eq, right_fix (commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp (l.m.1 ha) x hx))]
  exact l.scalar _ hx _ hb

private theorem pure (hx : x ∈ M) :
    ∃ y ∈ M, ∃ F, Best ⊤ F ∧ y ∈ F ∧ x⁻¹*y ∈ N := by
  obtain ⟨m,hm,n,hn,F,b,hg,he⟩ := l.hit x hx
  let S := B (M ⊓ N)
  let A := F ⊓ S
  obtain ⟨_,ac,eq⟩ := replace l.s b
  have pa := (exchange ac (dual l.n)).2.1
  have an : A ≤ N := inf_le_right.trans ((centerRule.inside_le _).trans inf_le_right)
  have act (a : P) (ha : a ∈ A) : ⁅n,a⁆ = 1 ∨ ⁅n,a⁆ = z := by
    have h := fix_shift (show Fix (m*n) F from fun _ hu => b.2.1.comm hu hg)
      m⁻¹ a ha.1
    rw [inv_mul_cancel_left] at h
    rw [h]
    exact l.action (M.inv_mem hm) ha.2
  have one : OneImage n (A ⊔ B N) := by
    apply oneImage_of_two _ z
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := factors (exchange ac (dual l.n)).2.2 ha
    rw [right_fix (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp
      (l.n.1 hc) n hn))]
    exact act b hb
  have central : n ∈ L12.cent A := by
    apply mem_centralizer_iff.mpr
    intro a ha
    rcases act _ ha with e | e
    · exact (commutatorElement_eq_one_iff_mul_comm.mp e).symm
    · exact (l.outside (e ▸ labels_le.mp (le_refl (K N)) _ _ pa
        (sup_le an (centerRule.inside_le _)) inf_le_right n hn one a (mem_sup_left ha))).elim
  rw [show L12.cent A = F ⊔ (M ⊓ N) from cent_eq ac] at central
  have mem : m ∈ F ⊔ (M ⊓ N) := by
    simpa using (F ⊔ (M ⊓ N)).mul_mem (mem_sup_left hg)
      ((F ⊔ (M ⊓ N)).inv_mem central)
  obtain ⟨y,hy,d,hd,rfl⟩ := factors eq mem
  exact ⟨y,(M.mul_mem_cancel_right hd.1).mp hm,F,b,hy,(N.mul_mem_cancel_right hd.2).mp
    (by rwa [mul_assoc])⟩

private theorem odd_D : ∃ t : M, (t : P) ∈ N ∧ l.α (l.f t) ^ 2 ≠ 1 := by
  obtain ⟨a,ha⟩ := l.odd
  obtain ⟨x,rfl⟩ := l.f.surjective a
  obtain ⟨y,hy,F,b,hf,he⟩ := l.pure x.property
  let u : M := ⟨y,hy⟩
  have hu : u ^ 2 = 1 := sq_sub.mpr (b.2.1 _ hf)
  refine ⟨x⁻¹*u,he,?_⟩
  rw [map_mul,map_inv,map_mul,map_inv,mul_pow,← map_pow l.α,← map_pow l.f,hu,
    map_one,map_one,mul_one,inv_pow,ne_eq,inv_eq_one]
  exact ha

-- If an elementary central element crosses the cyclic quotient,
-- a commutator with an odd lift has breadth one already in D.
private theorem stays (x : M) (hx : (x : P) ∈ B N) : (l.f x : P) ∈ M := by
  by_contra out
  let a := l.α.comp l.f.toMonoidHom
  have ker (b : M) : a b = 1 ↔ (l.f b : P) ∈ M := l.ker _
  have ax : a x ≠ 1 := mt (ker x).mp out
  have ax2 : a x ^ 2 = 1 := by
    rw [← map_pow,show x ^ 2 = 1 from sq_sub.mpr (mem_B.mp hx).2.1,map_one]
  obtain ⟨t,tn,odd⟩ := l.odd_D
  change a t ^ 2 ≠ 1 at odd
  have nt : (l.f x : P) ∉ L12.cent (B (M ⊓ N)) := by
    rw [cent_eq (dual l.s)]; exact fun h => out h.1
  obtain ⟨u,hu,move⟩ : ∃ u ∈ B (M ⊓ N), u * (l.f x : P) ≠ (l.f x : P) * u := by
    by_contra! h
    exact nt (mem_centralizer_iff.mpr h)
  have ud := (mem_B.mp hu).1
  obtain ⟨y,hy⟩ := l.f.surjective ⟨u,ud.2⟩
  have fy : (l.f y : P) = u := congrArg N.subtype hy
  have y2 : y ^ 2 = 1 := l.f.injective (by
    rw [map_pow,map_one]; exact sq_sub.mpr (by rw [fy]; exact (mem_B.mp hu).2.1))
  have comm (g : M) (h : a g = 1) : g*y = y*g := by
    apply l.f.injective
    rw [map_mul,map_mul]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, fy]
    exact mem_centralizer_iff.mp (l.s.1 hu) _ ⟨(ker g).mp h,(l.f g).property⟩
  have xy : y*x ≠ x*y := by
    intro h
    apply move
    rw [← fy,← Subgroup.coe_mul,← Subgroup.coe_mul,← map_mul,← map_mul,h]
  let b := ⁅t,y⁆
  have bn : (b : P) ∈ N := l.bracket _ _
  have bk : a b = 1 := by
    rw [show b = ⁅t,y⁆ from rfl,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
  have bc (g : M) (h : a g = 1) : g*b = b*g := by
    have h' := comm (t⁻¹*g*t) (by rw [map_mul,map_mul,h,mul_one,map_inv,inv_mul_cancel])
    have e : g*(t*y*t⁻¹) = (t*y*t⁻¹)*g := by
      calc
        _ = t*((t⁻¹*g*t)*y)*t⁻¹ := by group
        _ = _ := by rw [h']; group
    exact ((show Commute g (t*y*t⁻¹) from e).mul_right
      (show Commute g y from comm g h).inv_right).eq
  have b2 : b ^ 2 = 1 := by
    have h : Commute (t*y*t⁻¹) y⁻¹ := by
      have c : Commute b y := (show Commute y b from comm b bk).symm
      simpa [b,commutatorElement_def] using (c.mul_left (Commute.refl y)).inv_right
    change (t*y*t⁻¹*y⁻¹) ^ 2 = 1
    rw [h.mul_pow,inv_pow,y2,inv_one,mul_one,sq]
    calc
      _ = t*(y^2)*t⁻¹ := by group
      _ = 1 := by rw [y2,mul_one,mul_inv_cancel]
  have tx : ⁅t,b⁆ = ⁅x,y⁆ := by
    have same : a (x⁻¹*t^2) = 1 := by
      rw [map_mul,map_inv,map_pow]
      exact (by decide : ∀ u v : Four, u ≠ 1 → u^2 = 1 → v^2 ≠ 1 → u⁻¹*v^2 = 1)
        _ _ ax ax2 odd
    have e : ⁅t^2,y⁆ = ⁅x,y⁆ := by
      have h : Fix (x⁻¹*t^2) (zpowers y) := by
        have le : zpowers y ≤ centralizer ({x⁻¹*t^2} : Set M) :=
          zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (comm _ same).symm)
        exact fun _ hu => mem_centralizer_singleton_iff.mp (le hu)
      simpa using fix_shift h x y (mem_zpowers y)
    rw [← e, sq t, mul_bracket t t y]
    change t*b*t⁻¹*b⁻¹ = t*b*t⁻¹*b
    rw [inv_eq_of_mul_eq_one_right (by rw [← sq]; exact b2)]
  have tval : ((⁅t,b⁆ : M) : P) = z⁻¹ := by
    rw [tx,map_commutatorElement M.subtype]
    have h := (l.scalar _ y.property _ hx).resolve_left
      (fun e => xy (Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp e)))
    rw [← h,commutatorElement_def,commutatorElement_def]
    group
  have eb (g : M) (h : a g ^ 2 = 1) : g*b = b*g := by
    rcases (by decide : ∀ u v : Four, u ≠ 1 → u^2 = 1 → v^2 = 1 → v = 1 ∨ u⁻¹*v = 1)
      _ _ ax ax2 h with e | e
    · exact bc g e
    have h' : Commute x b := Subtype.ext (mem_centralizer_iff.mp (l.n.1 hx) _ bn).symm
    have h'' : Commute (x⁻¹*g) b := bc _ (by rw [map_mul,map_inv]; exact e)
    simpa using (h'.mul_left h'').eq
  have one : OneImage (b : P) (M ⊓ N) := by
    apply oneImage_of_two _ z
    intro r hr
    let g : M := ⟨r,hr.1⟩
    by_cases h : a g ^ 2 = 1
    · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg M.subtype (eb g h).symm))
    right
    have e := eb (t⁻¹*g) (by
      rw [map_mul,map_inv]
      exact (by decide : ∀ u v : Four, u^2 ≠ 1 → v^2 ≠ 1 → (u⁻¹*v)^2 = 1) _ _ odd h)
    have v : ⁅g,b⁆ = ⁅t,b⁆ := by
      have k := mul_bracket t (t⁻¹*g) b
      rwa [mul_inv_cancel_left,commutatorElement_eq_one_iff_mul_comm.mpr e,mul_one,
        mul_inv_cancel,one_mul] at k
    have r' : ⁅r,(b : P)⁆ = z⁻¹ := by
      change ⁅M.subtype g,M.subtype b⁆ = _
      rw [← map_commutatorElement,v]; exact tval
    rw [← inv_inv z,← r',commutatorElement_def,commutatorElement_def]
    group
  apply l.outside
  have h := labels_le.mp (le_refl (K N)) _ _ l.s inf_le_right
    ((centerRule.inside_le _).trans inf_le_right) _ bn one _ ⟨t.property,tn⟩
  have v : ⁅(t : P),(b : P)⁆ = z⁻¹ := by
    rw [← map_commutatorElement M.subtype]; exact tval
  exact inv_mem_iff.mp (v ▸ flip_mem h)

private theorem smaller : ∃ T D : Subgroup P, Nat.card D < Nat.card N ∧
    Nonempty (LocalData T D z) := by
  let D := M ⊓ N
  let A := D.subgroupOf N
  let T := (A.map l.f.symm.toMonoidHom).map M.subtype
  have tm : T ≤ M := map_subtype_le _
  have mem (u : M) : (u : P) ∈ T ↔ (l.f u : P) ∈ M := by
    constructor
    · rintro ⟨a,⟨v,hv,rfl⟩,h⟩
      have e : l.f.symm v = u := M.subtype_injective h
      rw [← e,l.f.apply_symm_apply]
      exact (mem_subgroupOf.mp hv).1
    · intro h
      exact ⟨u,⟨l.f u,mem_subgroupOf.mpr ⟨h,(l.f u).property⟩,l.f.symm_apply_apply _⟩,rfl⟩
  let e : T ≃* D :=
    (((A.map l.f.symm.toMonoidHom).equivMapOfInjective M.subtype
      M.subtype_injective).symm.trans (l.f.symm.subgroupMap A).symm).trans
        (subgroupOfEquivOfLe (show D ≤ N from inf_le_right))
  have st : B D ≤ T := by
    intro s hs
    obtain ⟨u,hu,w,hw,rfl⟩ := (center_opt l.m l.n l.u l.w).2 _ hs
    apply T.mul_mem
    · let a : M := ⟨u,(mem_B.mp hu).1⟩
      exact (mem a).mpr (l.w ((rule_mem centerRule l.f a).mpr hu))
    · let a : M := ⟨w,l.w hw⟩
      exact (mem a).mpr (l.stays a hw)
  have td : B T ≤ D := by
    rw [← show L12.cent (B D) = D from cent_eq (dual l.s)]
    exact fun _ h => centralizer_le st (mem_B.mp h).2.2
  have pt : opt T (B T) := by
    refine ⟨fun _ h => (mem_B.mp h).2.2,?_⟩
    rw [Nat.card_congr e.toEquiv,centerRule.card_inside e]
    exact l.s.2
  obtain ⟨t,tn,odd⟩ := l.odd_D
  have proper : D < N := by
    refine ⟨inf_le_right, fun h => ?_⟩
    obtain ⟨v,hv⟩ := l.odd
    exact hv (by rw [(l.ker _).mpr (h v.property).1,one_pow])
  let i := inclusion (show D ≤ M from inf_le_left)
  let α := (l.α.comp l.f.toMonoidHom).comp i
  refine ⟨T,D,card_lt_of_lt proper,⟨⟨pt,l.s,td,st,e,α,fun u => (l.ker _).trans (mem (i u)).symm,
    ⟨⟨t,⟨t.property,tn⟩⟩,odd⟩,?_,fun _ hx _ hs => l.action (tm hx) hs,
    fun h => l.outside (Kmono inf_le_right h),?_⟩⟩⟩
  · intro a b
    exact ⟨tm (⁅a,b⁆ : T).property,l.bracket (inclusion tm a) (inclusion tm b)⟩
  intro x hx
  obtain ⟨y,hy,F,b,hf,he⟩ := l.pure (tm hx)
  let u : M := ⟨y,hy⟩
  have eu : l.α (l.f u) ^ 2 = 1 := by
    rw [← map_pow,← map_pow,show u ^ 2 = 1 from sq_sub.mpr (b.2.1 _ hf),map_one,map_one]
  obtain ⟨d,hd,eq⟩ : ∃ d : M, (d : P) ∈ N ∧ l.α (l.f d) = l.α (l.f u) := by
    rcases (by decide : ∀ v w : Four, v^2 ≠ 1 → w^2 = 1 → w = 1 ∨ v^2 = w)
      _ _ odd eu with h | h
    · exact ⟨1,by simp,by rw [map_one,map_one,h]⟩
    · exact ⟨t^2,by rw [Subgroup.coe_pow]; exact N.pow_mem tn _,by rw [map_pow,map_pow,h]⟩
  have ht : y*(d : P)⁻¹ ∈ T :=
    (mem (u*d⁻¹)).mpr ((l.ker _).mp (by rw [map_mul,map_inv,map_mul,map_inv,eq,mul_inv_cancel]))
  refine ⟨_,ht,d,⟨d.property,hd⟩,F,b,by rwa [inv_mul_cancel_right],?_,
    by rw [← mul_assoc]; exact N.mul_mem he (N.inv_mem hd)⟩
  exact M.mul_mem (M.inv_mem (tm hx)) (tm ht)

private theorem impossible : False := by
  let q (n : ℕ) := ∃ T D : Subgroup P, Nat.card D = n ∧ Nonempty (LocalData T D z)
  classical
  have h : ∃ n, q n := ⟨_,M,N,rfl,⟨l⟩⟩
  obtain ⟨T,D,e,⟨l'⟩⟩ := Nat.find_spec h
  obtain ⟨T',D',lt,el⟩ := l'.smaller
  exact Nat.find_min h (lt.trans_eq e) ⟨T',D',rfl,el⟩

end LocalData

variable {w : Witness P}

private theorem full_pair (allP : w.HP = ⊤)
    (cut : w.HP ⊓ X = cdH X) (mass : L12.mass (⊤ : Subgroup P) = L12.mass X) :
    opt X (cdK X) ∧ cdK (⊤ : Subgroup P) ≤ cdK X := by
  rw [allP,top_inf_eq] at cut
  have h := (L12.optimal X).1.comm
  have eq := (L12.optimal X).2
  rw [← cut] at h eq
  have p : opt X (cdK X) := ⟨h,eq.trans mass.symm⟩
  refine ⟨p,?_⟩
  rw [← cent_eq p]
  have hc := (L12.optimal (⊤ : Subgroup P)).1.comm
  change cdK ⊤ ≤ L12.cent w.HP at hc
  rw [allP] at hc
  exact hc.trans (centralizer_le le_top)

-- Squares of all five bottom groups come from the ambient bottom.
private theorem kernels (c : w.Branch 2 1) (allP : w.HP = ⊤) :
    opt w.M w.U ∧ opt w.N w.W ∧ ∀ G, w.Intermediate G → opt G (B G) := by
  let R := cdK (⊤ : Subgroup P)
  have hr : 1 ≤ w.r := by rw [c.rank.1]; decide
  obtain ⟨mn, hn⟩ := L12.restrict_kernel w c.rank
  obtain ⟨pn,kn⟩ := full_pair allP hn mn
  obtain ⟨pm,km⟩ := full_pair allP (L12.restrict_M w c.rank (by rw [allP, top_sup_eq])
    (by rw [allP, top_sup_eq])) (by
      rw [mn, ← (L12.optimal w.N).2, ← (L12.optimal w.M).2]
      exact (congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some)
        (CD.bottomRule.card_inside w.iso.some)).symm)
  have central : R ≤ L12.cent ⊤ := by
    rw [← allP]
    exact Stationary.kcomm _
  have idx : 4 ≤ R.relIndex w.W := by
    have le : R ⊓ w.W ≤ w.R := fun _ h =>
      mem_B.mpr ⟨mem_top _, (mem_B.mp h.2).2.1, central h.1⟩
    have cmp := relIndex_le_of_le_left le (rel_ne_zero _ w.W)
    rw [rel_inf_of_le le_rfl] at cmp
    have r := c.rank.1
    unfold Witness.r at r
    exact (show 4 ≤ w.R.relIndex w.W by
      simpa only [r] using Nat.pow_log_le_self 2 (rel_ne_zero w.R w.W)).trans cmp
  have span : R ⊔ w.W = cdK w.N := by
    apply eq_of_le_of_card_ge (sup_le kn (Stationary.centerK _))
    have eq := ((L12.optimal (⊤ : Subgroup P)).2.trans mn).trans (L12.optimal w.N).2.symm
    rw [allP, top_inf_eq] at hn
    change Nat.card w.HP * Nat.card R = Nat.card w.HN * Nat.card (cdK w.N) at eq
    rw [allP, card_top, ← hn, ← w.N.card_mul_index, w.indexN, mul_assoc] at eq
    have : R.Normal := CD.bottomRule.inside_normal _
    rw [← Stationary.card_idx (show R ≤ R ⊔ w.W from le_sup_left), relIndex_sup_left,
      ← Nat.eq_of_mul_eq_mul_left Nat.card_pos eq, mul_comm 4]
    exact Nat.mul_le_mul_left _ idx
  let A := squareOn CD.bottomRule
  have incl {X : Subgroup P} (h : R ≤ cdK X) : A.inside w.N ≤ A.inside X := by
    apply (squareOn_le _).mpr
    intro z hz
    change z ∈ cdK w.N at hz
    rw [← span] at hz
    have : w.W.Normal := centerRule.inside_normal _
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hz
    have comm : Commute y x := mem_centralizer_iff.mp (central hx) y (mem_top _)
    rw [comm.symm.mul_pow, (mem_B.mp hy).2.1, mul_one]
    exact (squareOn_le CD.bottomRule).mp le_rfl x (h hx)
  have zero : A.inside w.N = ⊥ := by
    apply common_zero w c.minimal A _ (Or.inr (incl km))
    intro G hg
    obtain ⟨mg, cut⟩ := L12.restrict_lines w c.rank hg
    refine le_antisymm ?_ (incl (full_pair allP cut mg).2)
    have sub := (Stationary.line_eq w c.toSafe hr hg).2.2.1
    exact (squareOn_le _).mpr fun x hx =>
      (squareOn_le CD.bottomRule).mp le_rfl x (sub hx)
  have el {X : Subgroup P} (p : opt X (cdK X)) (h : cdK X ≤ cdK w.N) : opt X (B X) := by
    have e : cdK X = B X := by
      refine le_antisymm ?_ (Stationary.centerK _)
      intro z hz
      have sq : z ^ 2 ∈ A.inside w.N := (squareOn_le CD.bottomRule).mp le_rfl _ (h hz)
      rw [zero, mem_bot] at sq
      exact mem_B.mpr ⟨CD.bottomRule.inside_le _ hz, sq, p.1 hz⟩
    rwa [← e]
  have n := el pn le_rfl
  refine ⟨⟨fun _ h => (mem_B.mp h).2.2,?_⟩,n,?_⟩
  · rw [Nat.card_congr w.iso.some.toEquiv,centerRule.card_inside w.iso.some]
    exact n.2
  intro G hg
  obtain ⟨mg,cut⟩ := L12.restrict_lines w c.rank hg
  exact el (full_pair allP cut mg).1 (Stationary.line_eq w c.toSafe hr hg).2.2.1

private theorem line (c : w.Branch 2 1) (allP : w.HP = ⊤)
    {G : Subgroup P} (hg : w.Intermediate G) : Stationary.Line w G := by
  have hr : 1 ≤ w.r := by rw [c.rank.1]; decide
  obtain ⟨eq, he, kl, span⟩ := Stationary.line_eq w c.toSafe hr hg
  have cut := (L12.restrict_lines w c.rank hg).2
  rw [allP, top_inf_eq] at cut
  have out : ¬ cdH G ≤ w.N := by rw [← cut]; exact hg.1.not_ge
  refine ⟨hg, he, kl, span, ?_, out, Stationary.line_gen w hg (CD.topRule.inside_le _) out⟩
  have card : Nat.card w.HN * w.N.relIndex (cdH G) = Nat.card (cdH G) := by
    rw [← he, ← inf_relIndex_right, Stationary.card_idx inf_le_right]
  change Nat.card (cdH G) * Nat.card (cdK G) = Nat.card w.HN * Nat.card (cdK w.N) at eq
  rw [← card, ← Stationary.card_idx kl, mul_right_comm, mul_assoc] at eq
  have idx := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq)
  rw [← idx, ← cut, (w.index_line hg).1]

private theorem unique_nonzero (size : Nat.card H ≤ 2) (hx : x ∈ H) (hy : y ∈ H)
    (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at size
  have small : (Finset.univ.erase (1 : H)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  exact congrArg H.subtype (Finset.card_le_one.mp small
    ⟨x,hx⟩ (Finset.mem_erase.mpr ⟨fun h => nx (congrArg H.subtype h), Finset.mem_univ _⟩)
    ⟨y,hy⟩ (Finset.mem_erase.mpr ⟨fun h => ny (congrArg H.subtype h), Finset.mem_univ _⟩))

private theorem moved_vector (p : opt w.N w.W) (q : opt X (B X))
    (inc : w.N ≤ X) (out : x ∉ X) :
    ∃ a ∈ w.W, a ∈ B X ∧ ⁅x,a⁆ ≠ 1 := by
  have le : B X ≤ w.W := by
    rw [← cent_eq p]
    exact q.1.trans (centralizer_le inc)
  by_contra! k
  apply out
  rw [← cent_eq (dual q)]
  exact mem_centralizer_iff.mpr fun a ha =>
    (commutatorElement_eq_one_iff_mul_comm.mp (k a (le ha) ha)).symm

-- Compare two directions by applying their product to vectors fixed
-- by just one of them. All three image lines must agree.
private theorem same_scalar (c : w.Branch 2 1) (allP : w.HP = ⊤)
    {a b : P} (ha : a ∈ w.W) (hb : b ∈ w.W)
    (nx : ⁅x,a⁆ ≠ 1) (ny : ⁅y,b⁆ ≠ 1) : ⁅x,a⁆ = ⁅y,b⁆ := by
  obtain ⟨_,p,q⟩ := kernels c allP
  have same {G : Subgroup P} (hg : w.Intermediate G) {u v r s : P}
      (gu : u ∈ G) (gv : v ∈ G) (hr : r ∈ w.W) (hs : s ∈ w.W)
      (nu : ⁅u,r⁆ ≠ 1) (nv : ⁅v,s⁆ ≠ 1) : ⁅u,r⁆ = ⁅v,s⁆ :=
    unique_nonzero (Stationary.line_bound (line c allP hg))
      (Escape.bracket gu hr) (Escape.bracket gv hs) nu nv
  obtain ⟨G,hg,xg⟩ := w.covered x
  obtain ⟨H,hh,yh⟩ := w.covered y
  by_cases yg : y ∈ G
  · exact same hg xg yg ha hb nx ny
  by_cases xh : x ∈ H
  · exact same hh xh yh ha hb nx ny
  obtain ⟨u,hu,ug,nu⟩ := moved_vector p (q G hg) hg.1.le yg
  obtain ⟨v,hv,vh,nv⟩ := moved_vector p (q H hh) hh.1.le xh
  have ev := fix_shift (show Fix y (B H) from fun r hr =>
    (mem_centralizer_iff.mp ((q H hh).1 hr) y yh).symm) x v vh
  have eu := fix_shift (show Fix x (B G) from fun r hr =>
    (mem_centralizer_iff.mp ((q G hg).1 hr) x xg).symm) y u ug
  obtain ⟨T,ht,t⟩ := w.covered (x*y)
  have t' : y*x ∈ T := by
    have e : x*y*⁅y⁻¹,x⁻¹⁆ = y*x := by rw [commutatorElement_def]; group
    rw [← e]
    exact T.mul_mem t (ht.1.le (Escape.old w _ _).2)
  calc
    _ = ⁅x,v⁆ := same hg xg xg ha hv nx nv
    _ = ⁅x*y,v⁆ := ev.symm
    _ = ⁅y*x,u⁆ := same ht t t' hv hu (by rwa [ev]) (by rwa [eu])
    _ = ⁅y,u⁆ := eu
    _ = _ := same hh yh yh hu hb nu ny

private theorem outside_scalar (c : w.Branch 2 1) (allP : w.HP = ⊤) :
    ∃ z : P, z ∉ K w.N ∧ ∀ x : P, ∀ a ∈ w.W, ⁅x,a⁆ = 1 ∨ ⁅x,a⁆ = z := by
  obtain ⟨_,p,_⟩ := kernels c allP
  have ext : ∃ y : P, ∃ b ∈ w.W, ⁅y,b⁆ ∉ K w.N := by
    by_contra! small
    have k := propagate p small
    have zero : K w.N = ⊥ := common_zero w c.minimal (labels (L12.mass (⊤ : Subgroup P)))
      (fun G hg => le_antisymm (k G) (Kmono hg.1.le)) (Or.inl (k w.M))
    obtain ⟨G,hg,_⟩ := w.covered 1
    apply hg.1.not_ge
    rw [← cent_eq (dual p)]
    exact fun x _ => mem_centralizer_iff.mpr fun a ha =>
      (commutatorElement_eq_one_iff_mul_comm.mp (mem_bot.mp (zero.le (small x a ha)))).symm
  obtain ⟨y,b,hb,ne⟩ := ext
  refine ⟨_,ne,fun x a ha => or_iff_not_imp_left.mpr fun nx =>
    same_scalar c allP ha hb nx (fun h => ne (h.symm ▸ one_mem _))⟩

private theorem localBest (b : Best ⊤ F) (h : F ≤ X) : Best X F :=
  ⟨h,b.2.1,fun A _ e => b.2.2 A le_top e⟩

-- If one line has no exterior maximum, its core is L(N), and so
-- are the cores of all lines. Replacing a maximum along a line
-- then forces every maximum of M to centralize W and lie in N.
private theorem exterior (c : w.Branch 2 1) (allP : w.HP = ⊤)
    {G : Subgroup P} (hg : w.Intermediate G) :
    ∃ F, Best G F ∧ ¬ F ≤ w.N := by
  obtain ⟨m,n,q⟩ := kernels c allP
  by_contra! none
  have ng : L w.N ≤ L G := fun _ hx => memL.mpr fun A ha =>
    memL.mp hx _ (localBest (global (q G hg) ha) (none A ha))
  have common (H : Subgroup P) (hh : w.Intermediate H) : L H = L w.N := by
    have le : L H ≤ L w.N := fun _ hx => memL.mpr fun A ha =>
      memL.mp hx _ (localBest (global n ha) (ha.1.trans hh.1.le))
    exact eq_of_le_of_card_ge le ((card_le_of_le ng).trans
      (Lcard (w.overIso G H hg.1 hg.2 hh.1 hh.2).some).le)
  have wl : w.W ≤ L w.N := by
    intro a ha
    obtain ⟨hn,sq,hc⟩ := mem_B.mp ha
    exact central_L hn sq fun x hx _ => mem_centralizer_iff.mp hc _ hx
  have nm : L w.N ≤ L w.M := by
    intro a ha
    apply memL.mpr
    intro F hf
    apply memL.mp ha F
    apply localBest (global m hf)
    intro x hx
    obtain ⟨H,hh,xh⟩ := w.covered x
    have b := (replace (q H hh) (global m hf)).1
    have bh := localBest b (sup_le inf_le_right (centerRule.inside_le H))
    rw [← cent_eq (dual n)]
    exact mem_centralizer_iff.mpr fun y hy =>
      b.2.1.comm (memL.mp ((common H hh).ge (wl hy)) _ bh) (mem_sup_left ⟨hx,xh⟩)
  have zero := common_zero w c.minimal core
    (by intro H hh; rw [core_eq,core_eq,common H hh])
    (Or.inr (by rw [core_eq,core_eq]; exact nm))
  rw [core_eq] at zero
  exact w.W_nontrivial c.full (eq_bot_iff.mpr (wl.trans zero.le))

private theorem hit (c : w.Branch 2 1) (allP : w.HP = ⊤) (x : P) (hx : x ∈ w.M) :
    ∃ y ∈ w.M, ∃ n ∈ w.N, ∃ F, Best ⊤ F ∧ y*n ∈ F ∧ x⁻¹*y ∈ w.N := by
  by_cases xn : x ∈ w.N
  · obtain ⟨F,b⟩ := exists_best (⊤ : Subgroup P)
    exact ⟨1,w.M.one_mem,1,w.N.one_mem,F,b,by simp,by simpa using w.N.inv_mem xn⟩
  obtain ⟨G,hg,xg⟩ := w.covered x
  obtain ⟨F,b,out⟩ := exterior c allP hg
  obtain ⟨u,hu,un⟩ := SetLike.not_le_iff_exists.mp out
  have k := Escape.pair_line hg (G.inv_mem xg) (b.1 hu) (mt inv_mem_iff.mp xn) un
  obtain ⟨y,hy,n,hn,rfl⟩ := mem_sup_of_normal_right.mp
    (show u ∈ w.M ⊔ w.N by rw [c.full]; exact mem_top _)
  exact ⟨y,hy,n,hn,F,global ((kernels c allP).2.2 G hg) b,hu,
    (w.N.mul_mem_cancel_right hn).mp (by rwa [mul_assoc])⟩

private theorem no_local (c : w.Branch 2 1) (allP : w.HP = ⊤) (f : w.M ≃* w.N) : False := by
  obtain ⟨m,n,_⟩ := kernels c allP
  obtain ⟨z,out,s⟩ := outside_scalar c allP
  obtain ⟨α,_,ker⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨t,ht,odd⟩ := w.square_outside c.full
  have u : w.U ≤ w.N := by
    rw [← cent_eq (dual n)]
    exact m.1.trans (centralizer_le (c.safe.trans inf_le_left))
  have l : LocalData w.M w.N z :=
    ⟨m,n,u,c.safe.trans inf_le_left,f,α.comp w.N.subtype,fun _ => ker _,
      ⟨⟨t,ht⟩,show α t ^ 2 ≠ 1 from by rw [← map_pow]; exact mt (ker _).mp odd⟩,
      fun a b => (Escape.old w (a : P) (b : P)).2,fun x _ => s x,out,hit c allP⟩
  exact l.impossible

end O3I

/-- [CLOSED-VERIFIED] L3/leaf_O3_I_na_draft.md §§1–5 and L3/leaf_O3_I_na_review.md: local induction. -/
theorem leaf_O3_I_na (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (full : w.transportedJoin f = w.N)
    (na : ¬ w.abelianD) : False := by
  exact O3I.no_local c allP f


end OMA.Sk163306
