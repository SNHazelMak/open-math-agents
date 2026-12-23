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

/-- [CLOSED-VERIFIED] L3/leaf_O3_I_na_draft.md §§1–5 and L3/leaf_O3_I_na_review.md: local induction. -/
theorem leaf_O3_I_na (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (full : w.transportedJoin f = w.N)
    (na : ¬ w.abelianD) : False := by
  sorry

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
  have same : cdK X = centralizer (X : Set P) := by
    apply eq_of_le_of_card_ge le
    have bd := (L12.pair_bound (X := ⊤) (A := X) (C := centralizer (X : Set P))
      ⟨le_top, le_top, le_rfl⟩).1
    rw [mass, ← eq] at bd
    exact Nat.le_of_mul_le_mul_left bd Nat.card_pos
  rw [same]
  have hc := (L12.optimal (⊤ : Subgroup P)).1.comm
  change cdK ⊤ ≤ centralizer (w.HP : Set P) at hc
  rw [allP] at hc
  exact hc.trans (centralizer_le (show (X : Set P) ⊆ ↑(⊤ : Subgroup P) from le_top))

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
  have zero : A.inside w.N = ⊥ := by
    apply Escape.common_zero w c.minimal A _ (Or.inr (incl km))
    intro G hg
    obtain ⟨mg, cut⟩ := L12.restrict_lines w c.rank hg
    refine le_antisymm ?_ (incl (bottom_inclusion allP cut mg))
    have sub := (Stationary.line_eq w c.toSafe hr hg).2.2.1
    exact (Escape.squareOn_le _).mpr fun x hx =>
      (Escape.squareOn_le CD.bottomRule).mp le_rfl x (sub hx)
  refine le_antisymm ?_ (Stationary.centerK _)
  rw [allP, top_inf_eq] at hn
  intro z hz
  have sq : z ^ 2 ∈ A.inside w.N := (Escape.squareOn_le CD.bottomRule).mp le_rfl _ hz
  rw [zero, mem_bot] at sq
  have comm := (L12.optimal w.N).1.comm
  change w.N = cdH w.N at hn
  rw [← hn] at comm
  exact mem_B.mpr ⟨CD.bottomRule.inside_le _ hz, sq, comm hz⟩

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
  have meet : w.U ⊓ w.W ≤ w.R := by
    have cent := L12.cent_join
      (show w.U ⊓ w.W ≤ L12.cent w.M from fun _ h => (mem_B.mp h.1).2.2)
      (show w.U ⊓ w.W ≤ L12.cent w.N from fun _ h => (mem_B.mp h.2).2.2)
    rw [c.full] at cent
    exact fun _ h => mem_B.mpr ⟨mem_top _, (mem_B.mp h.1).2.1, cent h⟩
  have cmp := relIndex_le_of_le_left meet (rel_ne_zero _ w.W)
  rw [rel_inf_of_le le_rfl] at cmp
  have r := c.rank.1
  unfold Witness.r at r
  have low : 4 ≤ w.U.relIndex w.W :=
    (show 4 ≤ w.R.relIndex w.W by
      simpa only [r] using Nat.pow_log_le_self 2 (rel_ne_zero w.R w.W)).trans cmp
  have : w.U.Normal := centerRule.inside_normal _
  have card : Nat.card w.U = Nat.card w.W := centerRule.card_inside w.iso.some
  rw [← Stationary.card_idx (show w.U ≤ w.U ⊔ w.W from le_sup_left), relIndex_sup_left, card]
  exact upper.trans (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ low)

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
  have ne : x * z * x⁻¹ ≠ 1 := by
    intro h
    exact e (by simpa [mul_assoc] using congrArg (fun a => x⁻¹ * a * x) h)
  have eq := Finset.card_le_one.mp small
    ⟨x*z*x⁻¹, Normal.conj_mem (inferInstance : H.Normal) z hz x⟩
    (Finset.mem_erase.mpr ⟨fun h => ne (congrArg H.subtype h), Finset.mem_univ _⟩)
    ⟨z, hz⟩ (Finset.mem_erase.mpr ⟨fun h => e (congrArg H.subtype h), Finset.mem_univ _⟩)
  exact mul_inv_eq_iff_eq_mul.mp (congrArg H.subtype eq)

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

private theorem central_D (c : w.Branch 2 1) (allP : w.HP = ⊤)
    (span : w.U ⊔ w.W = w.D) :
    Escape.El w.D ∧ ∀ g : P, ∀ z ∈ w.D, ⁅g,z⁆ ∈ w.U := by
  have : w.W.Normal := centerRule.inside_normal _
  have : w.U.Normal := centerRule.inside_normal _
  constructor
  · intro z hz
    rw [← span] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hz
    have com : Commute y x := mem_centralizer_iff.mp (mem_B.mp hx).2.2 _ (c.safe hy).1
    rw [com.symm.mul_pow, (mem_B.mp hx).2.1, (mem_B.mp hy).2.1, mul_one]
  intro g z hz
  obtain ⟨G, hg, gG⟩ := w.covered g
  have : G.Normal := normal_of_index_eq_two (w.index_line hg).2
  have small := small_central (Stationary.line_bound (line c allP hg))
  rw [← span] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hz
  have h : ⁅g,y⁆ ∈ w.W := Escape.norm_bracket w.W hy g
  have hu : ⁅g,y⁆ ∈ w.U := mem_B.mpr ⟨(c.safe h).1, (mem_B.mp h).2.1,
    centralizer_le (show (w.M : Set P) ⊆ ↑(⊤ : Subgroup P) from le_top)
      (small (Escape.bracket gG hy))⟩
  rw [Escape.bracket_mul]
  exact w.U.mul_mem (Escape.norm_bracket w.U hx g)
    ((centerRule.inside_normal w.M).conj_mem _ hu x)

private theorem exterior (w : Witness P) {a : P} (an : a ∈ w.N)
    (am : a ∉ w.M) (a2 : a ^ 2 = 1) {G : Subgroup P} (hg : w.Intermediate G) :
    ∃ g ∈ G, g ∉ w.N ∧ g ^ 2 = 1 := by
  obtain ⟨z, _, zn, z2⟩ := transfer_power w.iso.some.symm an am a2
  by_cases zg : z ∈ G
  · exact ⟨z, zg, zn, z2⟩
  obtain ⟨H, hh, zh⟩ := w.covered z
  obtain ⟨g, gg, gh, g2⟩ := transfer_power (w.overIso H G hh.1 hh.2 hg.1 hg.2).some zh zg z2
  exact ⟨g, gg, fun gn => gh (hh.1.le gn), g2⟩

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
    _ = 1 := by
      rw [map_mul, map_inv, (comm b _ hb).symm.inv_right.mul_pow, inv_pow, b2,
        ← map_pow, el _ hb, map_one, inv_one, mul_one]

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
  have a2 : (t ^ 2) ^ 2 = 1 := by
    have h : (y ^ 2) ^ 2 = 1 := Escape.sq_sub.mpr (by rw [Subgroup.coe_pow]; exact el _ hd)
    rw [← eq, ← Subgroup.coe_pow, ← map_pow, h, map_one, Subgroup.coe_one]
  have u := O3II.square_in_U w el central tn am a2 y.property
  apply am
  rw [← eq]
  exact (c.safe ((Escape.rule_mem centerRule f (y ^ 2)).mpr (by
    rw [Subgroup.coe_pow]; exact u))).1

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
      Escape.core.inside X = Escape.L (⊤ : Subgroup P) := by
    have inc (A : Subgroup P) (el : Escape.El A) : A ≤ X :=
      fun x hx => sub x (el x hx)
    rw [Escape.core_eq]
    ext x
    rw [Escape.memL, Escape.memL]
    exact ⟨fun h A a => h A ⟨inc A a.2.1, a.2.1, fun H _ e => a.2.2 H le_top e⟩,
      fun h A a => h A ⟨le_top, a.2.1, fun H _ e => a.2.2 H (inc H e) e⟩⟩
  have zero := Escape.common_zero w c.minimal Escape.core
    (fun H hh => (common H (fun x hx => hh.1.le (inn x hx))).trans (common w.N inn).symm)
    (Or.inl ((common w.M inm).trans (common w.N inn).symm).le)
  rw [Escape.core_eq] at zero
  apply w.W_nontrivial c.full
  apply bot_unique
  rw [← zero]
  intro z hz
  obtain ⟨zn, z2, fix⟩ := mem_B.mp hz
  exact Escape.central_L zn z2 (fun x hx _ => mem_centralizer_iff.mp fix x hx)

private theorem core_mem (f : w.M ≃* w.N) (x : w.M) :
    (x : P) ∈ w.transportCore f ↔ (x : P) ∈ w.N ∧ (f x : P) ∈ w.M := by
  constructor
  · rintro ⟨xd, y, hy, eq⟩
    have h : f.symm y = x := w.M.subtype_injective eq
    rw [← h, f.apply_symm_apply]
    exact ⟨h.symm ▸ xd.2, hy.1⟩
  · rintro ⟨xn, fm⟩
    exact ⟨⟨x.property, xn⟩, f x, ⟨fm, (f x).property⟩,
      congrArg w.M.subtype (f.symm_apply_apply x)⟩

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
  have hy : (v : P) ∉ w.transportCore f := by
    intro hv
    apply hx
    simpa [v, mul_assoc] using h.conj_mem _ hv g⁻¹
  have eq := (by decide : ∀ i j : Four, i ^ 2 = 1 → j ^ 2 = 1 →
    i ≠ 1 → j ≠ 1 → i = j) (b v) (b u) (even v yd.2) (even u xd.2)
      (mt (mem v yd.2).mpr hy) (mt (mem u xd.2).mpr hx)
  exact (mem (v * u⁻¹) (w.N.mul_mem yd.2 (w.N.inv_mem xd.2))).mpr
    (by rw [map_mul, map_inv, eq, mul_inv_cancel])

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
  have even (g : P) (gm : g ∉ w.M) (g2 : g ^ 2 = 1) : g * t ^ 2 ∈ w.M := by
    rw [← ka, map_mul, map_pow]
    exact (by decide : ∀ i j : Four, i ≠ 1 → i ^ 2 = 1 → j ^ 2 ≠ 1 → i * j ^ 2 = 1)
      (a g) (a t) (mt (ka _).mp gm) (by rw [← map_pow, g2, map_one])
      (by rw [← map_pow]; exact mt (ka _).mp tm)
  obtain ⟨G, hg, xg⟩ := w.covered x
  obtain ⟨g, gg, gn, g2⟩ := exterior_min c hg
  have n := Escape.pair_line hg xg gg xn gn
  change π x ^ 2 = (π (t ^ 2) ^ 2)⁻¹
  by_cases gm : g ∈ w.M
  · obtain ⟨u, un, um, u2⟩ := transfer_power w.iso.some gm gn g2
    have eq := sqD _ ⟨even u um u2, w.N.mul_mem un (w.N.pow_mem tn 2)⟩
    rw [map_mul, (commA u).mul_pow, ← map_pow, u2, map_one, one_mul] at eq
    rw [cancel g ⟨w.M.mul_mem xm gm, n⟩, ← map_pow, g2, map_one, eq]
  · have d : x * (g * t ^ 2) ∈ w.D :=
      ⟨w.M.mul_mem xm (even g gm g2), by rw [← mul_assoc]; exact w.N.mul_mem n (w.N.pow_mem tn 2)⟩
    rw [cancel _ d, map_mul, (commA g).mul_pow, ← map_pow, g2, map_one, one_mul]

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
  have odd (y : w.M) (yn : (y : P) ∉ w.N) : b y ^ 2 ≠ 1 := by
    intro eq
    apply nonzero
    have same : π x ^ 2 = π y ^ 2 :=
      (O3II.uniform_square c.toSafe J central tn tm x.property xn).trans
        (O3II.uniform_square c.toSafe J central tn tm y.property yn).symm
    rw [same, ← map_pow, ← Subgroup.coe_pow]
    apply (ker _).mpr
    apply (O3II.core_mem f (y ^ 2)).mpr
    constructor
    · rw [Subgroup.coe_pow, ← kk, map_pow]
      exact (by decide : ∀ z : Klein, z ^ 2 = 1) _
    · rw [map_pow, Subgroup.coe_pow, ← ka, map_pow]
      exact eq
  -- Two distinct nonzero directions and their product cannot all map
  -- to generators of the cyclic quotient.
  obtain ⟨G, hg, xg⟩ := w.covered x
  have out : ¬ w.M ≤ G := fun le => hg.2.not_ge (c.full ▸ sup_le le hg.1.le)
  obtain ⟨y, ym, yg⟩ := SetLike.not_le_iff_exists.mp out
  let z : w.M := ⟨y, ym⟩
  have zn : (z : P) ∉ w.N := fun h => yg (hg.1.le h)
  have xzn : ((x * z : w.M) : P) ∉ w.N :=
    fun h => yg ((G.mul_mem_cancel_left xg).mp (hg.1.le h))
  apply odd (x * z) xzn
  rw [map_mul]
  exact (by decide : ∀ u v : Four, u ^ 2 ≠ 1 → v ^ 2 ≠ 1 → (u * v) ^ 2 = 1)
    _ _ (odd x xn) (odd z zn)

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
    have eq : X = L12.cent (B X) := by
      apply eq_of_le_of_card_ge le
      have bd := (L12.pair_bound (X := ⊤) (A := B X) (C := L12.cent (B X))
        ⟨le_top,le_top,le_rfl⟩).1
      rw [← e, mul_comm (Nat.card X)] at bd
      exact Nat.le_of_mul_le_mul_left bd Nat.card_pos
    exact ⟨fun h => eq.ge (mem_centralizer_iff.mpr h),
      fun h => mem_centralizer_iff.mp (le h)⟩
  have cw := cp _ mass
  have cu := cp w.M ((congrArg₂ (· * ·) (Nat.card_congr w.iso.some.toEquiv)
    (centerRule.card_inside w.iso.some)).trans mass)
  refine ⟨c, cu, cw, sup_le ?_ ?_⟩
  · intro a ha
    have h := mem_B.mp ha
    refine mem_B.mpr ⟨⟨h.1, (cw a).mp ?_⟩, h.2.1, centralizer_le
      (show w.D ≤ w.M from inf_le_left) h.2.2⟩
    exact fun _ hb => mem_centralizer_iff.mp h.2.2 _ (c.safe hb).1
  · exact fun _ ha => mem_B.mpr ⟨c.safe ha, (mem_B.mp ha).2.1,
      centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp ha).2.2⟩

private theorem Data.sl (d : Data w) : S w ≤ L w.D :=
  fun _ h => central_L (mem_B.mp (d.sub h)).1 (mem_B.mp (d.sub h)).2.1
    (fun _ ha _ => mem_centralizer_iff.mp (mem_B.mp (d.sub h)).2.2 _ ha)

private theorem Data.sd (d : Data w) : S w ≤ w.D := d.sl.trans (Lle _)

private theorem Data.cs (d : Data w) (x : P) : Fix x (S w) ↔ x ∈ w.D := by
  refine ⟨fun h => ⟨(d.cu _).mp (fun _ ha => h _ (mem_sup_left ha)),
    (d.cw _).mp (fun _ ha => h _ (mem_sup_right ha))⟩, ?_⟩
  exact fun hx _ ha => (mem_centralizer_iff.mp (mem_B.mp (d.sub ha)).2.2 _ hx).symm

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
  have ex : ∃ y : w.M, p y ^ 2 ≠ 1 ∧ (y : P) ∉ G := by
    by_cases hu : p u ^ 2 = 1
    · exact ⟨u*x, by rw [map_mul,mul_pow,hu,one_mul]; exact odd,
        fun h => out ((G.mul_mem_cancel_right xg).mp h)⟩
    exact ⟨u,hu,out⟩
  obtain ⟨y,hy,yo⟩ := ex
  obtain ⟨H,hh,yh⟩ := line y hy
  exact ⟨G,H,hg,hh,y,yh,yo⟩

private theorem Off.thin (h : Off w G) : Thin w G := by
  intro A ha e x hx xd y hy yd
  have out (a : P) (aa : a ∈ A) (ad : a ∉ w.D) : a ∉ w.M :=
    fun am => ad ⟨am,h.2 _ (ha aa) (e _ aa) am⟩
  have m := product_D w (out x hx xd) (out y hy yd) (e _ hx) (e _ hy)
  exact ⟨m,h.2 _ (ha (A.mul_mem hx hy)) (e _ (A.mul_mem hx hy)) m⟩

private theorem thinN (w : Witness P) : Thin w w.N :=
  fun A ha e x hx xd y hy yd => ⟨product_D w (fun h => xd ⟨h,ha hx⟩)
    (fun h => yd ⟨h,ha hy⟩) (e _ hx) (e _ hy),ha (A.mul_mem hx hy)⟩

private def EqualMax (w : Witness P) (X : Subgroup P) :=
  w.D ≤ X ∧ ∀ A, Best w.D A → Best X A

private theorem EqualMax.cut (e : EqualMax w X) : L X ≤ L w.D :=
  fun _ h => memL.mpr (fun A ha => memL.mp h A (e.2 A ha))

private theorem EqualMax.iso (e : EqualMax w X) (le : w.D ≤ Y) (i : X ≃* Y) :
    EqualMax w Y := by
  obtain ⟨B,hb⟩ := exists_best Y
  exact ⟨le,fun A ha => ⟨ha.1.trans le, ha.2.1,
    fun K hk ek => (hb.2.2 K hk ek).trans_eq (best_iso i.symm hb (e.2 A ha))⟩⟩

private theorem EqualMax.small (e : EqualMax w X) (ha : Best X A) (le : A ≤ w.D) :
    Best w.D A := ⟨le,ha.2.1,fun _ h => ha.2.2 _ (h.trans e.1)⟩

private theorem enlarge (d : Data w) (ha : El A) (hs : y ∈ S w)
    (hy : y ∉ A) :
    ∃ T : Subgroup P, T ≤ w.D ∧ El T ∧ Nat.card T = 2 * Nat.card ↥(A ⊓ w.D) ∧
      ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*y ∈ A ⊓ w.D := by
  obtain ⟨T,ht,sz,mem⟩ := extend (A := A ⊓ w.D) (fun _ h => ha _ h.1)
    (mem_B.mp (d.sub hs)).2.1 (fun _ h => mem_centralizer_iff.mp
      (mem_B.mp (d.sub hs)).2.2 _ h.2) (fun h => hy h.1)
  exact ⟨T,fun b hb => ((mem b).mp hb).elim (fun h => h.2)
    (fun h => (w.D.mul_mem_cancel_right (d.sd hs)).mp h.2),ht,sz,mem⟩

private theorem equalMax (d : Data w) (t : Thin w X) (le : w.D ≤ X) :
    EqualMax w X := by
  refine ⟨le,fun H h => ⟨h.1.trans le,h.2.1,?_⟩⟩
  intro A ax ea
  by_cases sa : S w ≤ A
  · exact h.2.2 _ (fun a ha => (d.cs _).mp (fun _ hs => ea.comm (sa hs) ha)) ea
  obtain ⟨s,hs,out⟩ := SetLike.not_le_iff_exists.mp sa
  obtain ⟨T,td,et,sz,_⟩ := enlarge d ea hs out
  exact (t.bound ax ea).trans (sz.ge.trans (h.2.2 T td et))

private theorem EqualMax.no_exit (e : EqualMax w X)
    (h : ∀ A, Best X A → A ≤ w.D) : L X = L w.D :=
  le_antisymm e.cut fun _ hl =>
    memL.mpr fun A ha => memL.mp hl A (e.small ha (h A ha))

private theorem EqualMax.exit (e : EqualMax w X) (h : L X ≠ L w.D) :
    ∃ A, Best X A ∧ ∃ x ∈ A, x ∉ w.D := by
  by_contra! hn
  exact h (e.no_exit (fun A ha _ hx => hn A ha _ hx))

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
    have ax : A ≤ H := by
      intro b ab
      have red (x : P) (xa : x ∈ A) (xg : x ∈ G) : x ∈ w.N :=
        off.2 x xg (ha.2.1 _ xa) (ha.1 xa)
      rcases split2 hg (fun h => an (red _ aa h)) b with h | h
      · exact hh.1.le (red _ ab h)
      · exact (H.mul_mem_cancel_right ah).mp (hh.1.le (red _ (A.mul_mem ab aa) h))
    obtain ⟨T,ht⟩ := exists_best w.D
    have eh := e.iso (inf_le_right.trans hh.1.le) (w.overIso G H hg.1 hg.2 hh.1 hh.2).some
    have best : Best H A := ⟨ax,ha.2.1, fun K hk ek =>
      ((eh.2 T ht).2.2 K hk ek).trans (ha.2.2 T (em.2 T ht).1 ht.2.1)⟩
    exact fun _ hw => ha.2.1.comm (memL.mp ((common H hh).ge (wl hw)) A best) aa)
  have zero := common_zero w d.c.minimal core (fun H hh => by
    rw [core_eq,core_eq,common H hh]) (Or.inr (by rw [core_eq,core_eq,me]; exact en.cut))
  rw [core_eq] at zero
  exact w.W_nontrivial d.c.full (eq_bot_iff.mpr (wl.trans zero.le))

private def Single (z x : P) (A : Subgroup P) := ∀ a ∈ A, ⁅x,a⁆ = 1 ∨ ⁅x,a⁆ = z

private theorem Single.mul (hz : z ∈ w.R) (h : Single z x A) (k : Single z y A) :
    Single z (x*y) A := by
  intro a ha
  rw [mul_bracket]
  rcases k a ha with e | e
  · rw [e,mul_one,mul_inv_cancel,one_mul]
    exact h a ha
  rw [e,reduced (mem_centralizer_iff.mp (mem_B.mp hz).2.2 _ (mem_top _))]
  rcases h a ha with j | j
  · exact Or.inr (by rw [j,mul_one])
  exact Or.inl (by rw [j,← sq,(mem_B.mp hz).2.1])

private theorem single_fix (z : P) (h : Fix x A) : Single z x A :=
  fun _ ha => Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (h _ ha).symm)

private theorem moved (h : ¬ Fix x A) : ∃ a ∈ A, ⁅x,a⁆ ≠ 1 := by
  by_contra! no
  exact h (fun a ha => (commutatorElement_eq_one_iff_mul_comm.mp (no _ ha)).symm)

private theorem replace (d : Data w) (t : Thin w X) (e : EqualMax w X)
    (ha : Best X A) (hs : y ∈ S w) (out : y ∉ A) :
    ∃ T, Best w.D T ∧ ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*y ∈ A ⊓ w.D := by
  obtain ⟨T,td,et,sz,mem⟩ := enlarge d ha.2.1 hs out
  exact ⟨T,⟨td,et,fun K hk ek =>
    (ha.2.2 K (hk.trans e.1) ek).trans ((t.bound ha.1 ha.2.1).trans_eq sz.symm)⟩,mem⟩

private theorem action (d : Data w) (t : Thin w X) (e : EqualMax w X)
    (ha : Best X A) (hx : x ∈ A) (hs : y ∈ S w) (ne : ⁅x,y⁆ ≠ 1) :
    Single ⁅x,y⁆ x (L w.D) := by
  obtain ⟨T,ht,mem⟩ := replace d t e ha hs
    (fun h => ne (commutatorElement_eq_one_iff_mul_comm.mpr (ha.2.1.comm hx h)))
  intro b hb
  rcases (mem _).mp (memL.mp hb T ht) with h | h
  · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (ha.2.1.comm hx h.1))
  have eb : y * b = b * y := (Lel _).comm (d.sl hs) hb
  have eq : y * (b * y) = b := by rw [← mul_assoc,eb,mul_assoc,← sq,Lel _ _ (d.sl hs),mul_one]
  right
  conv_lhs => rw [← eq]
  rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (ha.2.1.comm hx h.1),
    mul_one,mul_inv_cancel,mul_one]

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
  have eq' : x * ⁅x,a⁆ * x⁻¹ = ⁅x,a⁆ := by
    conv_rhs => rw [eq]
    simp only [commutatorElement_def]
    group
  symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [sq,mul_bracket,eq',← sq]
  exact el _ (norm_bracket _ ha x)

private structure Mixed (w : Witness P) (a : P) : Prop where
  am : a ∉ w.M
  an : a ∉ w.N
  sq : a ^ 2 = 1
  single : ∀ u ∈ w.U, ⁅a,u⁆ ≠ 1 → Single ⁅a,u⁆ a (L w.D)

private theorem mixed (d : Data w) (off : Off w G) (en : EqualMax w w.N)
    (em : EqualMax w w.M) : ∃ a ∈ G, Mixed w a := by
  have e := equalMax d off.thin (inf_le_right.trans off.1.1.le)
  obtain ⟨A,hA,a,ha,an⟩ := e.hit d off en em
  exact ⟨a,hA.1 ha,fun h => an (off.2 _ (hA.1 ha) (hA.2.1 _ ha) h),an,hA.2.1 _ ha,
    fun _ hu ne => action d off.thin e hA ha (mem_sup_left hu) ne⟩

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
  have line (x : P) (hx : x ∈ G) : Single z x w.W := by
    by_cases xn : x ∈ w.N
    · exact single_fix _ ((d.cw _).mpr xn)
    have k := (d.cw _).mpr (pair_line hg ag hx ma.an xn)
    intro l hl
    have e := sa l (d.sl (mem_sup_right hl))
    rw [← fix_shift k a _ hl,← mul_assoc,← sq,ma.sq,one_mul] at e
    exact e
  refine ⟨z,⟨ne,cr,eu,?_⟩,sa,sb⟩
  intro x
  rcases split2 hg bg x with h | h
  · exact line _ h
  have t := Single.mul cr (line _ h) (show Single z b w.W from
    fun _ hl => sb _ (d.sl (mem_sup_right hl)))
  rwa [mul_assoc,← sq,mb.sq,mul_one] at t

private theorem Scalar.es (r : Scalar w z) (h : x ^ 2 ∈ w.M) : Single z x (S w) := by
  have : w.W.Normal := centerRule.inside_normal _
  intro s hs
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_right.mp hs
  rw [bracket_mul]
  rcases r.ew x v hv with t | t
  · rw [t,mul_one,mul_inv_cancel,mul_one]
    exact r.eu x h _ hu
  rw [t,reduced (mem_centralizer_iff.mp (mem_B.mp r.central).2.2 _ (mem_top _))]
  rcases r.eu x h u hu with k | k
  · exact Or.inr (by rw [k,one_mul])
  exact Or.inl (by rw [k,← sq,(mem_B.mp r.central).2.1])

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
  have inj : Function.Injective g := by
    intro x y he
    have h := hg x
    rw [he] at h
    rcases h with h | h <;> rcases hg y with k | k
    · exact fi (h.symm.trans k)
    · exact (off y ((h.symm.trans k) ▸ fn x)).elim
    · exact (off x ((k.symm.trans h) ▸ fn y)).elim
    · exact fi (mul_left_cancel (h.symm.trans k))
  let v : T := ⟨⟨a*b,product_D w ma.am mb.am ma.sq mb.sq⟩,oneImage_of_two _ _ (sa.mul r.central sb)⟩
  obtain ⟨t,he⟩ := Finite.surjective_of_injective inj v
  have h := hg t
  rw [he] at h
  change a*b = F t ∨ a*b = a * F t at h
  exact h.elim (fun k => ab (k.symm ▸ fn t)) (fun k => mb.an ((mul_left_cancel k).symm ▸ fn t))

-- Package the centralizer squares and the rank-one labels in one rule.
private def Qual (x : P) (A : Subgroup P) :=
  OneImage x A ∧ (x ^ 2 = 1 ∨ Fix x A)

private theorem qual_map {Q : Type} [Group Q] [Finite Q] (f : P →* Q)
    (hf : Function.Injective f) : Qual (f x) (A.map f) ↔ Qual x A := by
  constructor
  · rintro ⟨o,h|h⟩
    · exact ⟨OneImage.pull f hf o,Or.inl (hf (by rw [map_pow,h,map_one]))⟩
    refine ⟨OneImage.pull f hf o,Or.inr ?_⟩
    intro a ha
    exact hf (by rw [map_mul,map_mul,h _ (mem_map_of_mem f ha)])
  · rintro ⟨o,h|h⟩
    · exact ⟨o.map f,Or.inl (by rw [← map_pow,h,map_one])⟩
    refine ⟨o.map f,Or.inr ?_⟩
    rintro _ ⟨a,ha,rfl⟩
    rw [← map_mul,← map_mul,h a ha]

private def labelSet (P : Type) [Group P] [Finite P] : Set P :=
  {v | ∃ A, Best ⊤ A ∧ ∃ x : P, Qual x A ∧ (x^2 = v ∨ ∃ y ∈ A, ⁅x,y⁆ = v)}

private theorem label_iso {Q : Type} [Group Q] [Finite Q] (f : P ≃* Q)
    (h : x ∈ labelSet P) : f x ∈ labelSet Q := by
  obtain ⟨A,ha,u,qu,h⟩ := h
  refine ⟨_,top_best_iso f ha,_,(qual_map f.toMonoidHom f.injective).mpr qu,?_⟩
  rcases h with rfl | ⟨v,hv,rfl⟩
  · exact Or.inl (map_pow f _ _).symm
  · exact Or.inr ⟨_,mem_map_of_mem _ hv,(map_commutatorElement f _ _).symm⟩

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
    x ^ 2 ∈ Y ∧ ∀ y ∈ A, ⁅x,y⁆ ∈ Y := by
  change (closure (labelSet X)).map X.subtype ≤ Y ↔ _
  rw [map_le_iff_le_comap,closure_le]
  constructor
  · intro h A ha x hx q
    let u : X := ⟨x,hx⟩
    have b : Best ⊤ (A.subgroupOf X) := (top_best _).mpr (by
      rw [map_subgroupOf_eq_of_le ha.1]; exact ha)
    have qu : Qual u (A.subgroupOf X) := (qual_map X.subtype X.subtype_injective).mp
      (by rw [map_subgroupOf_eq_of_le ha.1]; exact q)
    constructor
    · change X.subtype u ^ 2 ∈ Y
      rw [← map_pow]
      exact h (show u^2 ∈ labelSet X from ⟨_,b,u,qu,Or.inl rfl⟩)
    intro y hy
    let v : X := ⟨y,ha.1 hy⟩
    change ⁅X.subtype u,X.subtype v⁆ ∈ Y
    rw [← map_commutatorElement]
    exact h (show ⁅u,v⁆ ∈ labelSet X from ⟨_,b,u,qu,Or.inr ⟨v,hy,rfl⟩⟩)
  · rintro h _ ⟨A,ha,u,q,hv⟩
    have k := h _ ((top_best _).mp ha) _ u.property
      ((qual_map X.subtype X.subtype_injective).mpr q)
    rcases hv with rfl | ⟨v,hv,rfl⟩
    · exact mem_comap.mpr (by rw [map_pow]; exact k.1)
    · exact mem_comap.mpr (by rw [map_commutatorElement]; exact k.2 _ (mem_map_of_mem _ hv))

private theorem labels_mono (e : EqualMax w X) : labels.inside w.D ≤ labels.inside X :=
  labels_le.mpr fun A ha _ hx q => labels_le.mp le_rfl A (e.2 A ha) _ (e.1 hx) q

private theorem flip_single (h : ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = z) (zz : z ^ 2 = 1) :
    ⁅y,x⁆ = 1 ∨ ⁅y,x⁆ = z := by
  have e : ⁅y,x⁆ = ⁅x,y⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
  rw [e]
  exact h.imp (fun k => by rw [k,inv_one]) (fun k => by
    rw [k]; exact inv_eq_of_mul_eq_one_right (by rw [← sq,zz]))

private theorem lower (d : Data w) (r : Scalar w z) (e : EqualMax w X)
    (out : L X ≠ L w.D) : z ∈ labels.inside X := by
  obtain ⟨A,ha,a,aa,ad⟩ := e.exit out
  obtain ⟨s,hs,ne⟩ := moved (mt (d.cs a).mp ad)
  have single : Single z s A := fun _ hb => flip_single
    (r.es (by rw [ha.2.1 _ hb]; exact w.M.one_mem) _ hs) (mem_B.mp r.central).2.1
  have q : Qual s A := ⟨oneImage_of_two _ _ single,Or.inl (Lel _ _ (d.sl hs))⟩
  have k := (labels_le.mp le_rfl A ha s (e.1 (d.sd hs)) q).2 _ aa
  rwa [(single _ aa).resolve_left (fun h =>
    ne (commutatorElement_eq_one_iff_mul_comm.mpr
      (commutatorElement_eq_one_iff_mul_comm.mp h).symm))] at k

private theorem max_mem (ha : Best X A) (hx : x ∈ X) (sqx : x^2 = 1) (fx : Fix x A) :
    x ∈ A := by
  by_contra no
  obtain ⟨T,et,sz,m⟩ := extend ha.2.1 sqx fx no
  have le : T ≤ X := fun _ h => ((m _).mp h).elim (fun j => ha.1 j)
    (fun j => (X.mul_mem_cancel_right hx).mp (ha.1 j))
  have := ha.2.2 _ le et
  have : 0 < Nat.card A := Nat.card_pos
  omega

private theorem same_comm (h : y⁻¹*b ∈ A) (f : Fix x A) :
    ⁅x,b⁆ = ⁅x,y⁆ := by
  conv_lhs => rw [← mul_inv_cancel_left y b]
  rw [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (f _ h).symm,
    mul_one,mul_inv_cancel,mul_one]

private structure Cut (w : Witness P) (A T : Subgroup P) (s : P) : Prop where
  best : Best w.D T
  hs : s ∈ S w
  out : s ∉ A
  mem : ∀ b, b ∈ T ↔ b ∈ A ⊓ w.D ∨ b*s ∈ A ⊓ w.D

variable {T : Subgroup P} {s : P}

private theorem Cut.reduce (c : Cut w A T s) (d : Data w) (fx : Fix x (A ⊓ S w)) :
    Single ⁅x,s⁆ x (S w) := by
  intro l hl
  rcases (c.mem _).mp (memL.mp (d.sl hl) T c.best) with h | h
  · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr (fx _ ⟨h.1,hl⟩).symm)
  refine Or.inr (same_comm ?_ fx)
  rw [inv_eq_of_mul_eq_one_right (show s*s = 1 by rw [← sq]; exact Lel _ _ (d.sl c.hs)),
    (Lel _).comm (d.sl c.hs) (d.sl hl)]
  exact ⟨h.1,(S w).mul_mem hl c.hs⟩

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
  have one : ⁅x*a,s⁆ = 1 := by
    rw [mul_bracket,az,xz,reduced (mem_centralizer_iff.mp (mem_B.mp r.central).2.2 _ (mem_top _)),
      ← sq,(mem_B.mp r.central).2.1]
  exact ⟨a,aa,(d.cs _).mp (fun _ hl => (commutatorElement_eq_one_iff_mul_comm.mp
    ((c.reduce d fix _ hl).elim id (fun k => k.trans one))).symm)⟩

private theorem Cut.restrict (c : Cut w A T s) (d : Data w) (ha : Best X A)
    (aa : a ∈ A) (m : x*a ∈ w.D) (y : P) (hy : y ∈ T) :
    ∃ b ∈ A ⊓ w.D, ⁅x*a,y⁆ = ⁅x,b⁆ := by
  have same (b : P) (hb : b ∈ A) : ⁅x*a,b⁆ = ⁅x,b⁆ :=
    fix_shift (show Fix a A from fun _ h => ha.2.1.comm h aa) _ _ hb
  rcases (c.mem _).mp hy with h | h
  · exact ⟨y,h,same _ h.1⟩
  refine ⟨y*s,h,?_⟩
  have eq := same _ h.1
  rwa [bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr ((d.cs _).mpr m _ c.hs).symm,
    mul_one,mul_inv_cancel,mul_one] at eq

private theorem Cut.rule (c : Cut w A T s) (d : Data w) (ha : Best X A)
    (aa : a ∈ A) (m : x*a ∈ w.D) (o : OneImage x A)
    (h : (x*a)^2 = 1 ∨ Fix x (A ⊓ w.D)) :
    (x*a)^2 ∈ labels.inside w.D ∧ ∀ b ∈ A ⊓ w.D, ⁅x,b⁆ ∈ labels.inside w.D := by
  have q : Qual (x*a) T := by
    constructor
    · intro u hu v hv
      obtain ⟨b,hb,eb⟩ := c.restrict d ha aa m u hu
      obtain ⟨l,hl,el⟩ := c.restrict d ha aa m v hv
      rw [eb,el]
      exact o _ hb.1 _ hl.1
    refine h.imp_right ?_
    intro f y hy
    obtain ⟨b,hb,eq⟩ := c.restrict d ha aa m y hy
    exact (commutatorElement_eq_one_iff_mul_comm.mp
      (eq.trans (commutatorElement_eq_one_iff_mul_comm.mpr (f _ hb).symm))).symm
  have k := labels_le.mp le_rfl T c.best _ m q
  refine ⟨k.1,fun b hb => ?_⟩
  rw [← fix_shift (show Fix a A from fun _ h => ha.2.1.comm h aa) x _ hb.1]
  exact k.2 b ((c.mem b).mpr (Or.inl hb))

private theorem commute_diff (ab : Commute a b) (h : ⁅x,a⁆ = ⁅x,b⁆) : Commute x (a*b⁻¹) := by
  have e : a*x⁻¹*a⁻¹ = b*x⁻¹*b⁻¹ := by
    simpa [commutatorElement_def,mul_assoc] using congrArg (x⁻¹ * ·) h
  have j : Commute x⁻¹ (b⁻¹*a) := by
    change x⁻¹ * (b⁻¹*a) = (b⁻¹*a) * x⁻¹
    simpa [mul_assoc] using (congrArg (fun t => b⁻¹*t*a) e).symm
  rw [ab.inv_right.eq]
  simpa using j.inv_left

private theorem via_image (o : OneImage x A) (ha : a ∈ A) (ne : ⁅x,a⁆ ≠ 1)
    (mem : ⁅x,a⁆ ∈ Y) : ∀ y ∈ A, ⁅x,y⁆ ∈ Y := by
  intro y hy
  rcases o y hy a ha with h|h|h
  · rw [h]; exact Y.one_mem
  · exact (ne h).elim
  · rwa [h]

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
  · have sqt : (x*a)^2 = 1 := by
      rw [(show Commute x a from commutatorElement_eq_one_iff_mul_comm.mp ne).mul_pow,
        x2,ha.2.1 _ aa,mul_one]
    exact sub ((c.rule d ha aa m o (Or.inl sqt)).2 _ hb)
  have comm := commute_diff (show Commute a b from ha.2.1.comm aa hb.1)
    (((o a aa b hb.1).resolve_left ne).resolve_left nb)
  have j := A.mul_mem aa (A.inv_mem hb.1)
  have mem : x*(a*b⁻¹) ∈ w.D := by rw [← mul_assoc]; exact w.D.mul_mem m (w.D.inv_mem hb.2)
  have sqt : (x*(a*b⁻¹))^2 = 1 := by rw [comm.mul_pow,x2,ha.2.1 _ j,mul_one]
  exact sub ((c.rule d ha j mem o (Or.inl sqt)).2 _ hb)

private theorem upper (d : Data w) (r : Scalar w z) (t : Thin w X) (e : EqualMax w X)
    (sub : labels.inside w.D ≤ Y) (zy : z ∈ Y) : labels.inside X ≤ Y := by
  apply labels_le.mpr
  intro A ha x hx q
  by_cases fx : Fix x (A ⊓ S w)
  · by_cases h : S w ≤ A
    · have xd := (d.cs _).mp (fun _ l => fx _ ⟨h l,l⟩)
      have ad : A ≤ w.D := fun _ l => (d.cs _).mp (fun _ hs => ha.2.1.comm (h hs) l)
      exact labels_le.mp sub A (e.small ha ad) x xd q
    obtain ⟨s,hs,so⟩ := SetLike.not_le_iff_exists.mp h
    obtain ⟨T,ht,mem⟩ := replace d t e ha hs so
    have cut : Cut w A T s := ⟨ht,hs,so,mem⟩
    obtain ⟨a,aa,m⟩ := cut.correct d r ha e fx
    rcases q.2 with x2 | f
    · exact ⟨by rw [x2]; exact Y.one_mem,cut.involution d r ha aa m q.1 x2 sub zy⟩
    have k := sub (cut.rule d ha aa m q.1 (Or.inr (fun _ h => f _ h.1))).1
    rw [(show Commute x a from (f _ aa).symm).mul_pow,ha.2.1 _ aa,mul_one] at k
    exact ⟨k,fun _ hy => (commutatorElement_eq_one_iff_mul_comm.mpr (f _ hy).symm).symm ▸
      Y.one_mem⟩
  obtain ⟨a,ha',ne⟩ := moved fx
  have x2 := q.2.resolve_right (fun h => fx (fun _ l => h _ l.1))
  have j := (r.es (x := x) (by rw [x2]; exact w.M.one_mem) _ ha'.2).resolve_left ne
  exact ⟨by rw [x2]; exact Y.one_mem,via_image q.1 ha'.1 ne (j.symm ▸ zy)⟩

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
      labels.inside w.N ≤ labels.inside X := by
    have ex := eg.iso (inf_le_right.trans hx.1.le)
      (w.overIso G X hg.1.1 hg.1.2 hx.1 hx.2).some
    obtain ⟨T,ht⟩ := exists_best w.D
    apply labels_le.mpr
    intro A ha x xn q
    have h : Best X A := ⟨ha.1.trans hx.1.le,ha.2.1,fun K hk ek =>
      ((ex.2 T ht).2.2 K hk ek).trans (ha.2.2 T (en.2 T ht).1 ht.2.1)⟩
    exact labels_le.mp le_rfl A h x (hx.1.le xn) q
  have small := upper d r hg.thin eg (labels_mono en) zn
  have zero := common_zero w d.c.minimal labels (fun X hx => (eq_of_le_of_card_ge (sub X hx)
    ((labels.card_inside (w.overIso X G hx.1 hx.2 hg.1.1 hg.1.2).some).le.trans
      (card_le_of_le small))).symm) (Or.inr inc)
  exact r.nontriv (mem_bot.mp (zero.le zn))

end MiddleTransport

/-- [CLOSED-VERIFIED] L3/leaf_O3_I_na_draft.md §§1–5 and L3/leaf_O3_I_na_review.md §4:
the local induction does not assume full transport. -/
theorem leaf_O3_II_na_non_normal_D0 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) (h : ¬ (w.transportCore f).Normal) :
    False := by
  exact MiddleTransport.close (MiddleTransport.setup c allP) f hi

/-- [CLOSED-VERIFIED] L3/leaf_O3_II_na_review.md and L3/leaf_O3_I_na_review.md. -/
theorem leaf_O3_II_na (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) (f : w.M ≃* w.N) (lo : w.D < w.transportedJoin f)
    (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) : False := by
  rcases split_O3_II_na w f with h | h
  · exact leaf_O3_II_na_normal_D0 w c moves allP f lo hi na h
  · exact leaf_O3_II_na_non_normal_D0 w c moves allP f lo hi na h

/-- O3 assembly, retaining the original branch statement. -/
theorem leaf_O3 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N)
    (allP : w.HP = ⊤) : False := by
  obtain ⟨f⟩ := w.iso
  rcases split_O3 w c f with ⟨full, ab⟩ | ⟨full, na⟩ | ⟨lo, hi, ab⟩ | ⟨lo, hi, na⟩
  · exact leaf_O3_I_ab w c moves allP f full ab
  · exact leaf_O3_I_na w c moves allP f full na
  · exact leaf_O3_II_ab w c moves allP f lo hi ab
  · exact leaf_O3_II_na w c moves allP f lo hi na

namespace N12

open CD

omit [Finite P] in
private theorem index_card {A X : Subgroup P} (h : A ≤ X) :
    A.relIndex X * Nat.card A = Nat.card X := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact Subgroup.index_mul_card _

omit [Finite P] in
private theorem index_card_inf (A X : Subgroup P) :
    A.relIndex X * Nat.card ↥(A ⊓ X) = Nat.card X := by
  rw [← rel_inf_of_le (X := A) (Y := X) le_rfl]
  exact index_card inf_le_right

private theorem card_sup_inf (A C : Subgroup P) :
    Nat.card A * Nat.card C ≤ Nat.card ↥(A ⊔ C) * Nat.card ↥(A ⊓ C) := by
  calc
    _ = Nat.card A * (A.relIndex C * Nat.card ↥(A ⊓ C)) := by rw [index_card_inf]
    _ ≤ Nat.card A * (A.relIndex (A ⊔ C) * Nat.card ↥(A ⊓ C)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Subgroup.relIndex_le_of_le_right le_sup_right (rel_ne_zero _ _)))
    _ = _ := by rw [← mul_assoc, mul_comm (Nat.card A), index_card le_sup_left]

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
  have hc : Nat.card (Z A) * Nat.card (Z C) ≤ Nat.card (Z (A ⊔ C)) * Nat.card (Z (A ⊓ C)) := by
    rw [mul_comm (Nat.card (Z (A ⊔ C)))]
    exact (card_sup_inf _ _).trans
      (Nat.mul_le_mul (Subgroup.card_le_of_le hs) (Subgroup.card_le_of_le hi))
  unfold weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card ↥(A ⊔ C))]
  exact Nat.mul_le_mul (card_sup_inf A C) hc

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
  have hsup : MaximalWeight (A ⊔ C) := by
    intro T
    apply (hA T).trans
    have pos : 0 < weight C := Nat.mul_pos Nat.card_pos Nat.card_pos
    exact Nat.le_of_mul_le_mul_right
      ((weight_sup_inf A C).trans (Nat.mul_le_mul_left _ (hC _))) pos
  have he : A = A ⊔ C := Subgroup.eq_of_le_of_card_ge le_sup_left (h ⟨_, hsup⟩)
  exact le_sup_right.trans he.ge

private theorem commute_HK (X : Subgroup P) :
    cdK X ≤ Subgroup.centralizer (cdH X : Set P) := by
  rintro _ ⟨b, hb, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨a, ha, rfl⟩
  change b ∈ Subgroup.centralizer (topRule.obj X : Set X) at hb
  exact congrArg X.subtype (Subgroup.mem_centralizer_iff.mp hb a ha)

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
  have eq : Nat.card (cdH X) * Nat.card (cdK X) = weight (greatest X) := by
    unfold cdH cdK Rule.inside
    rw [Subgroup.card_map_of_injective X.subtype_injective,
      Subgroup.card_map_of_injective X.subtype_injective]
    rfl
  rw [eq]
  refine ⟨le.trans (greatest_max X _), fun h => ?_⟩
  have hmax : MaximalWeight (A.subgroupOf X) :=
    fun T => (greatest_max X T).trans (h.trans le)
  have hle : A.subgroupOf X ≤ greatest X :=
    le_iSup_of_le _ (le_iSup_of_le hmax le_rfl)
  exact (Subgroup.map_subgroupOf_eq_of_le ha).ge.trans (Subgroup.map_mono hle)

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
      Nat.card (F (cdH G)) * Nat.card (F (cdK G)) := by
    have h := Nat.mul_le_mul (cost (topRule.inside_le _) (commute_HK G))
      (cost (bottomRule.inside_le _) (Subgroup.le_centralizer_iff.mp (commute_HK G)))
    have p := Nat.mul_le_mul_right (Nat.card ↥(w.N ⊓ cdH G) * Nat.card ↥(w.N ⊓ cdK G)) h
    rw [mul_mul_mul_comm, index_card_inf, index_card_inf, mul_comm _ ((w.N ⊓ cdH G).relIndex _),
      mul_mul_mul_comm, index_card le_sup_left, index_card le_sup_left] at p
    exact p
  obtain ⟨bound, optimal⟩ := pair_bound (sub _) (sub _) comm
  have back := (pair_bound ((topRule.inside_le w.N).trans hg.1.le)
    ((bottomRule.inside_le w.N).trans hg.1.le) (commute_HK _)).1
  have inc : w.N ⊓ cdH G ≤ w.HN := le_sup_left.trans (optimal (back.trans gain))
  refine ⟨gain.trans bound, ?_⟩
  have i := Subgroup.relIndex_le_of_le_right (topRule.inside_le G) (rel_ne_zero w.N G)
  rw [(w.index_line hg).1] at i
  exact (index_card_inf w.N (cdH G)).ge.trans (Nat.mul_le_mul i (Subgroup.card_le_of_le inc))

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
    have inc : w.HN ≤ cdH H := by
      apply (N12.pair_bound ((CD.topRule.inside_le w.N).trans hh.1.le)
        ((CD.bottomRule.inside_le w.N).trans hh.1.le) (N12.commute_HK _)).2
      rw [CD.topRule.card_inside e, CD.bottomRule.card_inside e]
      exact bound
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := w.HN))
    rw [N12.index_card inc, CD.topRule.card_inside e]
    exact size
  have lower := w.le_lineMax (fun H => w.HN.relIndex (cdH H)) hg
  change w.HN.relIndex (cdH G) ≤ w.b at lower
  have nz := rel_ne_zero w.HN (cdH G)
  omega

theorem split_N13 (w : Witness P) (c : w.Branch 1 1) :
    w.Intermediate (w.HM ⊔ w.N) ∨ w.HM ⊔ w.N = ⊤ := w.imageM_cases c.moving

private theorem L13_max_le {X : Subgroup P} {A : Subgroup X} (ha : CD.MaximalWeight A) :
    A.map X.subtype ≤ cdH X := by
  apply Subgroup.map_mono
  change A ≤ CD.greatest X
  exact le_iSup_of_le A (le_iSup_of_le ha le_rfl)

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
  have hle : C.map X.subtype ≤ (Subgroup.centralizer (A' : Set Y)).map Y.subtype := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x.val, h (L13_max_le hc ⟨x, hx, rfl⟩)⟩, Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
    intro y hy
    obtain ⟨a, ha', he'⟩ := Subgroup.mem_map.mp
      (show y.val ∈ A.map X.subtype from hy)
    change X.subtype a = Y.subtype y at he'
    apply Y.subtype_injective
    rw [map_mul, map_mul, ← he']
    exact congrArg X.subtype (Subgroup.mem_centralizer_iff.mp hx a ha')
  refine ⟨A', he, ?_⟩
  have hcard := congrArg (fun T : Subgroup P => Nat.card T) he
  have hcentral := Subgroup.card_le_of_le hle
  simp only [Subgroup.card_map_of_injective Y.subtype_injective,
    Subgroup.card_map_of_injective X.subtype_injective] at hcard hcentral
  exact Nat.mul_le_mul hcard.ge hcentral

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
    have ha' : CD.MaximalWeight A' := by
      let _ := Fintype.ofFinite (Subgroup G)
      obtain ⟨T, _, ht⟩ := Finset.exists_max_image Finset.univ
        (CD.weight (P := G)) Finset.univ_nonempty
      have ht' : CD.MaximalWeight T := fun S => ht S (Finset.mem_univ S)
      obtain ⟨U, _, hu⟩ := L13_transfer hg ht'
      intro S
      apply (ht' S).trans
      apply hu.trans
      rw [← CD.weight_map w.iso.some.symm U]
      exact (ha _).trans hle
    rw [← he]
    exact (L13_max_le ha').trans hg
  exact line.1.not_ge (sup_le hm le_rfl)

theorem split_N14 (w : Witness P) (c : w.Branch 1 1) : w.s = 1 ∨ 2 ≤ w.s := by
  have := c.toSafe.r_le_s
  have := c.rank.1
  omega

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

private theorem meas (X : Subgroup P) : measure X = mass X := by
  refine Eq.trans (b := CD.weight (CD.greatest X)) ?_ (L12.optimal X).2.symm
  exact IsGreatest.csSup_eq ⟨Set.mem_range_self _, by
    rintro _ ⟨Z, rfl⟩
    exact L12.greatest_max X Z⟩

private theorem best (X : Subgroup P) : Opt X (mass X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, Stationary.kcomm _⟩, rfl⟩

private theorem bound (X : Subgroup P) : Bound X (mass X) :=
  fun _ _ p => (Stationary.pair p.left p.right p.cent).1

private theorem mono (l : X ≤ Y) : mass X ≤ mass Y :=
  bound Y ((best X).enlarge l).toPair

private theorem upper (o : Opt X (mass X) A T) : A ≤ cdH X :=
  ((Stationary.pair o.left o.right o.cent).2 o.eq.ge).1

private theorem fullCent (o : Opt X (mass X) A T) (l : V ≤ X) (h : V ≤ cent T) :
    V ≤ A := by
  have p : Pair X (A ⊔ V) T :=
    ⟨sup_le o.left l, o.right, le_centralizer_iff.mpr (sup_le o.flip.cent h)⟩
  exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left
    (Nat.le_of_mul_le_mul_right ((bound _ p).trans o.eq.ge) Nat.card_pos)).ge

private theorem lower (o : Opt X (mass X) A T) : cdK X ≤ A :=
  fullCent o (best X).right ((best X).cent.trans (centralizer_le (upper o.flip)))

private theorem mIso (w : Witness P) : mass w.M = mass w.N :=
  congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some) (CD.bottomRule.card_inside w.iso.some)

private theorem powIdx (w : Witness P) (X Y : Subgroup P) :
    ∃ n : ℕ, X.relIndex Y = 2 ^ n :=
  (w.two.to_subgroup Y).index (X.subgroupOf Y)

private theorem gap (w : Witness P) (h : Nat.card A * Nat.card T < mass X) :
    2 * (Nat.card A * Nat.card T) ≤ mass X := by
  have pow (Y Z : Subgroup P) : ∃ n : ℕ, Nat.card Y * Nat.card Z = 2 ^ n := by
    obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup Y)
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup Z)
    exact ⟨i+j, by rw [hi, hj, pow_add]⟩
  obtain ⟨i, hi⟩ := pow A T
  obtain ⟨j, hj⟩ := pow (cdH X) (cdK X)
  change mass X = _ at hj
  rw [hi, hj] at h ⊢
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt
    ((pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h))

private theorem combine_le (A T V E : Subgroup P) :
    (Nat.card A * Nat.card T) * (Nat.card V * Nat.card E) ≤
    (Nat.card ↥(A ⊔ V) * Nat.card ↥(T ⊓ E)) *
    (Nat.card ↥(T ⊔ E) * Nat.card ↥(A ⊓ V)) := by
  rw [mul_mul_mul_comm]
  exact (Nat.mul_le_mul (card_join A V) (card_join T E)).trans (by exact le_of_eq (by ac_rfl))

private theorem lineTop (hb : w.b = 1) (hg : w.Intermediate X) : cdH X ≤ w.HN := by
  have h := w.le_lineMax (fun G => w.HN.relIndex (cdH G)) hg
  change w.HN.relIndex (cdH X) ≤ w.b at h
  have nz := rel_ne_zero w.HN (cdH X)
  exact relIndex_eq_one.mp (by omega)

private theorem lineLoss (c : w.Branch 1 1) (hb : w.b = 1)
    (hg : w.Intermediate X) (p : Pair X A T) (out : ¬ A ≤ w.N) :
    2 * (Nat.card A * Nat.card T) ≤ mass w.N := by
  rw [← (show mass X = mass w.N from (Stationary.line_eq w c.toSafe c.rank.1.ge hg).1)]
  apply gap w
  exact lt_of_not_ge fun h => out ((upper (show Opt X (mass X) A T from
    ⟨p, le_antisymm (bound X p) h⟩)).trans ((lineTop hb hg).trans (best w.N).left))

-- First bound commuting pairs with a coordinate in N, then combine with (J,C).
private theorem oneSide (c : w.Branch 1 1) (hb : w.b = 1)
    (p : Pair ⊤ A T) (inN : T ≤ w.N) :
    Nat.card A * Nat.card T ≤ mass w.N ∧
      (mass w.N ≤ Nat.card A * Nat.card T → A ≤ w.N ∨ A ⊔ w.N = ⊤) := by
  by_cases sub : A ≤ w.N
  · exact ⟨bound _ ⟨sub, inN, p.cent⟩, fun _ => Or.inl sub⟩
  by_cases gen : A ⊔ w.N = ⊤
  · obtain ⟨G, hg, _⟩ := w.covered 1
    have out : ¬ A ⊓ G ≤ w.N := by
      intro h
      have hi := relIndex_le_of_le_left h (rel_ne_zero _ A)
      rw [inf_relIndex_left, ← relIndex_sup_right, gen, relIndex_top_right, w.indexN] at hi
      have hi' := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero G _)
      rw [relIndex_top_right, (w.index_line hg).2] at hi'
      omega
    have lo := lineLoss c hb hg (show Pair G (A ⊓ G) T from
      ⟨inf_le_right, inN.trans hg.1.le, p.cent.trans (centralizer_le inf_le_left)⟩) out
    have hi := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero G _)
    rw [relIndex_top_right, (w.index_line hg).2] at hi
    refine ⟨?_, fun _ => Or.inr gen⟩
    rw [← card_cut G A, mul_right_comm, mul_comm _ (G.relIndex A)]
    exact (Nat.mul_le_mul_right _ hi).trans lo
  have hg : w.Intermediate (A ⊔ w.N) :=
    ⟨⟨le_sup_right, fun l => sub (le_sup_left.trans l)⟩, lt_top_iff_ne_top.mpr gen⟩
  have h := lineLoss c hb hg (show Pair (A ⊔ w.N) A T from
    ⟨le_sup_left, inN.trans le_sup_right, p.cent⟩) sub
  have pos : 0 < mass w.N := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact ⟨by omega, fun _ => by omega⟩

private theorem ambient (c : w.Branch 1 1) (hb : w.b = 1) :
    mass (⊤ : Subgroup P) = mass w.N := by
  have p := best (⊤ : Subgroup P)
  have q := (best w.N).enlarge (show w.N ≤ ⊤ from le_top)
  refine le_antisymm (Nat.le_of_mul_le_mul_right ?_
    (show 0 < mass w.N from Nat.mul_pos Nat.card_pos Nat.card_pos)) (mono le_top)
  exact (combine_le _ _ _ _).trans (Nat.mul_le_mul
    (oneSide c hb (p.toPair.combine q.toPair) (inf_le_right.trans (best w.N).right)).1
    (oneSide c hb (p.flip.toPair.combine q.flip.toPair) (inf_le_right.trans (best w.N).left)).1)

private theorem projection (c : w.Branch 1 1) (hb : w.b = 1)
    (p : Opt ⊤ (mass w.N) A T) : A ≤ w.N ∨ A ⊔ w.N = ⊤ := by
  have b : Bound ⊤ (mass w.N) := (ambient c hb) ▸ bound ⊤
  have q := p.join ((best w.N).enlarge le_top) b
  rcases (oneSide c hb q.toPair (inf_le_right.trans (best w.N).right)).2 q.eq.ge with h | h
  · exact Or.inl (le_sup_left.trans h)
  · exact Or.inr (top_unique (h.ge.trans (sup_le (sup_le le_sup_left
      ((best w.N).left.trans le_sup_right)) le_sup_right)))

private theorem inM (w : Witness P) : Opt ⊤ (mass w.N) w.HM (cdK w.M) :=
  ⟨((best w.M).enlarge le_top).toPair, mIso w⟩

private theorem inN (w : Witness P) : Opt ⊤ (mass w.N) w.HN (cdK w.N) :=
  (best w.N).enlarge le_top

private theorem extBound (c : w.Branch 1 1) (hb : w.b = 1) : Bound (⊤ : Subgroup P) (mass w.N) := by
  rw [← ambient c hb]
  exact bound _

private theorem meetOpt (c : w.Branch 1 1) (hb : w.b = 1) :
    Opt ⊤ (mass w.N) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
  ((inM w).flip.join (inN w).flip (extBound c hb)).flip

private theorem joinOpt (c : w.Branch 1 1) (hb : w.b = 1) :
    Opt ⊤ (mass w.N) (w.HM ⊔ w.HN) (I w) :=
  (inM w).join (inN w) (extBound c hb)

private theorem idx4 (plane : A ⊔ w.N = ⊤) (h : A ≤ w.M) : w.D.relIndex A = 4 := by
  rw [Witness.D, inf_comm, rel_inf_of_le h, ← relIndex_sup_right, plane,
    relIndex_top_right, w.indexN]

private theorem iN (c : w.Branch 1 1) : w.D.relIndex w.N = 4 := by
  rw [rel_inf_of_le le_rfl, ← relIndex_sup_left, c.full, relIndex_top_right, w.indexM]

private theorem projN (w : Witness P) : w.D.relIndex w.HN = w.imageN := by
  rw [Witness.imageN, relIndex_sup_right]

private theorem xD (w : Witness P) : X₀ w ≤ w.D :=
  inf_le_inf (best w.M).left (best w.N).left

private theorem q4 (plane : w.HM ⊔ w.N = ⊤) : (X₀ w).relIndex w.HM = 4 * a w := by
  rw [← relIndex_mul_relIndex _ (F w) _ (le_inf inf_le_left (xD w)) inf_le_left,
    inf_relIndex_left, idx4 plane (best w.M).left, mul_comm]
  rfl

private theorem q4N (plane : w.HM ⊔ w.N = ⊤) : (X₀ w).relIndex w.HN = 4 * a w := by
  rw [← q4 plane]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X₀ w))
  rw [Stationary.card_idx (show X₀ w ≤ w.HN from inf_le_right),
    Stationary.card_idx (show X₀ w ≤ w.HM from inf_le_left)]
  exact (CD.topRule.card_inside w.iso.some).symm

private theorem qB (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤) :
    (I w).relIndex (cdK w.M) = 4 * a w := by
  have : w.HM.Normal := CD.topRule.inside_normal _
  have h : w.HM.relIndex (w.HM ⊔ w.HN) = 4 * a w := by
    rw [relIndex_sup_left, ← inf_relIndex_right]
    exact q4N plane
  have hh := (joinOpt c hb).eq.trans (inM w).eq.symm
  rw [← Stationary.card_idx (show w.HM ≤ w.HM ⊔ w.HN from le_sup_left), h,
    ← Stationary.card_idx (show I w ≤ cdK w.M from inf_le_left), mul_assoc,
    mul_comm (4 * a w)] at hh
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos hh)).symm

private theorem qC (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤) :
    (I w).relIndex (cdK w.N) = 4 * a w := by
  rw [← qB c hb plane]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I w))
  rw [Stationary.card_idx (show I w ≤ cdK w.N from inf_le_right),
    Stationary.card_idx (show I w ≤ cdK w.M from inf_le_left)]
  exact (CD.bottomRule.card_inside w.iso.some).symm

private theorem images (c : w.Branch 1 1) : w.imageN = 2 ∨ w.imageN = 4 := by
  rcases w.imageN_cases c.full with h | h | h
  · have hm := h.trans (show w.D ≤ w.M from inf_le_left)
    have p : Opt w.M (mass w.M) w.HN (cdK w.N) :=
      ⟨⟨hm, (Stationary.val_pair _).trans hm, (best w.N).cent⟩, (mIso w).symm⟩
    exact (c.moving ((eq_of_le_of_card_ge (upper p)
      (CD.topRule.card_inside w.iso.some).le).ge.trans h)).elim
  · right
    rw [Witness.imageN, h, iN c]
  · exact Or.inl h

private theorem sat (c : w.Branch 1 1) (plane : w.HM ⊔ w.N = ⊤) :
    4 * a w ≤ e w * w.imageN ∧
    (4 * a w = e w * w.imageN → w.M ≤ w.HM ⊔ w.HN) := by
  have : w.HM.Normal := CD.topRule.inside_normal _
  let Y := w.HM ⊔ w.HN
  have h : w.HM.relIndex Y = 4 * a w := by
    rw [← q4N plane, inf_relIndex_right, relIndex_sup_left]
  have k : w.M.relIndex Y = w.imageN := by
    rw [← projN, rel_inf_of_le (best w.N).left, ← relIndex_sup_left w.HN w.M,
      ← relIndex_sup_left Y w.M]
    simp only [Y, ← sup_assoc, sup_eq_left.mpr (best w.M).left]
  have u : w.HM ≤ w.M ⊓ Y := le_inf (best w.M).left le_sup_left
  have b := relIndex_le_of_le_right (show w.M ⊓ Y ≤ w.M from inf_le_left) (rel_ne_zero w.HM _)
  have mul := relIndex_mul_relIndex _ _ _ u (show w.M ⊓ Y ≤ Y from inf_le_right)
  rw [inf_relIndex_right, k, h] at mul
  rw [← mul]
  refine ⟨Nat.mul_le_mul_right _ b, fun he => ?_⟩
  have eq := Nat.eq_of_mul_eq_mul_right (show 0 < w.imageN by rcases images c with l|l <;> omega) he
  have l : w.M ⊓ Y = w.M := eq_of_le_of_card_ge inf_le_left (by
    rw [← Stationary.card_idx u, eq]
    exact (Stationary.card_idx (best w.M).left).ge)
  exact l.ge.trans inf_le_right

private theorem movedW (c : w.Branch 1 1) (out : ¬ A ≤ w.N) : ¬ w.W ≤ cent A := by
  obtain ⟨x, h, o⟩ := SetLike.not_le_iff_exists.mp out
  obtain ⟨G, hg, hx⟩ := w.covered x
  intro k
  exact o (Stationary.fixed_only w c.toSafe c.rank.1.ge hg (zpowers_le.mpr hx)
    (k.trans (centralizer_le (zpowers_le.mpr h))) (mem_zpowers x))

private theorem twice (h : ¬ T ≤ A) : 2 * Nat.card A ≤ Nat.card ↥(A ⊔ T) := by
  have hn := rel_ne_zero A (A ⊔ T)
  have ne : A.relIndex (A ⊔ T) ≠ 1 := fun e => h (le_sup_right.trans (relIndex_eq_one.mp e))
  rw [← N12.index_card (show A ≤ A ⊔ T from le_sup_left)]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem cdCut (h : Pair X A T) (k : V ≤ Y) (z : V ≤ cent Y) :
    Pair Y ((A ⊓ Y) ⊔ V) ((T ⊓ Y) ⊔ V) :=
  ⟨sup_le inf_le_right k, sup_le inf_le_right k,
    sup_le (L12.cent_join (inf_le_left.trans (h.cent.trans (centralizer_le inf_le_left)))
      (inf_le_right.trans (le_centralizer_iff.mp z)))
      (z.trans (centralizer_le (sup_le inf_le_right k)))⟩

private theorem equalIf (c : w.Branch 1 1) (hb : w.b = 1)
    (h : cdK w.M ≤ w.D ∨ cdK w.N ≤ w.D) : mass w.N = mass w.D := by
  have p := meetOpt c hb
  have both : cdK w.M ⊔ cdK w.N ≤ w.D := by
    rcases h with l|l
    · have s : Opt w.N (mass w.N) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
        ⟨⟨(xD w).trans inf_le_right, sup_le (l.trans inf_le_right) (best w.N).right, p.cent⟩, p.eq⟩
      exact sup_le l ((lower s).trans (xD w))
    · have s : Opt w.M (mass w.M) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
        ⟨⟨(xD w).trans inf_le_left, sup_le (best w.M).right (l.trans inf_le_left), p.cent⟩,
          p.eq.trans (mIso w).symm⟩
      exact sup_le ((lower s).trans (xD w)) l
  exact le_antisymm (p.eq.ge.trans (bound _ ⟨xD w, both, p.cent⟩)) (mono inf_le_right)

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
        2 * (Nat.card A * Nat.card T) ≤ mass w.M := by
      apply gap w
      exact lt_of_not_ge fun hi => out ((lower (show Opt w.M (mass w.M) A T from
        ⟨p, le_antisymm (bound _ p) hi⟩).flip).trans (l.trans inf_le_right))
    have a1 := loss (h.toPair.combine d.toPair) (inf_le_right.trans (best w.D).right)
    have a2 := loss (h.flip.toPair.combine d.flip.toPair) (inf_le_right.trans (best w.D).left)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < mass w.M from Nat.mul_pos Nat.card_pos Nat.card_pos)
    rw [mul_left_comm]
    have b := Nat.mul_le_mul a1 a2
    rw [mul_mul_mul_comm] at b
    exact (Nat.mul_le_mul_left 4 (combine_le _ _ _ _)).trans b

private theorem movedU (c : w.Branch 1 1) : ¬ w.U ≤ cent w.N := by
  intro h
  have l : w.U ≤ w.N := by
    by_contra out
    exact movedW c out (le_centralizer_iff.mp
      (h.trans (centralizer_le (centerRule.inside_le w.N))))
  have uw : w.U ≤ w.W := fun _ hz => mem_B.mpr ⟨l hz, (mem_B.mp hz).2.1, h hz⟩
  have eq := eq_of_le_of_card_ge uw (centerRule.card_inside w.iso.some).ge
  exact movedW c (A := w.HM) (fun l => c.moving (le_inf (best w.M).left l))
    (eq.ge.trans ((Stationary.centerK _).trans (best w.M).cent))

private theorem ud (c : w.Branch 1 1) : w.U ≤ w.D := by
  refine le_inf (centerRule.inside_le _) ?_
  by_contra out
  exact movedW c out (le_centralizer_iff.mp
    (show w.U ≤ cent w.W from fun _ h => centralizer_le
      (c.safe.trans inf_le_left) (mem_B.mp h).2.2))

private theorem cyclicN (c : w.Branch 1 1) (j : w.imageN = 4) : w.HN ⊔ w.D = w.N := by
  rcases w.imageN_cases c.full with h|h|h
  · have k := (projN w).symm.trans (relIndex_eq_one.mpr h)
    omega
  · exact h
  · omega

private theorem uOut (c : w.Branch 1 1) (j : w.imageN = 4) : ¬ w.U ≤ cdK w.N := by
  intro h
  apply movedU c
  rw [← cyclicN c j]
  exact L12.cent_join (h.trans (best w.N).cent)
    (fun _ hu => centralizer_le (show w.D ≤ w.M from inf_le_left) (mem_B.mp hu).2.2)

private theorem globalCent (c : w.Branch 1 1) (hb : w.b = 1) :
    cent ⊤ ≤ I w := by
  have m := inM w
  have n := inN w
  rw [← ambient c hb] at m n
  exact le_inf (fullCent m.flip le_top (centralizer_le le_top))
    (fullCent n.flip le_top (centralizer_le le_top))

private theorem rLe (c : w.Branch 1 1) (hb : w.b = 1) : w.R ≤ w.U ∧ w.R ≤ w.W := by
  have h : w.R ≤ I w := (show w.R ≤ cent ⊤ from fun _ hz => (mem_B.mp hz).2.2).trans
    (globalCent c hb)
  exact ⟨fun _ hz => mem_B.mpr ⟨(best w.M).right (h hz).1, (mem_B.mp hz).2.1,
    centralizer_le le_top (mem_B.mp hz).2.2⟩,
    fun _ hz => mem_B.mpr ⟨(best w.N).right (h hz).2, (mem_B.mp hz).2.1,
    centralizer_le le_top (mem_B.mp hz).2.2⟩⟩

private theorem rIdx (c : w.Branch 1 1) (hb : w.b = 1) : w.R.relIndex w.U = 2 := by
  have r := c.rank.1
  obtain ⟨k,h⟩ := powIdx w w.R w.W
  rw [Witness.r, h, Nat.log_pow (by decide : 1 < 2)] at r
  rw [r] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.R))
  rw [Stationary.card_idx (rLe c hb).1]
  exact (centerRule.card_inside w.iso.some).trans
    ((Stationary.card_idx (rLe c hb).2).symm.trans (by rw [h]; rfl))

private theorem conjU (c : w.Branch 1 1) (hb : w.b = 1) (x : P) {u : P} (hu : u ∈ w.U) :
    ⁅x,u⁆ ∈ w.R := by
  have n := centerRule.inside_normal w.M
  by_cases hr : u ∈ w.R
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_B.mp hr).2.2 x (mem_top _))]
    exact w.R.one_mem
  have g := n.conj_mem u hu x
  have out : x * u * x⁻¹ ∉ w.R := by
    intro e
    have := (centerRule.inside_normal (⊤ : Subgroup P)).conj_mem _ e x⁻¹
    exact hr (by simpa [mul_assoc] using this)
  obtain ⟨t, ht, tcase⟩ := relIndex_eq_two_iff.mp (rIdx c hb)
  have p := ((tcase _ g).resolve_right (fun h => out h.1)).1
  have q := ((tcase _ hu).resolve_right (fun h => hr h.1)).1
  simpa [commutatorElement_def, mul_assoc] using w.R.mul_mem p (w.R.inv_mem q)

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
    have h : t ^ 2 * u * (t ^ 2)⁻¹ = ⁅t,u⁆ ^ 2 * u := by
      calc
        _ = t * ⁅t,u⁆ * t⁻¹ * ⁅t,u⁆ * u := by simp only [commutatorElement_def, pow_two]; group
        _ = _ := by rw [comm, mul_inv_cancel_right, pow_two]
    rw [z.2.1, one_mul] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have ne : w.D.relIndex (w.N ⊓ cent w.U) ≠ 1 := fun e =>
    ho (relIndex_eq_one.mp e ⟨w.N.pow_mem ht _, h2⟩).1
  have nz := rel_ne_zero w.D (w.N ⊓ cent w.U)
  have eq := relIndex_mul_relIndex _ _ _ le (show w.N ⊓ cent w.U ≤ w.N from inf_le_left)
  rw [inf_relIndex_left, iN c] at eq
  have h := Nat.mul_le_mul_right ((cent w.U).relIndex w.N)
    (show 2 ≤ w.D.relIndex (w.N ⊓ cent w.U) by omega)
  omega

private theorem evenK (c : w.Branch 1 1) (hb : w.b = 1) :
    cdK w.N ≤ cent w.U := by
  by_contra out
  let Y := w.N ⊓ cent w.U
  have uy : w.U ≤ Y := le_inf ((ud c).trans inf_le_right)
    (fun _ hu => centralizer_le (centerRule.inside_le _) (mem_B.mp hu).2.2)
  have p := cdCut (best w.N).toPair uy (le_centralizer_iff.mp
    (show Y ≤ cent w.U from inf_le_right))
  have g {A : Subgroup P} (h : A ≤ w.N) (l : A ≤ w.HN) :
      Nat.card A ≤ Nat.card ↥((A ⊓ Y) ⊔ w.U) := by
    have cost := relIndex_le_of_le_right h (rel_ne_zero Y _)
    have y : Y.relIndex w.N ≤ 2 := by rw [inf_relIndex_left]; exact evenCost c hb
    have miss : ¬ w.U ≤ A ⊓ Y := fun s => out ((best w.N).cent.trans
      (centralizer_le ((s.trans inf_le_left).trans l)))
    rw [← card_cut Y A, mul_comm]
    exact (Nat.mul_le_mul_right _ (cost.trans y)).trans (twice miss)
  have h := Nat.mul_le_mul (g (best w.N).left le_rfl)
    (g (best w.N).right (Stationary.val_pair _))
  have q : Pair w.N ((w.HN ⊓ Y) ⊔ w.U) ((cdK w.N ⊓ Y) ⊔ w.U) :=
    ⟨p.left.trans inf_le_left, p.right.trans inf_le_left, p.cent⟩
  exact out ((lower (show Opt w.N (mass w.N) _ _ from
    ⟨q, le_antisymm (bound _ q) h⟩)).trans (p.left.trans inf_le_right))

private theorem equalData (c : w.Branch 1 1) (hb : w.b = 1) (eq : mass w.N = mass w.D) :
    cdK w.M ≤ cdK w.D ∧ cdK w.N ≤ cdK w.D ∧ w.HD = X₀ w ∧
      cdK w.D = cdK w.M ⊔ cdK w.N := by
  have p := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have q := (best w.D).enlarge (show w.D ≤ w.N from inf_le_right)
  rw [← eq, ← mIso] at p
  rw [← eq] at q
  have l := sup_le (lower p.flip) (lower q.flip)
  have s := meetOpt c hb
  have o : Opt w.D (mass w.D) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
    ⟨⟨xD w, l.trans (best w.D).right, s.cent⟩, s.eq.trans eq⟩
  exact ⟨lower p.flip, lower q.flip, le_antisymm (le_inf (upper p) (upper q))
    (upper o), le_antisymm (lower o.flip) l⟩

private theorem lossFix (w : Witness P) (eq : mass X = mass w.D)
    (k : cdK X ≤ w.D) (l : A ≤ w.D) (h : A ≤ cdH X) (out : ¬ A ≤ w.HD)
    (z : T ≤ w.D) (comm : T ≤ cent A) :
    2 * (cdK X).relIndex T ≤ A.relIndex (cdH X) := by
  have p : Pair w.D A (cdK X ⊔ T) :=
    ⟨l, sup_le k z, sup_le ((best X).cent.trans (centralizer_le h)) comm⟩
  have g := gap w (lt_of_not_ge (fun hi => out (upper (show Opt w.D (mass w.D) _ _ from
    ⟨p, le_antisymm (bound _ p) hi⟩))))
  have step := relIndex_le_of_le_right (show T ≤ cdK X ⊔ T from le_sup_right)
    (rel_ne_zero (cdK X) _)
  refine (Nat.mul_le_mul_left 2 step).trans ?_
  rw [← eq, ← (best X).eq, ← Stationary.card_idx h,
    ← Stationary.card_idx (show cdK X ≤ cdK X ⊔ T from le_sup_left)] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.card_pos (α := A))
    (Nat.card_pos (α := cdK X)))
  convert g using 1 <;> ring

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
    have idx : (I w).relIndex Y = (cdK w.N).relIndex Y := by
      rw [I, inf_comm, rel_inf_of_le (show Y ≤ cdK w.M from inf_le_left)]
    rcases images c with j|j
    · rw [if_pos j]
      exact le_antisymm (relIndex_eq_one.mp (by
        have := rel_ne_zero (I w) Y
        show (I w).relIndex Y = 1
        omega)) il
    · rw [if_neg (by omega : w.imageN ≠ 2)]
      have l : w.U ≤ Y := le_inf (Stationary.centerK _) (fun _ h => centralizer_le
        (show L w ≤ w.M from inf_le_right.trans inf_le_left) (mem_B.mp h).2.2)
      exact cap (V := Y) (sup_le il l) le_sup_left
        (twice (fun s => uOut c j (s.trans inf_le_right))) (by omega)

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
  have l : L w < Y := by
    refine ⟨le_inf inf_le_left (le_centralizer_iff.mpr fun _ hu =>
      centralizer_le (show L w ≤ w.M from inf_le_right.trans inf_le_left)
        (mem_B.mp hu).2.2), fun h => ?_⟩
    have g := (relIndex_le_of_le_left h (rel_ne_zero _ w.HN)).trans cost
    rw [inf_relIndex_left, projN, j] at g
    contradiction
  refine ⟨Y, Z, ⟨p, le_antisymm (bound _ p) ?_⟩, y, l,
    ⟨le_sup_left, fun h => uOut c j (le_sup_right.trans h)⟩⟩
  rw [← (best w.N).eq, ← Stationary.card_idx y.le, mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ cost).trans (twice (uOut c j)))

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
      have lt : stage w V E < stage w Y Z := by
        apply lt_of_le_of_ne le
        intro h
        obtain ⟨f,g⟩ := he h
        have r' := (cut s.ends.2).2
        rw [same, f, g, (cut p).2] at r'
        exact (Nat.mul_lt_mul_of_pos_right (card_strict i) (cost_pos w Z)).ne r'.symm
      rw [← same, same']
      exact ⟨k,t,by omega⟩
    · exact ⟨k+1,t.step (cut p).1 lt ib,by omega⟩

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
  have unbounded (i : ℕ) : ∃ n A T V E, Chain w.D (mass w.N) A T n V E ∧ i ≤ n := by
    induction i with
    | zero =>
      have q := best w.D
      rw [← eq] at q
      exact ⟨0,_,_,_,_,.start q,le_rfl⟩
    | succ i ih =>
      obtain ⟨n,A,T,V,E,s,hi⟩ := ih
      have r := s.enlarge (show w.D ≤ w.N from inf_le_right)
      have t := ((r.pre (best w.N).flip (inc s.ends.1).2
        (upper r.ends.1.flip)).step p (inc s.ends.2).1
          (rev r.ends.2 p (inc s.ends.2).1.le)).step (best w.N) y z.le
      obtain ⟨k,g,hk⟩ := cutChain c hb eq ha (t.send w.iso.some.symm)
      have := stage_le w (send w.iso.some.symm (cdH w.N)) (send w.iso.some.symm (cdK w.N))
      exact ⟨k,_,_,_,_,g,by omega⟩
  obtain ⟨n,_,_,V,_,s,h⟩ := unbounded (Nat.card P + 1)
  exact (Nat.not_succ_le_self _) (h.trans (s.length.trans V.card_le_card_group))

private theorem iLe (w : Witness P) : I w ≤ w.D :=
  inf_le_inf (best w.M).right (best w.N).right

private theorem iCentral (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (fill : 4 * a w = e w * w.imageN) : I w ≤ cent w.M :=
  (joinOpt c hb).cent.trans (centralizer_le ((sat c plane).2 fill))

private theorem zBound (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN) :
    mass w.D = Nat.card w.D * (w.imageN * Nat.card ↥(I w)) := by
  have m := (inM w).eq.trans strict
  rw [← N12.index_card (show I w ≤ cdK w.M from inf_le_left), qB c hb plane, fill] at m
  have eq : e w * Nat.card w.HM = 4 * Nat.card w.D :=
    (N12.index_card (best w.M).left).trans (by
      rw [← N12.index_card (show w.D ≤ w.M from inf_le_left), idx4 c.full le_rfl])
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  rw [← m, ← mul_assoc 4, ← eq]
  ring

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
  have k : w.imageN * Nat.card ↥(I w) ≤ Nat.card ↥(S ⊔ w.W) := by
    rcases images c with j|j
    · rw [j]; omega
    · have l := twice (A := I w) (T := w.U) (fun h => uOut c j (h.trans inf_le_right))
      rw [j]
      exact (show 4 * Nat.card ↥(I w) ≤ 2 * Nat.card ↥S by
        rw [show 4 = 2 * 2 by decide, mul_assoc]; exact Nat.mul_le_mul_left _ l).trans lo
  have p : Pair w.D w.D (centerD w) := ⟨le_rfl, inf_le_left, inf_le_right⟩
  have hi := bound _ p
  rw [zBound c hb plane strict fill] at hi
  have hi' := Nat.le_of_mul_le_mul_left hi Nat.card_pos
  refine ⟨(eq_of_le_of_card_ge z (hi'.trans k)).symm,
    le_antisymm (bound _ p) ?_, fun j => ?_⟩
  · rw [zBound c hb plane strict fill]
    exact Nat.mul_le_mul_left _ (k.trans (card_le_of_le z))
  · have h := lo.trans ((card_le_of_le z).trans hi')
    rw [j] at h
    exact le_sup_right.trans (eq_of_le_of_card_ge (show I w ≤ S from le_sup_left)
      (Nat.le_of_mul_le_mul_left h (by decide))).ge

private def allRule : Rule where
  obj _ _ _ := ⊤
  transport e := map_top_of_surjective _ e.surjective

private abbrev zRule := Escape.centralRule allRule

private theorem zMem {x : P} : x ∈ zRule.inside X ↔ x ∈ X ∧ x ∈ cent X := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.property,mem_centralizer_iff.mpr fun a ha => ?_⟩
    exact congrArg X.subtype (mem_centralizer_iff.mp
      (show z ∈ centralizer (↑(⊤ : Subgroup X) : Set X) from hz) ⟨a,ha⟩ (mem_top _))
  · rintro ⟨hx,h⟩
    refine ⟨⟨x,hx⟩,mem_centralizer_iff.mpr ?_,rfl⟩
    exact fun a _ => Subtype.ext (mem_centralizer_iff.mp h _ a.property)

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
  have eq : e w = w.HN.relIndex w.N := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := w.HN))
    rw [N12.index_card (best w.N).left, ← show Nat.card w.HM = Nat.card w.HN from
      CD.topRule.card_inside w.iso.some]
    exact (N12.index_card (best w.M).left).trans (Nat.card_congr w.iso.some.toEquiv)
  omega

private theorem znIW (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) : zRule.inside w.N ≤ I w ⊔ w.W := by
  obtain ⟨h,_,j2⟩ := saturatedCenter c hb plane strict fill
  have l : zRule.inside w.N ≤ centerD w := le_inf (znD c hb plane strict fill big)
    (fun _ hz => centralizer_le inf_le_right (zMem.mp hz).2)
  rw [h] at l
  rcases images c with j|j
  · rwa [sup_eq_left.mpr (j2 j)] at l
  have : w.U.Normal := centerRule.inside_normal _
  have : w.W.Normal := centerRule.inside_normal _
  have k : zRule.inside w.N ≤ cdK w.N := Stationary.intoK (zRule.inside_le _)
    (fun _ hz => centralizer_le (best w.N).left (zMem.mp hz).2)
  intro x hx
  obtain ⟨v,hv,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (l hx)
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_sup_of_normal_right.mp hv
  have uc : u ∈ cdK w.N := ((cdK w.N).mul_mem_cancel_left hi.2).mp
    (((cdK w.N).mul_mem_cancel_right (Stationary.centerK _ hy)).mp (k hx))
  have ui : u ∈ I w := ⟨Stationary.centerK _ hu,uc⟩
  exact mul_mem (mem_sup_left ((I w).mul_mem hi ui)) (mem_sup_right hy)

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
  have g (G : Subgroup P) (hg : w.Intermediate G) : S.inside G = S.inside w.N := by
    have k := inN w
    rw [← ambient c hb] at k
    have n : cent w.N ≤ w.N := (fullCent k.flip le_top
      (centralizer_le (best w.N).left)).trans (best w.N).right
    refine le_antisymm ?_ (incl (((globalCent c hb).trans
      (iLe w)).trans (inf_le_right.trans hg.1.le)))
    apply (Escape.squareOn_le _).mpr
    intro x hx
    have h := centralizer_le hg.1.le (zMem.mp hx).2
    exact (Escape.squareOn_le zRule).mp le_rfl x (zMem.mpr ⟨n h,h⟩)
  have m := incl (Y := w.M) (((globalCent c hb).trans (iLe w)).trans inf_le_left)
  have bot := Escape.common_zero w c.minimal S g (Or.inr m)
  have eq := (eq_of_le_of_card_ge m (S.card_inside w.iso.some).le).symm.trans bot
  intro i hi
  have im := (iLe w hi).1
  have ic := iCentral c hb plane fill hi
  exact mem_B.mpr ⟨im,mem_bot.mp ((Escape.squareOn_le zRule).mp eq.le i
    (zMem.mpr ⟨im,ic⟩)),ic⟩

private theorem saturated (c : w.Branch 1 1) (hb : w.b = 1) (plane : w.HM ⊔ w.N = ⊤)
    (strict : mass w.N = 4 * mass w.D) (fill : 4 * a w = e w * w.imageN)
    (big : 8 ≤ e w) :
    centerD w = w.U ⊔ w.W ∧ (w.imageN = 2 → I w = w.U) ∧
    (w.imageN = 4 → I w = w.R) := by
  obtain ⟨h,_,k⟩ := saturatedCenter c hb plane strict fill
  have iu := elementaryM c hb plane strict fill big
  rw [sup_eq_right.mpr iu] at h
  refine ⟨h, fun j => le_antisymm iu (k j), fun j => ?_⟩
  have ih : I w ≤ cent w.N := by
    rw [← cyclicN c j]
    exact L12.cent_join (inf_le_right.trans (best w.N).cent)
      ((iCentral c hb plane fill).trans (centralizer_le inf_le_left))
  have ic := L12.cent_join (iCentral c hb plane fill) ih
  rw [c.full] at ic
  exact le_antisymm (fun _ hi => mem_B.mpr ⟨mem_top _,(mem_B.mp (iu hi)).2.1,ic hi⟩)
    ((show w.R ≤ cent ⊤ from fun _ hr => (mem_B.mp hr).2.2).trans (globalCent c hb))

private theorem twoCoset {A X : Subgroup P} (h : A.relIndex X = 2)
    {x y : P} (hx : x ∈ X) (hy : y ∈ X) (a : x ∉ A) (b : y ∉ A) : x * y⁻¹ ∈ A := by
  obtain ⟨t,_,k⟩ := relIndex_eq_two_iff.mp h
  have l := ((k x hx).resolve_right (fun h => a h.1)).1
  have r := ((k y hy).resolve_right (fun h => b h.1)).1
  simpa [mul_assoc] using A.mul_mem l (A.inv_mem r)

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
  have mem (b : P) (h : b ∈ cdK w.M) : b ∈ A ↔ ⁅x,b⁆ ∈ w.R := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · exact fun he => ⟨⟨b,h⟩,he,rfl⟩
  have l : A ≤ cdK w.M := map_subtype_le _
  refine ⟨A,l,?_,fun b h => (mem b (l h)).mp h⟩
  by_cases h : cdK w.M ≤ A
  · rw [relIndex_eq_one.mpr h]; decide
  obtain ⟨a,ha,na⟩ := SetLike.not_le_iff_exists.mp h
  apply le_of_eq
  refine relIndex_eq_two_iff.mpr ⟨a,ha,fun b hb' => ?_⟩
  by_cases bA : b ∈ A
  · exact Or.inr ⟨bA,fun h => na ((A.mul_mem_cancel_left bA).mp h)⟩
  refine Or.inl ⟨(mem _ ((cdK w.M).mul_mem hb' ha)).mpr ?_,bA⟩
  have d (v : P) (hv : v ∈ cdK w.M) : ⁅x,v⁆ ∈ w.U :=
    act (commutator_mem_commutator (mem_top x) hv)
  have z := twoCoset (rIdx c hb) (d _ hb') (d _ ha)
    (mt (mem _ hb').mpr bA) (mt (mem _ ha).mpr na)
  have inv : ⁅x,a⁆⁻¹ = ⁅x,a⁆ :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact (mem_B.mp (d _ ha)).2.1)
  rw [inv] at z
  change diff w x (⟨b,hb'⟩ * ⟨a,ha⟩) ∈ w.R
  rw [map_mul]
  exact z

private theorem conjDiff (x b : P) : MulAut.conj x b = ⁅x,b⁆ * b := by
  simp [MulAut.conj_apply, commutatorElement_def]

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
      MulAut.conj (t * d) a = MulAut.conj (d * t) a := by
    rw [mem_centralizer_singleton_iff, eq_comm, ← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply]
    unfold v
    rw [map_mul, map_inv, MulAut.mul_apply]
    change (MulAut.conj (d * t)).symm _ = _ ↔ _
    rw [MulEquiv.symm_apply_eq]
  obtain ⟨A,l,idx,k⟩ := smallKernel c hb act d
  have vh : v ∈ w.HM := Stationary.strict l idx vm (mem_centralizer_iff.mpr fun a ha =>
    mem_centralizer_singleton_iff.mp ((vfix a).mpr ((eq a (l ha)).mpr (by
      rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
      exact mem_centralizer_iff.mp (mem_B.mp (k _ ha)).2.2 t (mem_top _)))))
  have z := (eq b hB).mp ((vfix b).mp (mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp ((best w.M).cent hB) v vh).symm))
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at z
  exact z

private theorem generateOdd (w : Witness P) {t : P} (ht : t ^ 2 ∉ w.M) :
    w.M ⊔ zpowers t = ⊤ := by
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := fun h => ht ((ker _).mp (by rw [map_pow,h]))
  apply top_unique
  intro y _
  have lift (k : ℕ) (e : f y = f t ^ k) : y ∈ w.M ⊔ zpowers t := by
    have h : y * (t ^ k)⁻¹ ∈ w.M := (ker _).mp (by rw [map_mul,map_inv,map_pow,e,mul_inv_cancel])
    exact ((w.M ⊔ zpowers t).mul_mem_cancel_right
      (mem_sup_right ((zpowers t).inv_mem ((zpowers t).pow_mem (mem_zpowers t) k)))).mp (mem_sup_left h)
  rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
      b = 1 ∨ b = a ∨ b = a ^ 2 ∨ b = a ^ 3) (f t) (f y) odd with h|h|h|h
  · exact mem_sup_left ((ker _).mp h)
  · exact lift 1 (by rw [pow_one,h])
  · exact lift 2 h
  · exact lift 3 h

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
  have h : ⁅zpowers t,A⁆ ≤ w.R := by
    let f := QuotientGroup.mk' w.R
    rw [← show f.ker = w.R from QuotientGroup.ker_mk' _, ← Subgroup.map_eq_bot_iff,
      map_commutator, commutator_eq_bot_iff_le_centralizer, map_le_iff_le_comap,
      zpowers_le, mem_comap]
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,hb',rfl⟩
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _ |>.mpr (k _ hb')
  have a := Stationary.comm_join ((commutator_mono le_rfl l).trans (centralDiff c hb act)) h
  rwa [generateOdd w ht] at a

private abbrev third := Escape.bracketRule allRule (Escape.bracketRule allRule allRule)

private theorem third_eq (X : Subgroup P) : third.inside X = ⁅X,⁅X,X⁆⁆ := by
  change (⁅(⊤ : Subgroup X),⁅(⊤ : Subgroup X),(⊤ : Subgroup X)⁆⁆).map X.subtype = _
  rw [map_commutator,map_commutator,← MonoidHom.range_eq_map,range_subtype]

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
  have eq : MulAut.conj (x⁻¹ * y⁻¹) a = MulAut.conj (y⁻¹ * x⁻¹) a := by
    rw [h,h]
    rw [← mul_assoc, ← mul_assoc, mem_centralizer_iff.mp
      (l (commutator_mem_commutator (mem_top y⁻¹) ha)) _ (mem_top _)]
  have g := congrArg (MulAut.conj (x * y)) eq
  rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul,
    show x * y * (y⁻¹ * x⁻¹) = 1 by group, map_one, MulAut.one_apply,
    MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at g
  simpa [commutatorElement_def,mul_assoc] using g.symm

-- Adjoining second-central elements does not change the third term.
private theorem third_join (w : Witness P) [X.Normal] (l : ⁅(⊤ : Subgroup P),A⁆ ≤ w.R) :
    third.inside (X ⊔ A) = third.inside X := by
  have : w.R.Normal := centerRule.inside_normal _
  have z : w.R ≤ cent ⊤ := fun _ hr => (mem_B.mp hr).2.2
  have k : ⁅X ⊔ A,X ⊔ A⁆ ≤ ⁅X,X⁆ ⊔ w.R := by
    apply Stationary.comm_join'
    · apply Stationary.comm_join le_sup_left
      rw [commutator_comm]
      exact (commutator_mono le_top le_rfl).trans (l.trans le_sup_right)
    · exact (commutator_mono le_top le_rfl).trans (l.trans le_sup_right)
  rw [third_eq,third_eq]
  refine le_antisymm ((commutator_mono le_rfl k).trans ?_)
    (commutator_mono le_sup_left (commutator_mono le_sup_left le_sup_left))
  apply Stationary.comm_join'
  · apply Stationary.comm_join le_rfl
    have h := (commutator_mono (show X ≤ ⊤ from le_top) (show X ≤ ⊤ from le_top)).trans
      (center_second (l.trans z))
    exact (commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp h)).le.trans bot_le
  · exact (commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff.mp (z.trans (centralizer_le le_top)))).le.trans bot_le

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
  have eq : MulAut.conj (x^2) y = y := by
    rw [pow_two, map_mul, MulAut.mul_apply, conjDiff x y, map_mul, fix, conjDiff x y,
      ← mul_assoc, ← pow_two, h.2.1, one_mul]
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at eq
  exact eq.symm

private theorem nextFour (w : Witness P) {Y Z : Subgroup P} (h : Y.relIndex Z < 4) :
    Y.relIndex Z = 1 ∨ Y.relIndex Z = 2 := by
  obtain ⟨k,e⟩ := powIdx w Y Z
  have l : k < 2 := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    (show 2^k < 2^2 from e.ge.trans_lt h)
  interval_cases k <;> simp_all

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
  have act : ⁅(⊤ : Subgroup P),cdK w.M⁆ ≤ w.U := by
    rw [← all]
    apply Stationary.comm_join
    · exact (commutator_eq_bot_iff_le_centralizer.mpr (best w.M).flip.cent).le.trans bot_le
    · rw [commutator_comm]
      exact (commutator_le_inf _ _).trans k
  obtain ⟨A,out,l⟩ := exterior c hb gen act
  exact forbidExterior c hb ir out l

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
    have k : 3 ≤ n := by
      by_contra! k
      interval_cases n <;> norm_num at hn <;> omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) k
  right; right; right
  rcases O4.images c with j|j
  · rw [j] at bound
    left
    refine ⟨st,big,j,pos,by omega,fun e => ?_⟩
    have fill : 4 * O4.a w = O4.e w * w.imageN := by rw [j]; omega
    have z := O4.saturated c hb plane ratio fill big
    exact ⟨z.2.1 j,z.1⟩
  · rw [j] at bound
    right
    refine ⟨st,big,j,by omega,by omega,fun e => ?_⟩
    have fill : 4 * O4.a w = O4.e w * w.imageN := by rw [j]; omega
    have z := O4.saturated c hb plane ratio fill big
    exact ⟨O4.mixedIndex c hb plane gen j fill (z.2.2 j),z.2.2 j,z.1⟩

namespace O4.Small

open Subgroup L10
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {w : Witness P} {A T X Y Z' S : Subgroup P} {m : ℕ}

private abbrev cen (A : Subgroup P) := centralizer (A : Set P)
private abbrev V (A : Subgroup P) := A ⊓ cen A

private theorem mass (X : Subgroup P) : measure X = Stationary.val X := by
  have h := Stationary.greatest_max (P := X)
  have he : measure X = CD.weight (CD.greatest X) := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨a,rfl⟩; exact h a)
    · exact le_csSup ⟨_, by rintro _ ⟨a,rfl⟩; exact h a⟩ (Set.mem_range_self _)
  exact he.trans (L12.optimal X).2.symm

private theorem best (X : Subgroup P) : Opt X (measure X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, Stationary.kcomm X⟩, (mass X).symm⟩

private theorem bound (X : Subgroup P) : Bound X (measure X) := by
  intro A T h
  rw [mass]
  exact (Stationary.pair h.left h.right h.cent).1

private theorem OptTop (h : Opt X (measure X) A T) : A ≤ cdH X :=
  ((Stationary.pair h.left h.right h.cent).2 ((mass X).ge.trans h.eq.ge)).1

private theorem reverse (h : Opt X m A T) (k : Opt X m Y Z') (b : Bound X m)
    (le : A ≤ Y) : Z' ≤ T := by
  have p := h.flip.join k.flip b
  rw [inf_eq_left.mpr le] at p
  exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos (p.eq.trans h.flip.eq.symm)).le).ge

private theorem step (l : A < T) : 2 * Nat.card A ≤ Nat.card T := by
  have hn := rel_ne_zero A T
  have ne : A.relIndex T ≠ 1 := mt relIndex_eq_one.mp l.not_ge
  exact (Nat.mul_le_mul_right _ (show 2 ≤ A.relIndex T by omega)).trans
    (Escape.card_index l.le).le

private theorem product (A T : Subgroup P) [T.Normal] :
    Nat.card ↥(A ⊔ T) * Nat.card ↥(A ⊓ T) = Nat.card A * Nat.card T := by
  rw [← L6.card_rel (show T ≤ A ⊔ T from le_sup_right), relIndex_sup_right,
    mul_comm (Nat.card T), mul_right_comm, mul_comm (T.relIndex A), card_cut]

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
  have inc {Y : Subgroup P} (l : w.D ≤ Y) : w.HD ≤ cdH Y ∧ cdK Y ≤ cdK w.D := by
    have p := (best w.D).enlarge l
    rw [← eq l] at p
    have a := OptTop p
    exact ⟨a, reverse p (best Y) (bound Y) a⟩
  have hm := eq (Y := w.M) inf_le_left
  have hn := eq (Y := w.N) inf_le_right
  have pm := (best w.M).enlarge (le_top : w.M ≤ (⊤ : Subgroup P))
  have pn := (best w.N).enlarge (le_top : w.N ≤ (⊤ : Subgroup P))
  rw [hm] at pm
  rw [hn] at pn
  have a := inc (Y := w.M) inf_le_left
  have b := inc (Y := w.N) inf_le_right
  have p := rest (pm.flip.join pn.flip bd).flip
    (show w.HM ⊓ w.HN ≤ w.D from inf_le_inf (best w.M).left (best w.N).left)
    ((sup_le a.2 b.2).trans (best w.D).right)
  have me := le_antisymm (le_inf a.1 b.1) (OptTop p)
  exact ⟨c,hb,plane,hs,h.2,bd,hm,hn,me,le_antisymm
    (reverse p (best w.D) (bound _) me.ge) (sup_le a.2 b.2)⟩

variable (d : Data w)
include d

private theorem mb : Bound w.M (measure w.D) := d.hm ▸ bound w.M
private theorem nb : Bound w.N (measure w.D) := d.hn ▸ bound w.N
private theorem Mopt : Opt w.M (measure w.D) w.HM (cdK w.M) := d.hm ▸ best w.M
private theorem Nopt : Opt w.N (measure w.D) w.HN (cdK w.N) := d.hn ▸ best w.N

private theorem lower : cdK w.M ≤ cdK w.D ∧ cdK w.N ≤ cdK w.D := by
  rw [d.join]; exact ⟨le_sup_left, le_sup_right⟩

private theorem upper : w.HD ≤ w.HM ∧ w.HD ≤ w.HN := by
  rw [d.meet]; exact ⟨inf_le_left, inf_le_right⟩

private theorem proj (p : Opt w.M (measure w.D) A T) : A ≤ w.HD ∨ A ⊔ w.N = ⊤ := by
  have k := p.join ((best w.D).enlarge inf_le_left) (mb d)
  by_cases h : A ⊔ w.N = ⊤
  · exact Or.inr h
  left
  have a : A ≤ w.N := by
    by_contra out
    have l : w.Intermediate (A ⊔ w.N) :=
      ⟨⟨le_sup_right, fun le => out (le_sup_left.trans le)⟩,lt_top_iff_ne_top.mpr h⟩
    have le : w.D ≤ A ⊔ w.N := inf_le_right.trans le_sup_right
    have q := rest k (sup_le le_sup_left ((best w.D).left.trans le))
      (inf_le_right.trans ((best w.D).right.trans le))
    have idx : w.HN.relIndex (cdH (A ⊔ w.N)) ≤ 1 :=
      (w.le_lineMax (fun G => w.HN.relIndex (cdH G)) l).trans d.hb.le
    have nz := rel_ne_zero w.HN (cdH (A ⊔ w.N))
    have eq : measure (A ⊔ w.N) = measure w.D :=
      le_antisymm ((best _).eq.ge.trans (d.bd ((best _).enlarge le_top).toPair))
        (q.eq.ge.trans (bound _ q.toPair))
    rw [← eq] at q
    exact out (le_sup_left.trans ((OptTop q).trans ((relIndex_eq_one.mp
      (by omega : w.HN.relIndex (cdH (A ⊔ w.N)) = 1)).trans (best w.N).left)))
  exact le_sup_left.trans (OptTop (rest k (sup_le (le_inf p.left a) (best w.D).left)
    (inf_le_right.trans (best w.D).right)))

private theorem cardHN : Nat.card w.HN = Nat.card w.HM :=
  (CD.topRule.card_inside w.iso.some).symm

private theorem smallN : Nat.card w.N ≤ 2 * Nat.card w.HN := by
  rw [cardHN d, ← Nat.card_congr w.iso.some.toEquiv, ← Escape.card_index (best w.M).left]
  exact Nat.mul_le_mul_right _ d.small

private theorem maxQ : Nat.card w.HM ≤ 8 * Nat.card w.HD := by
  have a := L10.card_cut w.HM w.HN
  rw [inf_comm, ← d.meet, cardHN d] at a
  have l := relIndex_le_of_le_right (show w.HN ≤ ⊤ from le_top) (rel_ne_zero w.HM _)
  rw [relIndex_top_right, ← relIndex_mul_index (best w.M).left, w.indexM] at l
  rw [← a, mul_comm]
  exact Nat.mul_le_mul_right _ (l.trans (Nat.mul_le_mul_right 4 d.small))

private def width (w : Witness P) := if Nat.card w.HM ≤ 4 * Nat.card w.HD then 1 else 2

private def level (w : Witness P) (A : Subgroup P) : ℕ := by
  classical
  exact if A ≤ w.HD then 0 else if w.HM ≤ A ⊔ w.HD then width w else 1

private theorem four (p : Opt w.M (measure w.D) A T) (h : ¬ A ≤ w.HD) :
    4 * Nat.card w.HD ≤ Nat.card ↥(A ⊔ w.HD) := by
  have z := (proj d p).resolve_left h
  have j : (A ⊔ w.HD) ⊔ w.N = ⊤ :=
    top_unique (z.ge.trans (sup_le_sup_right le_sup_left _))
  have i : w.N.relIndex (A ⊔ w.HD) = 4 := by
    rw [← relIndex_sup_right, j, relIndex_top_right, w.indexN]
  have l : w.HD ≤ w.N ⊓ (A ⊔ w.HD) :=
    le_inf ((best w.D).left.trans inf_le_right) le_sup_right
  have e := N12.index_card_inf w.N (A ⊔ w.HD)
  rw [i] at e
  exact (Nat.mul_le_mul_left _ (card_le_of_le l)).trans e.le

private theorem level_le (_p : Opt w.M (measure w.D) A T) : level w A ≤ width w := by
  unfold level width
  split_ifs <;> decide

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
    have v : Nat.card w.HM ≤ 4 * Nat.card w.HD := by
      unfold width at e
      split at e <;> first | assumption | contradiction
    exact (b (eq_of_le_of_card_ge (inc.trans hi) (v.trans u)).ge).elim
  · exact ⟨le_rfl,fun _ => k a (by assumption)⟩

omit d in
private theorem determine [X.Normal] (l : A ≤ T)
    (i : A ⊓ X = T ⊓ X) (s : A ⊔ X = T ⊔ X) : A = T := by
  have p := product A X
  rw [i,s,product] at p
  exact eq_of_le_of_card_ge l (Nat.eq_of_mul_eq_mul_right Nat.card_pos p).le

private def middle (w : Witness P) (A : Subgroup P) := (A ⊓ w.HD) ⊔ cdK w.D

private theorem midopt (p : Opt w.M (measure w.D) A T) :
    Opt w.D (measure w.D) (middle w A) ((T ⊔ cdK w.D) ⊓ w.HD) := by
  have k := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have q := (p.flip.join k.flip (mb d)).flip.join k.flip (mb d)
  exact rest q (sup_le (inf_le_right.trans (best w.D).left) (best w.D).right)
    (inf_le_right.trans (best w.D).left)

private theorem detect (p : Opt w.M (measure w.D) A T) (q : Opt w.M (measure w.D) Y Z')
    (l : A ≤ Y) (hi : A ⊔ w.HD = Y ⊔ w.HD) (lo : T ⊔ w.HD = Z' ⊔ w.HD)
    (me : middle w A = middle w Y) : A = Y := by
  have k := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have i := p.flip.join k (mb d)
  have j := q.flip.join k (mb d)
  have r := le_antisymm (reverse j i (mb d) lo.ge) (reverse i j (mb d) lo.le)
  have : w.HD.Normal := CD.topRule.inside_normal w.D
  have : (cdK w.D).Normal := CD.bottomRule.inside_normal w.D
  apply determine l _ hi
  apply determine (inf_le_inf_right _ l) _ me
  rwa [inf_assoc, inf_assoc, inf_eq_right.mpr (Stationary.val_pair w.D)]

-- Cutting a CD pair to D loses at most one or two steps on each side:
-- every nontrivial projection on the M side already has order four.
private def Ranked (Y : Subgroup P) (m n : ℕ) :=
  ∃ f : Subgroup P → ℕ, (∀ A T, Opt Y m A T → f A ≤ n) ∧
    ∀ A T X S, Opt Y m A T → Opt Y m X S → A < X → f A < f X

private theorem rankM {n : ℕ} (r : Ranked w.D (measure w.D) n) :
    Ranked w.M (measure w.D) (n + 2 * width w) := by
  obtain ⟨f,hf,strict⟩ := r
  let dual (A : Subgroup P) := w.M ⊓ cen A
  have eq {A T} (p : Opt w.M (measure w.D) A T) : dual A = T := by
    have l : T ≤ dual A := le_inf p.right p.cent
    have b := mb d (A := A) (T := dual A) ⟨p.left, inf_le_left, inf_le_right⟩
    exact (eq_of_le_of_card_ge l (Nat.le_of_mul_le_mul_left (b.trans p.eq.ge) Nat.card_pos)).symm
  refine ⟨fun A => f (middle w A) + level w A + (width w - level w (dual A)), ?_, ?_⟩
  · intro A T p
    have := hf _ _ (midopt d p)
    have := level_le d p
    dsimp only
    omega
  intro A T X S p q l
  dsimp only
  rw [eq p,eq q]
  obtain ⟨a,ae⟩ := level_mono d p q l.le
  obtain ⟨b,be⟩ := level_mono d q.flip p.flip (reverse p q (mb d) l.le)
  have := level_le d p.flip
  have le : middle w A ≤ middle w X :=
    sup_le_sup_right (inf_le_inf_right _ l.le) _
  rcases le.eq_or_lt with e|lt
  · have diff : ¬ (level w A = level w X ∧ level w S = level w T) :=
      fun h => l.ne (detect d p q l.le (ae h.1) (be h.2).symm e)
    rw [e]; omega
  · have := strict _ _ _ _ (midopt d p) (midopt d q) lt
    omega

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
  have cut : n ≤ g w.HD - g (cdK w.D) := by
    apply Nat.find_min' ex
    refine ⟨fun A => g A - g (cdK w.D), ?_, ?_⟩
    · intro A T p
      rcases (OptTop p).eq_or_lt with e|l
      · rw [e]
      · exact Nat.sub_le_sub_right (inc (p.enlarge inf_le_right) hd l).le _
    intro A T Y S p q l
    have low : cdK w.D ≤ A := reverse p.flip (best w.D) (bound _) (OptTop p.flip)
    have lo : g (cdK w.D) ≤ g A := low.eq_or_lt.elim (fun e => by rw [e])
      (fun lt => (inc hd.flip (p.enlarge inf_le_right) lt).le)
    have := inc (p.enlarge inf_le_right) (q.enlarge inf_le_right) l
    dsimp only
    omega
  by_cases h : g w.HN ≤ g w.HD + width w
  · exact ⟨g,fun _ _ _ _ p q l => inc p q l,h⟩
  refine ⟨fun A => k - g (rev A), ?_, ?_⟩
  · intro A T Y S p q l
    dsimp only
    rw [eq p,eq q]
    have := dec p q l
    have := lim p.flip
    omega
  dsimp only
  rw [eq (Nopt d), eq hd]
  have h1 := lim (Nopt d)
  have h2 := lim hd.flip
  have h3 : g (cdK w.D) ≤ g w.HD := (Stationary.val_pair w.D).eq_or_lt.elim
    (fun e => (congrArg g e).le) (fun l => (inc hd.flip hd l).le)
  change k - g (cdK w.N) ≤ k - g (cdK w.D) + width w
  unfold k at *
  omega

private theorem um : w.U ≤ w.D :=
  (Stationary.centerK _).trans ((lower d).1.trans (best w.D).right)

omit d in
private theorem same {x y : P} (idx : A.relIndex T = 2)
    (hx : x ∈ T) (hy : y ∈ T) (a : x ∉ A) (b : y ∉ A) : x * y⁻¹ ∈ A := by
  obtain ⟨z,_,h⟩ := relIndex_eq_two_iff.mp idx
  have k {u} (hu : u ∈ T) (ho : u ∉ A) : u * z ∈ A :=
    (h u hu).elim (fun h => h.1) (fun h => (ho h.1).elim)
  simpa [mul_assoc] using A.mul_mem (k hx a) (A.inv_mem (k hy b))

omit d in
private theorem two_log (w : Witness P) (h : Nat.log 2 (A.relIndex T) = 1) :
    A.relIndex T = 2 := by
  obtain ⟨k,he⟩ := (w.two.to_subgroup T).index (A.subgroupOf T)
  change A.relIndex T = 2 ^ k at he
  rw [he, Nat.log_pow (by decide : 1 < 2)] at h
  rw [he,h]; rfl

private theorem uid : w.R.relIndex w.U = 2 := by
  have h : w.R ⊓ w.U = w.R ⊓ w.W := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,mem_B.mpr ⟨(um d hx.2).2, (mem_B.mp hx.1).2.1,
        centralizer_le (show w.N ≤ ⊤ from le_top) (mem_B.mp hx.1).2.2⟩⟩
    · intro hx
      exact ⟨hx.1,mem_B.mpr ⟨(d.br.safe hx.2).1, (mem_B.mp hx.1).2.1,
        centralizer_le (show w.M ≤ ⊤ from le_top) (mem_B.mp hx.1).2.2⟩⟩
  have e := N12.index_card_inf w.R w.U
  rw [h, centerRule.card_inside w.iso.some, ← N12.index_card_inf w.R w.W,
    two_log w d.br.rank.1] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e

private theorem splitSD {x : P} (hx : x ∈ w.SD) : ∃ u ∈ w.U, ∃ z ∈ w.W, x = u * z := by
  by_cases h : x ∈ w.U
  · exact ⟨x,h,1,w.W.one_mem,(mul_one x).symm⟩
  have ne : ¬ w.W ≤ w.U := by
    intro le
    have a : w.W ≤ w.R := by
      intro y hy
      have l : w.M ⊔ w.N ≤ centralizer ({y} : Set P) :=
        sup_le (fun z hz => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (mem_B.mp (le hy)).2.2 z hz))
          (fun z hz => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (mem_B.mp hy).2.2 z hz))
      rw [d.br.full] at l
      exact mem_B.mpr ⟨mem_top _, (mem_B.mp hy).2.1, mem_centralizer_iff.mpr
        fun z hz => mem_centralizer_singleton_iff.mp (l hz)⟩
    have := two_log w d.br.rank.1
    rw [relIndex_eq_one.mpr a] at this
    contradiction
  obtain ⟨z,hz,o⟩ := SetLike.not_le_iff_exists.mp ne
  have sd : z ∈ w.SD := mem_B.mpr ⟨d.br.safe hz,(mem_B.mp hz).2.1,
    centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2⟩
  exact ⟨_,same (two_log w d.hs) hx sd h o,z,hz,by simp⟩

open scoped commutatorElement

private theorem transv (t : P) {x : P} (hx : x ∈ w.U) : ⁅t,x⁆ ∈ w.R := by
  by_cases h : x ∈ w.R
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_B.mp h).2.2 t (mem_top _))]
    exact one_mem _
  have n := centerRule.inside_normal w.M
  exact same (uid d) (n.conj_mem x hx t) hx (fun k => h (by
    simpa [mul_assoc] using (centerRule.inside_normal (⊤ : Subgroup P)).conj_mem _ k t⁻¹)) h

private theorem fixesU (t : P) {x : P} (hx : x ∈ w.U) : Commute (t ^ 2) x := by
  have k := mem_B.mp (transv d t hx)
  have l : Commute t ⁅t,x⁆ := mem_centralizer_iff.mp k.2.2 t (mem_top _)
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    t ^ 2 * x * (t ^ 2)⁻¹ = t * ⁅t,x⁆ * t⁻¹ * ⁅t,x⁆ * x := by
      simp only [commutatorElement_def,pow_two,mul_inv_rev,mul_assoc,
        inv_mul_cancel_left,inv_mul_cancel,mul_one]
    _ = x := by rw [l.mul_inv_cancel, ← sq, k.2.1, one_mul]

omit d in
private theorem move {t : P} (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M)
    (odd : f t ^ 2 ≠ 1) {x : P} (hx : x ∈ cen w.M) (ht : Commute t x) :
    x ∈ cen (⊤ : Subgroup P) := by
  apply mem_centralizer_iff.mpr
  intro y _
  have g (k : ℕ) (eq : f y = f t ^ k) : y * x = x * y := by
    have m : y * (t ^ k)⁻¹ ∈ w.M := (ker _).mp
      (by rw [map_mul,map_inv,map_pow,eq,mul_inv_cancel])
    have a : Commute (y * (t ^ k)⁻¹) x := mem_centralizer_iff.mp hx _ m
    simpa using (a.mul_left (ht.pow_left k)).eq
  rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 →
      b = 1 ∨ b = a ∨ b = a ^ 2 ∨ b = a ^ 3) (f t) (f y) odd with h|h|h|h
  · exact mem_centralizer_iff.mp hx _ ((ker _).mp h)
  · exact g 1 (by simpa)
  · exact g 2 h
  · exact g 3 h

private theorem parity (f : P →* Four) (ker : ∀ x, f x = 1 ↔ x ∈ w.M)
    {t : P} (odd : f t ^ 2 ≠ 1) :
    ∃ u ∈ w.U, ¬ Commute t u ∧ ∀ y ∈ even f, Commute y u := by
  have ne : ¬ w.U ≤ w.R := by
    intro l
    have h := uid d
    rw [relIndex_eq_one.mpr l] at h
    contradiction
  obtain ⟨u,hu,no⟩ := SetLike.not_le_iff_exists.mp ne
  obtain ⟨_,sq,ce⟩ := mem_B.mp hu
  refine ⟨u,hu,fun k => no (mem_B.mpr ⟨mem_top _,sq,move f ker odd ce k⟩),?_⟩
  intro y hy
  rcases (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → b ^ 2 = 1 → b = 1 ∨ b = a ^ 2)
    (f t) (f y) odd hy with h|h
  · exact mem_centralizer_iff.mp ce _ ((ker _).mp h)
  · have m : y * (t ^ 2)⁻¹ ∈ w.M := (ker _).mp
      (by rw [map_mul,map_inv,map_pow,h,mul_inv_cancel])
    have a : Commute (y * (t ^ 2)⁻¹) u := mem_centralizer_iff.mp ce _ m
    simpa using a.mul_left (fixesU d t hu)

private theorem minQ : 4 * Nat.card w.HD ≤ Nat.card w.HN := by
  have z := four d (Mopt d) (fun l => d.br.moving (l.trans (best w.D).left))
  rwa [sup_eq_left.mpr (upper d).1, ← cardHN d] at z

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
  have o : Opt w.N (measure w.D) Y T := by
    refine ⟨p,le_antisymm (nb d p) ?_⟩
    rw [← (Nopt d).eq,← size,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (step lt)
  exact ⟨t,(Nopt d).left ht,odd,_,_,o,inf_le_left,inf_le_right,⟨w.HN.pow_mem ht _,
    show f (t ^ 2) ^ 2 = 1 by
      rw [map_pow]
      exact (by decide : ∀ a : Four, (a ^ 2) ^ 2 = 1) _⟩,le,le_inf (upper d).2 (fun x hx => show f x ^ 2 = 1 by
        rw [(ker _).mpr ((best w.D).left hx).1,one_pow]),
        Or.inr ⟨⟨inf_le_left,fun l => odd (l ht).2⟩,size,ht⟩⟩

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
  have eidx : w.M.relIndex Y = 2 := by
    apply relIndex_eq_two_iff.mpr
    refine ⟨_,st,fun y hy => ?_⟩
    rw [← ker,← ker,map_mul,map_pow]
    exact (by decide : ∀ a b : Four, a ^ 2 ≠ 1 → b ^ 2 = 1 →
      Xor (b * a ^ 2 = 1) (b = 1)) _ _ o (ev hy)
  have k := card_cut w.M Y
  rw [eidx,ri.2] at k
  have xL : w.HD ≤ Y ⊓ w.M := le_inf xy ((best w.D).left.trans inf_le_left)
  have n : 0 < Nat.card w.HD := Nat.card_pos
  obtain ⟨l,hl,lo⟩ := SetLike.exists_of_lt (show w.HD < Y ⊓ w.M from
    ⟨xL,fun h => by have := card_le_of_le h; omega⟩)
  have neq : l ∉ w.HM := fun a => lo (d.meet.ge ⟨a,yj hl.1⟩)
  exact ⟨t,tn,o,Y,T,p,yj,ct,xy,st,ri.2,alt.imp And.left And.right,@cov,⟨l,hl.1,hl.2,neq⟩⟩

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
  have q : Opt w.N (measure w.D) A K := by
    refine ⟨p,le_antisymm (nb d p) ?_⟩
    rw [← s.opt.eq,s.size,show 4 * Nat.card w.HD * Nat.card T =
      2 * Nat.card w.HD * (2 * Nat.card T) by ring]
    exact Nat.mul_le_mul (step lt) k
  exact no (reverse s.opt q (nb d) (s.cover q lt inf_le_left) xk)

omit d in
private theorem centerK (X : Subgroup P) : V X ≤ cdK X :=
  Stationary.intoK inf_le_left
    (inf_le_right.trans (centralizer_le (best X).left))

private theorem generate (_s : Slice w t Y T) (lm : l ∈ w.M) (lo : l ∉ w.HM)
    (hx : x ∈ cdK w.M) (co : Commute l x) : x ∈ V w.M := by
  have idx : w.HM.relIndex w.M = 2 := by
    have n := rel_ne_zero w.HM w.M
    have k : w.HM.relIndex w.M ≠ 1 := fun e => lo (relIndex_eq_one.mp e lm)
    have := d.small
    omega
  have h {z} (hz : z ∈ w.HM) : Commute z x :=
    mem_centralizer_iff.mp (Mopt d |>.cent hx) z hz
  refine ⟨(Mopt d).right hx,mem_centralizer_iff.mpr fun z hz => ?_⟩
  by_cases a : z ∈ w.HM
  · exact h a
  simpa using ((h (same idx hz lm a lo)).mul_left co).eq

private theorem kernel (s : Slice w t Y T) : cdK w.M ⊓ T = V w.M := by
  obtain ⟨l,ly,lm,lo⟩ := s.ell
  have lx : l ∉ w.HD := fun k => lo ((upper d).1 k)
  exact le_antisymm (fun x hx => generate d s lm lo hx.1
    (mem_centralizer_iff.mp (s.opt.cent hx.2) _ ly)) (fun x hx =>
      ⟨centerK _ hx, fixed d s ly lx ((lower d).1 (centerK _ hx))
        (mem_centralizer_iff.mp hx.2 _ lm)⟩)

private theorem kerfix (s : Slice w t Y T) (hy : y ∈ Y) (out : y ∉ w.HD)
    (hx : x ∈ cdK w.M) : Commute y x ↔ x ∈ V w.M :=
  ⟨fun h => (kernel d s).le ⟨hx,fixed d s hy out ((lower d).1 hx) h⟩,
    fun h => mem_centralizer_iff.mp (s.opt.cent ((kernel d s).ge h).2) _ hy⟩

private theorem vsize (s : Slice w t Y T) : Nat.card (cdK w.M) = 4 * Nat.card (V w.M) := by
  have k := (best w.D).eq.trans s.opt.eq.symm
  rw [s.size,mul_comm 4,mul_assoc] at k
  have e := Nat.eq_of_mul_eq_mul_left Nat.card_pos k
  have u : cdK w.M ⊔ T = cdK w.D := by
    refine le_antisymm (sup_le (lower d).1
      (reverse ((best w.D).enlarge inf_le_right) s.opt (nb d) s.xy)) ?_
    rw [d.join]; exact sup_le_sup_left s.ct _
  have : (cdK w.M).Normal := CD.bottomRule.inside_normal w.M
  have z := product T (cdK w.M)
  rw [sup_comm,u,e,inf_comm,kernel d s] at z
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := T))
  rw [← z]; ring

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
  have eq : (delta w.M y).ker = (V w.M).subgroupOf (cdK w.M) := by
    ext a
    rw [MonoidHom.mem_ker,mem_subgroupOf]
    exact commutatorElement_eq_one_iff_mul_comm.trans (kerfix d s hy out a.property)
  rw [← index_ker,eq]
  change (V w.M).relIndex (cdK w.M) = 4
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((Escape.card_index (centerK w.M)).trans (vsize d s))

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
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrArg S.subtype eq
    have z1 : g x ≠ 1 := by simpa using h0
    have z2 : g (g x) ≠ 1 := by simpa using h0
    have z3 : g (g (g x)) ≠ 1 := by simpa using h0
    have d1 : g (g x) ≠ g x := fun a => h1 (g.injective a)
    have d2 : g (g (g x)) ≠ g x := fun a => h (g.injective a)
    have d3 : g (g (g x)) ≠ g (g x) := fun a => d1 (g.injective a)
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [f] at e; grind)
  have a := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin,n] at a
  omega

omit d in
private theorem compat {g : P ≃* P} (k : g (MulAut.conj y x) = MulAut.conj y (g x)) :
    g ⁅y,x⁆ = ⁅y,g x⁆ := by
  change g (MulAut.conj y x * x⁻¹) = MulAut.conj y (g x) * (g x)⁻¹
  rw [map_mul,map_inv,k]

omit d in
private theorem compat' (a : Commute ⁅t,l⁆ (MulAut.conj l (MulAut.conj t x))) :
    MulAut.conj t ⁅l,x⁆ = ⁅l,MulAut.conj t x⁆ := by
  apply compat
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul]
  rw [show t*l = ⁅t,l⁆ * (l*t) by rw [commutatorElement_def]; group, map_mul,
    MulAut.mul_apply]
  rw [map_mul (MulAut.conj) l t,MulAut.mul_apply]
  exact a.mul_inv_cancel

omit d in
private theorem compat2 (g z : P) :
    MulAut.conj g ⁅g ^ 2,z⁆ = ⁅g ^ 2,MulAut.conj g z⁆ := by
  apply compat
  rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,
    (Commute.self_pow g 2).eq]

omit d in
private theorem sq_conj (g z : P) :
    MulAut.conj g (MulAut.conj g z) = MulAut.conj (g ^ 2) z := by
  rw [← MulAut.mul_apply,← map_mul,← sq]

private theorem m2 (_s : Slice w t Y T) (h : x ∈ w.M) : x ^ 2 ∈ w.HM := by
  by_cases k : x ∈ w.HM
  · exact w.HM.pow_mem k 2
  have idx : w.HM.relIndex w.M = 2 := by
    have n := rel_ne_zero w.HM w.M
    have g : w.HM.relIndex w.M ≠ 1 := fun e => k (relIndex_eq_one.mp e h)
    have := d.small
    omega
  simpa [pow_two] using same idx h (w.M.inv_mem h) k (mt inv_mem_iff.mp k)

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
  have eight (z : P) (hz : z ∈ S) : g (g (g (g (g (g (g (g z))))))) = z := by
    obtain ⟨b,rfl⟩ := hz
    unfold g
    rw [sq_conj,sq_conj,sq_conj,sq_conj,sq_conj,sq_conj,sq_conj]
    exact (show Commute _ _ from mem_centralizer_iff.mp
      ((Mopt d).cent (delta_mem _ (t^2) b.property)) _ eighth).mul_inv_cancel
  have h := small_orbit S (range_size d s s.st o) g stable eight
    (show ⁅t ^ 2,x⁆ ∈ S from ⟨⟨x,hx⟩,rfl⟩)
  rw [show g = MulAut.conj t from rfl,sq_conj,MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.mp h

omit d in
private theorem swap_delta {g h : P} (hx : x ∈ cdK w.M)
    (k : MulAut.conj g ⁅h,x⁆ = ⁅h,MulAut.conj g x⁆) :
    ⁅g,⁅h,x⁆⁆ = ⁅h,⁅g,x⁆⁆ := by
  change MulAut.conj g ⁅h,x⁆ * ⁅h,x⁆⁻¹ = _
  rw [k]
  let i : cdK w.M := ⟨_,(CD.bottomRule.inside_normal w.M).conj_mem _ hx g⟩
  let j : cdK w.M := ⟨_,hx⟩
  exact (map_mul (delta w.M h) i j⁻¹ |>.trans
    (congrArg (fun z => delta w.M h i * z) (map_inv (delta w.M h) j))).symm

private theorem commuteB (_s : Slice w t Y T) {g : P} (lm : l ∈ w.M)
    (hx : x ∈ cdK w.M) : MulAut.conj g ⁅l,x⁆ = ⁅l,MulAut.conj g x⁆ := by
  have h : ⁅g,l⁆ ∈ w.HM := by
    have j := CD.topRule.inside_normal w.M
    by_cases a : l ∈ w.HM
    · exact w.HM.mul_mem (j.conj_mem _ a g) (inv_mem a)
    have idx : w.HM.relIndex w.M = 2 := by
      have n := rel_ne_zero w.HM w.M
      have k : w.HM.relIndex w.M ≠ 1 := fun e => a (relIndex_eq_one.mp e lm)
      have := d.small
      omega
    exact same idx (w.normalM.conj_mem _ lm g) lm
      (fun z => a (by simpa [mul_assoc] using j.conj_mem _ z g⁻¹)) a
  have n := CD.bottomRule.inside_normal w.M
  exact compat' (mem_centralizer_iff.mp ((Mopt d).cent
    (n.conj_mem _ (n.conj_mem _ hx g) l)) _ h)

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
    _ = ⁅l ^ 2,x⁆ := by
      simp only [commutatorElement_def,pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    _ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr b

omit d in
private theorem sq_delta {g : P} (hx : x ∈ cdK w.M) : ⁅g,x ^ 2⁆ = ⁅g,x⁆ ^ 2 :=
  map_pow (delta w.M g) (⟨x,hx⟩ : cdK w.M) 2

private theorem sqV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : x ^ 2 ∈ V w.M := by
  refine ⟨w.M.pow_mem ((Mopt d).right hx) _,mem_centralizer_iff.mpr fun z hz =>
    commutatorElement_eq_one_iff_mul_comm.mp ?_⟩
  rw [sq_delta hx]
  exact (mem_B.mp (alphaU d s out hz hx)).2.1

private theorem betaU (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t ^ 2,x⁆ ∈ w.U := by
  have v := betaV d s out hx
  refine mem_B.mpr ⟨v.1,?_,v.2⟩
  rw [← sq_delta hx]
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp (s.opt.cent ((kernel d s).ge (sqV d s out hx)).2) _ s.st)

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
  have eq : ⁅l,⁅t,x⁆⁆ = ⁅t ^ 2,⁅t,x⁆⁆ := by
    rw [← ka,← kb]
    have aa := centerK _ (show ⁅l,x⁆ ∈ V w.M from ⟨(mem_B.mp a).1,(mem_B.mp a).2.2⟩)
    have bb := delta_mem _ (t^2) hx
    let i : cdK w.M := ⟨_,aa⟩
    let j : cdK w.M := ⟨_,bb⟩
    have eq : delta w.M t (i * j⁻¹) = 1 := commutatorElement_eq_one_iff_mul_comm.mpr z
    rw [map_mul,map_inv,mul_inv_eq_one] at eq
    exact eq
  have out' : (t ^ 2)⁻¹ * l ∉ w.HD := fun h =>
    out (inv_mem_iff.mp ((w.M.mul_mem_cancel_right lm).mp ((best w.D).left h).1))
  apply no
  apply (kerfix d s (Y.mul_mem (Y.inv_mem s.st) ly) out' y).mp
  have e : l * ⁅t,x⁆ * l⁻¹ = t^2 * ⁅t,x⁆ * (t^2)⁻¹ :=
    mul_right_cancel (show _ * ⁅t,x⁆⁻¹ = _ * ⁅t,x⁆⁻¹ from eq)
  change _ * _ = _ * _
  calc
    _ = (t^2)⁻¹ * (l * ⁅t,x⁆ * l⁻¹) * l := by group
    _ = _ := by rw [e]; group

omit d in
private def act (M : Subgroup P) [M.Normal] (g : P) (le : A ≤ cdK M) : A →* P :=
  (delta M g).comp (inclusion le)

omit d in
private theorem act_size {M : Subgroup P} [M.Normal] (g : P) (le : A ≤ cdK M) :
    Nat.card (act M g le).range = (centralizer ({g} : Set P)).relIndex A := by
  have e : (act M g le).ker = (centralizer ({g} : Set P)).subgroupOf A := by
    ext z
    rw [MonoidHom.mem_ker,mem_subgroupOf,mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm.trans eq_comm
  rw [← index_ker,e]; rfl

omit d in
private theorem norm_eq (hx : x ∈ cdK w.M) (g : P) :
    ⁅g,⁅g,x⁆ * x ^ 2⁆ = ⁅g ^ 2,x⁆ := by
  have i : Commute x (MulAut.conj g x) := mem_centralizer_iff.mp
    ((best w.M).cent ((CD.bottomRule.inside_normal w.M).conj_mem _ hx g))
      _ (Stationary.val_pair _ hx)
  have k : ⁅g,x⁆ * x ^ 2 = x * MulAut.conj g x := by
    rw [i.eq,commutatorElement_def,MulAut.conj_apply]; group
  change MulAut.conj g (⁅g,x⁆ * x^2) * (⁅g,x⁆ * x^2)⁻¹ = MulAut.conj (g^2) x * x⁻¹
  rw [k,i.eq,map_mul,sq_conj,← i.eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

private theorem normV (s : Slice w t Y T) (out : t ^ 2 ∉ w.M)
    (hx : x ∈ cdK w.M) : ⁅t,x⁆ * x ^ 2 ∈ V w.M :=
  mul_mem (thetaV d s out hx) (sqV d s out hx)

private theorem big (s : Slice w t Y T) (out : t ^ 2 ∉ w.M) :
    4 ≤ (centralizer ({t} : Set P)).relIndex (V w.M) := by
  have o : t ^ 2 ∉ w.HD := fun h => out ((best w.D).left h).1
  rw [← act_size t (centerK w.M),← range_size d s s.st o]
  apply card_le_of_le
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨_,normV d s out a.property⟩,norm_eq a.property t⟩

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
  have l : w.D ≤ w.HN := by
    by_contra h
    exact lt ⟨inf_le_left,fun i => h (i.trans inf_le_right)⟩
  exact ⟨eq,e,l,vt.trans e.le⟩

omit d in
private theorem vmem (e : X ≃* Y) (z : X) : (e z : P) ∈ V Y ↔ (z : P) ∈ V X := by
  constructor
  · intro h
    refine ⟨z.property,mem_centralizer_iff.mpr fun x hx => ?_⟩
    exact congrArg X.subtype (e.injective (by
      rw [map_mul,map_mul]
      exact Subtype.ext (mem_centralizer_iff.mp h.2 _ (e ⟨x,hx⟩).property)) :
        (⟨x,hx⟩ : X) * z = z * ⟨x,hx⟩)
  · intro h
    refine ⟨(e z).property,mem_centralizer_iff.mpr fun y hy => ?_⟩
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have k : x * z = z * x := Subtype.ext (mem_centralizer_iff.mp h.2 _ x.property)
    exact congrArg Y.subtype (show (⟨y,hy⟩ : Y) * e z = e z * ⟨y,hy⟩ by
      rw [← hx,← map_mul,← map_mul,k])

omit d in
private theorem vcard (e : X ≃* Y) : Nat.card (V X) = Nat.card (V Y) := by
  have eq : send e (V X) = V Y := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (vmem e x).mpr hx
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy.1⟩
      exact ⟨x,(vmem e x).mp (by rw [hx]; exact hy),congrArg Y.subtype hx⟩
  exact (send_card e (show V X ≤ X from inf_le_left)).symm.trans
    (congrArg (fun A : Subgroup P => Nat.card A) eq)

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
  have r : Nat.card (cdK w.N) ≤ Nat.card ↥(V w.M ⊔ V w.N) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Z w))
    rw [e, mul_right_comm,mul_comm (4 * Nat.card (Z w))]
    exact (Nat.mul_le_mul_left _ k').trans h
  have a := eq_of_le_of_card_ge l r
  rw [a,e,mul_right_comm,mul_comm (4 * Nat.card ↥(V w.M ⊓ V w.N))] at h
  exact ⟨a,le_antisymm (Nat.le_of_mul_le_mul_left h Nat.card_pos) k'⟩

private theorem all_beta (tn : t ∈ w.N) (hx : x ∈ V w.M) :
    ∃ b ∈ cdK w.M, ⁅t,x⁆ = ⁅t ^ 2,b⁆ := by
  have l : (delta w.M (t ^ 2)).range ≤ (act w.M t (centerK w.M)).range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,normV d s out a.property⟩,norm_eq a.property t⟩
  have e : (delta w.M (t ^ 2)).range = (act w.M t (centerK w.M)).range := by
    apply eq_of_le_of_card_ge l
    rw [range_size d s s.st (fun h => out ((best w.D).left h).1),act_size]
    have i : Z w ≤ centralizer ({t} : Set P) := fun z hz =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hz.2.2 _ tn).symm
    apply (relIndex_le_of_le_left i (rel_ne_zero _ _)).trans
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((Escape.card_index (show Z w ≤ V w.M from inf_le_left)).trans (genN d s out tn).2)).le
  obtain ⟨b,hb⟩ := e.ge (show ⁅t,x⁆ ∈ (act w.M t (centerK w.M)).range from ⟨⟨x,hx⟩,rfl⟩)
  exact ⟨b,b.property,hb.symm⟩

private theorem squareZ (tn : t ∈ w.N) (hx : x ∈ V w.M) : x ^ 2 ∈ Z w := by
  obtain ⟨b,hb,e⟩ := all_beta d s out tn hx
  have co : Commute t (x ^ 2) := commutatorElement_eq_one_iff_mul_comm.mp (by
    rw [sq_delta (centerK _ hx),e]; exact (mem_B.mp (betaU d s out hb)).2.1)
  have v := (V w.M).pow_mem hx 2
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := fun e => out ((ker _).mp (by rw [map_pow]; exact e))
  exact ⟨v,(Nopt d).right ((regular d s out).2.2.2 v),
    centralizer_le (show w.N ≤ ⊤ from le_top) (move f ker odd v.2 co)⟩

private abbrev F (w : Witness P) := w.U ⊔ Z w

omit d s out in
private theorem F_le (w : Witness P) : F w ≤ V w.M :=
  sup_le (fun _ hx => ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩) inf_le_left

omit d s out in
private theorem Vnormal (X : Subgroup P) [X.Normal] : (V X).Normal := by
  constructor
  intro y hy g
  refine ⟨Subgroup.Normal.conj_mem inferInstance _ hy.1 _,mem_centralizer_iff.mpr ?_⟩
  intro z hz
  have a := mem_centralizer_iff.mp hy.2 _ (Subgroup.Normal.conj_mem
    (inferInstance : X.Normal) _ hz g⁻¹)
  have e := congrArg (fun x => g * x * g⁻¹) a
  group at e
  simpa only [zpow_neg_one,mul_assoc] using e

private theorem decomp (tn : t ∈ w.N) (hx : x ∈ cdK w.N) :
    ∃ v ∈ V w.M, ∃ z ∈ V w.N, v * z = x := by
  have := Vnormal w.N
  exact mem_sup_of_normal_right.mp ((genN d s out tn).1.ge hx)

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
  have k : (Z w).relIndex (F w) = 2 := by
    rw [F,relIndex_sup_right]; exact i
  have r := relIndex_mul_relIndex (Z w) (F w) (V w.M) le_sup_right (F_le w)
  have j : (Z w).relIndex (V w.M) = 4 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((Escape.card_index (show Z w ≤ V w.M from inf_le_left)).trans (genN d s out tn).2)
  rw [k,j] at r
  omega

private theorem rootF (hx : x ∈ V w.M) (hy : y ∈ V w.N) (eq : x ^ 2 = y ^ 2) :
    x ∈ F w := by
  have vc := (regular d s out).2.2.2
  have k := vc hx
  have m := centerK _ hy
  have a := (cdK w.N).mul_mem k ((cdK w.N).inv_mem m)
  have sd : x * y⁻¹ ∈ w.SD := by
    refine mem_B.mpr ⟨(best w.D).right ((lower d).2 a),?_,
      centralizer_le (regular d s out).2.2.1 ((Nopt d).cent a)⟩
    rw [(kmul w.N k ((cdK w.N).inv_mem m)).mul_pow,inv_pow,eq,mul_inv_cancel]
  obtain ⟨u,hu,z,hz,e⟩ := splitSD d sd
  have a : x = u * (z * y) := by rw [← mul_assoc,← e,inv_mul_cancel_right]
  have v : z * y ∈ V w.M :=
    ((V w.M).mul_mem_cancel_left (F_le w (mem_sup_left hu))).mp (a ▸ hx)
  have n : z * y ∈ V w.N :=
    mul_mem (show z ∈ V w.N from ⟨(mem_B.mp hz).1,(mem_B.mp hz).2.2⟩) hy
  rw [a]
  exact mul_mem (mem_sup_left hu) (mem_sup_right (show z * y ∈ Z w from ⟨v,n⟩))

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
  have k : a ^ n = b ^ n := by
    apply e.injective
    rw [map_pow,map_pow,eb]
    exact Subtype.ext (by rw [coe_pow,coe_pow];exact he)
  exact congrArg X.subtype k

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
  have W {z : P} (h : z ∈ F w) : ∃ y ∈ V w.N, z ^ (2*n) = y ^ (2*n) := by
    have := centerRule.inside_normal w.M
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_sup_of_normal_left.mp h
    exact ⟨y,hy.2,by rw [pow_mul,pow_mul,
      (show Commute u y from mem_centralizer_iff.mp hy.1.2 _ (mem_B.mp hu).1).mul_pow,
      (mem_B.mp hu).2.1,one_mul]⟩
  intro v hv
  by_cases k : v ∈ F w
  · exact W k
  obtain ⟨z,hz,eq⟩ := W (same (Findex d s out tn) hv (sqV d s out hb) k outb)
  have m := (V w.M).mul_mem hv ((V w.M).inv_mem (sqV d s out hb))
  refine ⟨_,(V w.N).mul_mem hz (squareZ d s out tn ha).2,?_⟩
  calc
    v ^ (2*n) = (v * (b^2)⁻¹ * b^2) ^ (2*n) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [(kmul w.M (centerK _ m) (centerK _ (sqV d s out hb))).mul_pow,
        eq,e,(kmul w.N (centerK _ hz) (centerK _ (squareZ d s out tn ha).2)).mul_pow]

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
  have p : ∀ v ∈ V w.M, ∃ y ∈ V w.N, v ^ (2 * 2^k) = y ^ (2 * 2^k) := by
    intro v _
    exact ⟨1,one_mem _,by rw [← hk,pow_mul,pow_card_eq_one',one_pow]⟩
  obtain ⟨y,hy,e⟩ := r k p _ (sqV d s out hx)
  exact a (rootF d s out (sqV d s out hx) hy e)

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
  have o : ⁅t,b⁆ ∉ F w := by
    intro i
    have f := (F w).mul_mem i (powF d s out tn hb)
    exact no (((F w).mul_mem_cancel_right ((F w).inv_mem f)).mp (mem_sup_right z))
  refine ⟨b,hb,o,fun a => o (mem_sup_left (mem_B.mpr
    ⟨(thetaV d s out hb).1,?_,(thetaV d s out hb).2⟩))⟩
  rw [← sq_delta hb]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp a.2.2 _ tn)

private theorem alphaZ (lm : l ∈ w.M) (hx : x ∈ cdK w.M) : ⁅l,x⁆ ∈ Z w := by
  have h := mem_B.mp (alphaU d s out lm hx)
  have co : Commute t ⁅l,x⁆ := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [swap_delta hx (commuteB d s lm hx)]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (thetaV d s out hx).2 _ lm)
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := fun e => out ((ker _).mp (by rw [map_pow]; exact e))
  exact ⟨⟨h.1,h.2.2⟩,(um d (alphaU d s out lm hx)).2,
    centralizer_le (show w.N ≤ ⊤ from le_top) (move f ker odd h.2.2 co)⟩

private theorem invol (tn : t ∈ w.N) : ∃ b ∈ cdK w.M, b ^ 2 = 1 ∧ b ∉ V w.M := by
  have n : ¬ w.U ≤ w.R := by
    intro i
    have := uid d
    rw [relIndex_eq_one.mpr i] at this
    contradiction
  obtain ⟨u,hu,o⟩ := SetLike.not_le_iff_exists.mp n
  have v := F_le w (mem_sup_left hu)
  have k := (regular d s out).2.2.2 v
  let e := w.iso.some
  obtain ⟨b,hb⟩ := e.surjective ⟨u,(Nopt d).right k⟩
  refine ⟨b,(Escape.rule_mem CD.bottomRule e b).mp (by rw [hb];exact k),?_,?_⟩
  · have b2 : b ^ 2 = 1 := e.injective (by
      rw [map_pow,hb,map_one]
      exact Subtype.ext (by rw [coe_pow,coe_one]; exact (mem_B.mp hu).2.1))
    rw [← coe_pow,b2,coe_one]
  · intro a
    have z := (vmem e b).mpr a
    rw [hb] at z
    obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
    have odd : f t ^ 2 ≠ 1 := fun e => out ((ker _).mp (by rw [map_pow]; exact e))
    exact o (mem_B.mpr ⟨mem_top _,(mem_B.mp hu).2.1,move f ker odd v.2
      (mem_centralizer_iff.mp z.2 _ tn)⟩)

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
  have i : (V w.M).relIndex A = 2 := by
    have a := step lt
    rw [vsize d s] at a
    have h := Nat.le_of_mul_le_mul_right
      ((Escape.card_index va).le.trans (by omega : Nat.card A ≤ 2 * Nat.card (V w.M)))
      Nat.card_pos
    have k := rel_ne_zero (V w.M) A
    have y : (V w.M).relIndex A ≠ 1 := fun h => o (relIndex_eq_one.mp h ua)
    omega
  by_cases h : x ∈ V w.M
  · exact ⟨x,h,rfl⟩
  exact ⟨_,same i (show x ∈ A from ⟨hx,hz⟩) ua h o, by
    rw [(kmul w.M hx (inv_mem hu)).mul_pow,inv_pow,e,inv_one,mul_one]⟩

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
  have z : (x : P) ^ 2 ∈ Z w := by
    rw [← coe_pow,p]
    change w.M.subtype ⁅a,q⁆ ∈ Z w
    rw [map_commutatorElement]
    exact alphaZ d s out a.property ((Escape.rule_mem CD.bottomRule e q).mp (by rw [hq]; exact y))
  obtain ⟨u,hu,eq⟩ := central_root d s out tn
    ((Escape.rule_mem CD.bottomRule e x).mp (by rw [hx];exact c)) z
  let u' : w.M := ⟨u,hu.1⟩
  have k : x ^ 2 = u' ^ 2 := Subtype.ext eq
  have he := congrArg e k
  rw [map_pow,hx,map_pow] at he
  exact notF (rootF d s out v ((vmem e u').mpr hu) (congrArg w.N.subtype he))

end O4.Small

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, equal weight, q = 4 and D = L;
L2/leaf_O4_review.md §4(b) for e = 1. -/
theorem leaf_O4_equalSmall (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalSmall w) : False := by
  have d := O4.Small.setup c hb plane hs h
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨t,tn,odd,Y,T,s⟩ := O4.Small.slice d f ker
  exact O4.Small.contradiction d s (fun m => odd (by rw [← map_pow]; exact (ker _).mpr m)) tn

namespace MixedTwo

open Subgroup L10 Stationary
variable {X Y A T C E Z : Subgroup P} {m n : ℕ} {w : Witness P}

private theorem measure_eq (X : Subgroup P) : O4.measure X = Stationary.val X := by
  have eq : Stationary.val X = CD.weight (CD.greatest X) := by
    unfold Stationary.val cdH cdK Rule.inside
    rw [card_map_of_injective X.subtype_injective, card_map_of_injective X.subtype_injective]
    rfl
  rw [eq]
  exact IsGreatest.csSup_eq ⟨⟨_, rfl⟩, by
    rintro _ ⟨a, rfl⟩
    exact Stationary.greatest_max a⟩

private theorem bound (X : Subgroup P) : Bound X (Stationary.val X) :=
  fun _ _ h => (pair h.left h.right h.cent).1

private theorem best (X : Subgroup P) : Opt X (Stationary.val X) (cdH X) (cdK X) :=
  ⟨⟨CD.topRule.inside_le _, CD.bottomRule.inside_le _, kcomm _⟩, rfl⟩

private theorem greatest (p : Opt X (Stationary.val X) A T) : A ≤ cdH X :=
  ((pair p.left p.right p.cent).2 p.eq.ge).1

private theorem anti (b : Bound X m) (p : Opt X m A T) (q : Opt X m C E)
    (h : A ≤ C) : E ≤ T := by
  have e := (p.join q b).eq.trans q.eq.symm
  rw [sup_eq_right.mpr h] at e
  exact (eq_of_le_of_card_ge (show T ⊓ E ≤ E from inf_le_right)
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos e).ge).ge.trans inf_le_left

private theorem twice {A X : Subgroup P} (h : A < X) : Nat.card A * 2 ≤ Nat.card X := by
  have hn := rel_ne_zero A X
  have ne : A.relIndex X ≠ 1 := mt relIndex_eq_one.mp h.not_ge
  exact (Nat.mul_le_mul_left _ (show 2 ≤ A.relIndex X by omega)).trans (card_idx h.le).le

private theorem two_cosets (idx : A.relIndex X = 2) {x y : P}
    (hx : x ∈ X) (nx : x ∉ A) (hy : y ∈ X) (ny : y ∉ A) : x * y ∈ A := by
  obtain ⟨z, _, hz⟩ := relIndex_eq_two_iff.mp idx
  have a := (hz x hx).resolve_right (fun h => nx h.1)
  have b := (hz y⁻¹ (X.inv_mem hy)).resolve_right
    (fun h => ny (A.inv_mem_iff.mp h.1))
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right] using
    A.mul_mem a.1 (A.inv_mem b.1)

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
  have ag : A ≤ G := by
    have d : w.HD ≤ G := (CD.topRule.inside_le _).trans (inf_le_right.trans hg.1.le)
    intro y hy
    by_cases h : y ∈ w.HD
    · exact d h
    exact (G.mul_mem_cancel_left xg).mp (d (two_cosets idx hx out hy h))
  have pg : Pair G A T := ⟨ag, t.trans (inf_le_right.trans hg.1.le), p.cent⟩
  have g : A ≤ cdH G := ((pair pg.left pg.right pg.cent).2
    ((bd ((best G).enlarge le_top).toPair).trans p.eq.ge)).1
  have hi := (w.le_lineMax (fun S => w.HN.relIndex (cdH S)) hg).trans hb.le
  have nz := rel_ne_zero w.HN (cdH G)
  have gn := (relIndex_eq_one.mp (show w.HN.relIndex (cdH G) = 1 by omega)).trans
    (CD.topRule.inside_le _)
  exact ne (greatest ⟨⟨le_inf p.left (g.trans gn), t, p.cent⟩, p.eq⟩)

-- Meeting a chain with H_D costs at most two strict steps: the complementary
-- joins in M have indices 1, 4, or 8 over H_D, never 2.
private def level (D A : Subgroup P) : ℕ :=
  if D.relIndex A = 1 then 0 else if D.relIndex A = 4 then 1 else 2

private theorem levels (hb : w.b = 1) (bd : Bound (⊤ : Subgroup P) (Stationary.val w.D))
    (card : Nat.card w.HM = Nat.card w.HD * 8)
    (p : Opt w.M (Stationary.val w.D) A T) :
    w.HD.relIndex A = 1 ∨ w.HD.relIndex A = 4 ∨ w.HD.relIndex A = 8 := by
  have bm : Bound w.M (Stationary.val w.D) :=
    fun _ _ h => bd ⟨h.left.trans le_top, h.right.trans le_top, h.cent⟩
  have q := p.join ((best w.D).enlarge inf_le_left) bm
  have le : A ⊔ w.HD ≤ w.HM :=
    ((pair q.left q.right q.cent).2 ((bm (best w.M).toPair).trans q.eq.ge)).1
  have idx : w.HD.relIndex w.HM = 8 :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_idx (le_sup_right.trans le)).trans card)
  have prod := relIndex_mul_relIndex _ _ _ le_sup_right le
  rw [idx] at prod
  letI := CD.topRule.inside_normal w.D
  rw [← relIndex_sup_right]
  have div : w.HD.relIndex (A ⊔ w.HD) ∣ 2 ^ 3 := ⟨_, prod.symm⟩
  obtain ⟨i, hi, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  interval_cases i
  · exact .inl eq
  · exact (narrow hb bd q le_sup_right eq).elim
  · exact .inr (.inl eq)
  · exact .inr (.inr eq)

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
      have a : level w.HD C < level w.HD Y := by
        apply lt_of_le_of_ne lev.1
        intro he
        have ca := card_cut w.HD C
        rw [eq, lev.2 he, card_cut] at ca
        exact (card_strict inc).ne ca.symm
      rw [← eq, eq']
      exact ⟨i, t, by omega⟩
    · exact ⟨i+1, t.step (cut p) lt (sup_le_sup_right dec _), by omega⟩

private theorem reverseChain (s : Chain X m A T n C E) :
    Chain X m E C n T A := by
  induction s with
  | start p => exact .start p.flip
  | step s p i d ih =>
    apply ih.pre p.flip _ i.le
    refine ⟨d, fun h => ?_⟩
    have eq := s.ends.2.eq.trans p.eq.symm
    rw [le_antisymm d h] at eq
    exact (card_strict i).ne (Nat.eq_of_mul_eq_mul_right Nat.card_pos eq)

private theorem restrictChain (s : Chain X m A T n C E) (l : C ≤ Y) (r : T ≤ Y) :
    Chain Y m A T n C E := by
  have cut {A T : Subgroup P} (p : Opt X m A T) (a : A ≤ Y) (t : T ≤ Y) :
      Opt Y m A T := ⟨⟨a, t, p.cent⟩, p.eq⟩
  have endLe {n : ℕ} {C E : Subgroup P} (s : Chain X m A T n C E) : E ≤ T := by
    induction s with
    | start => exact le_rfl
    | step _ _ _ d ih => exact d.trans ih
  induction s with
  | start p => exact .start (cut p l r)
  | step s p i d ih => exact (ih (i.le.trans l)).step (cut p l (d.trans ((endLe s).trans r))) i d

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
      have two (A : Subgroup P) : level w.HD A ≤ 2 := by
        unfold level
        split_ifs <;> decide
      exact ⟨_, _, _, _, _, sd, by
        have h₁ := two (L10.send w.iso.some.symm w.HN)
        have h₂ := two (L10.send w.iso.some.symm w.HN ⊔ cdK w.D)
        omega⟩
  obtain ⟨_, _, _, _, _, s, h⟩ := grow (Nat.card w.D + 1)
  exact (Nat.not_succ_le_self _ (h.trans (s.length.trans (card_le_of_le s.ends.2.left))))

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
  have il : w.HD.relIndex (w.HN ⊓ w.D) = 2 := by
    have e := card_idx (show w.HD ≤ w.HN ⊓ w.D from
      le_inf (left (Y := w.N) inf_le_right) (best w.D).left)
    have f := card_cut w.D w.HN
    rw [dj, ← e, cj, mul_assoc] at f
    have z : w.HD.relIndex (w.HN ⊓ w.D) * 4 = 8 := Nat.eq_of_mul_eq_mul_left Nat.card_pos f
    omega
  exact ⟨bd, j, ix, ch, cj, ce, il, (centerK w.M).trans bm, cn⟩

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
  have gen : w.M ⊔ w.HN = ⊤ := by
    apply top_unique
    rw [← c.full]
    refine sup_le le_sup_left ?_
    rw [← cyclic]
    exact sup_le le_sup_right (inf_le_left.trans le_sup_left)
  obtain ⟨u, hu⟩ := (by decide : ∃ u : Four, u ^ 2 ≠ 1)
  obtain ⟨x, hx⟩ := hf u
  obtain ⟨m, hm, t, ht, rfl⟩ := mem_sup_of_normal_left.mp
    (show x ∈ w.M ⊔ w.HN by rw [gen]; exact mem_top _)
  rw [map_mul, (hk _).mpr hm, one_mul] at hx
  exact ⟨t, ht, by rwa [hx]⟩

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
      _ = g x * x := by
        rw [r, ← mul_assoc, sq (mem (mem hx)), one_mul]
        exact mem_centralizer_iff.mp (mem_B.mp (mem hx)).2.2 _ (mem_B.mp hx).1
  have p := fix (w.U.mul_mem (mem hx) hx) ss
  rw [map_mul] at p
  exact ne (fix hx (mul_right_cancel (p.trans
    (mem_centralizer_iff.mp (mem_B.mp hx).2.2 _ (mem_B.mp (mem hx)).1))))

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
  have e : Nat.card A * (Nat.card (cdK w.N) * 2) = Stationary.val w.D := by
    rw [mul_comm _ 2, ← mul_assoc, half, a.j.eq]
  have size : Nat.card F = Nat.card (cdK w.N) * 2 :=
    le_antisymm (Nat.le_of_mul_le_mul_left
      ((a.bd ⟨p.left.trans le_top, p.right.trans le_top, p.cent⟩).trans e.ge) Nat.card_pos)
      (twice lt)
  refine ⟨F, ⟨p, by rw [size, e]⟩, inf_le_left, lt.le,
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_idx lt.le).trans size), ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F))
  rw [card_idx (show F ≤ cdK w.D from inf_le_left), a.ce, size, mul_assoc]
  norm_num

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
  have q : Opt w.N (Stationary.val w.D) Y S := by
    refine ⟨ps, le_antisymm (a.bd ⟨ps.left.trans le_top, ps.right.trans le_top, ps.cent⟩) ?_⟩
    have ce := card_idx l
    rw [i] at ce
    rw [← (best w.D).eq, ← ce]
    exact le_trans (le_of_eq (show Nat.card w.HD * (Nat.card T * 4) =
      Nat.card w.HD * 2 * (Nat.card T * 2) by ring)) (Nat.mul_le_mul (twice y) (twice lt))
  have bn : Bound w.N (Stationary.val w.D) :=
    fun _ _ h => a.bd ⟨h.left.trans le_top, h.right.trans le_top, h.cent⟩
  exact noThree hb a.bd a.ch a.j q p y ⟨inf_le_left, fun le => out (anti bn p q le)⟩ j

private abbrev diff (x y : P) := MulAut.conj x y * y⁻¹

omit [Finite P] in
private theorem diff_eq (x y : P) : diff x y = 1 ↔ x * y = y * x := by
  rw [diff, mul_inv_eq_one, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]

private theorem commE (w : Witness P) {x y : P} (hx : x ∈ cdK w.D) (hy : y ∈ cdK w.D) :
    x * y = y * x := mem_centralizer_iff.mp (kcomm w.D hy) _ (val_pair _ hx)

private theorem conjE (w : Witness P) (x : P) {y : P} (hy : y ∈ cdK w.D) :
    MulAut.conj x y ∈ cdK w.D := (CD.bottomRule.inside_normal w.D).conj_mem _ hy _

private theorem diffE (w : Witness P) (x : P) {y : P} (hy : y ∈ cdK w.D) :
    diff x y ∈ cdK w.D := (cdK w.D).mul_mem (conjE w x hy) ((cdK w.D).inv_mem hy)

private theorem diff_mul (w : Witness P) (x : P) {y z : P} (hy : y ∈ cdK w.D)
    (hz : z ∈ cdK w.D) : diff x (y * z) = diff x y * diff x z := by
  unfold diff
  rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (MulAut.conj x z),
    commE w (diffE w x hz) ((cdK w.D).inv_mem hy), mul_assoc]

private def diffHom (w : Witness P) (x : P) : cdK w.D →* P where
  toFun y := diff x y
  map_one' := by simp [diff]
  map_mul' y z := diff_mul w x y.property z.property

private theorem commDiff (w : Witness P) {x y z : P} (hz : z ∈ cdK w.D)
    (eq : MulAut.conj x (MulAut.conj y z) = MulAut.conj y (MulAut.conj x z)) :
    diff x (diff y z) = diff y (diff x z) := by
  unfold diff
  rw [map_mul, map_inv, map_mul, map_inv, eq, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, commE w ((cdK w.D).inv_mem (conjE w x hz)) hz,
    mul_assoc, commE w ((cdK w.D).inv_mem (conjE w x hz))
      ((cdK w.D).inv_mem (conjE w y hz)), ← mul_assoc,
    commE w hz ((cdK w.D).inv_mem (conjE w y hz)), mul_assoc]

private theorem diff_card (w : Witness P) (x : P) :
    Nat.card (diffHom w x).range = (cdK w.D ⊓ centralizer ({x} : Set P) : Subgroup P).relIndex
      (cdK w.D) := by
  have h : (diffHom w x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK w.D) := by
    ext y
    rw [MonoidHom.mem_ker, mem_subgroupOf, mem_centralizer_singleton_iff]
    exact (diff_eq _ _).trans eq_comm
  rw [← index_ker, h, inf_relIndex_left]
  rfl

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
  have e : Nat.card (↥(↑F : Set P)) = 5 := by
    change Nat.card F = 5
    simpa using size
  change Nat.card (↥(↑F : Set P)) ≤ Nat.card S at lower
  omega

omit [Finite P] in
private theorem squareConj (x y : P) :
    MulAut.conj (x ^ 2) y = MulAut.conj x (MulAut.conj x y) := by
  rw [pow_two, map_mul, MulAut.mul_apply]

private theorem fixHD (w : Witness P) {x y : P} (hx : x ∈ w.HD) (hy : y ∈ cdK w.D) :
    MulAut.conj x y = y := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  exact mem_centralizer_iff.mp (kcomm w.D hy) _ hx

private theorem agree (w : Witness P) {x y z : P}
    (h : x⁻¹ * y ∈ w.HD) (hz : z ∈ cdK w.D) :
    MulAut.conj x z = MulAut.conj y z := by
  have a := fixHD w h hz
  rw [map_mul, MulAut.mul_apply, map_inv] at a
  exact ((MulAut.conj x).symm_apply_eq.mp a).symm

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
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_cases hx : (x : P) = 1
    · have hy : (y : P) = 1 := of_decide_eq_true
        (show f y = true from h.symm.trans (decide_eq_true hx))
      exact hx.trans hy.symm
    · have hy : (y : P) ≠ 1 := fun e =>
        hx (of_decide_eq_true (show f x = true from h.trans (decide_eq_true e)))
      exact uniq _ x.property _ y.property hx hy
  have le := Nat.card_le_card_of_injective _ inj
  rw [cs] at le
  norm_num at le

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
    have eq : (t * l)⁻¹ * (l * t) ∈ w.HD := by
      simpa only [mul_inv_rev, mul_assoc] using r
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
    exact agree w eq hx
  exact action w ht t8 l2 tl ci fi (fixed ts nt) (fixed la nl)
    (fixed (A.mul_mem (A.inv_mem la) ts) nb)

end MixedTwo

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, no equal weight with a = 2, j = 4. -/
theorem leaf_O4_equalMixedTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalMixedTwo w) : False := by
  exact MixedTwo.finish c hb plane h

/- Rather than invoke the class-two exclusion after comparing third terms,
   compare the actions on the two CD bottoms directly. For index two the
   intersection of the M-bottom with N is exactly Z(M). -/
namespace O4Two

open Subgroup Stationary
open scoped commutatorElement

variable {w : Witness P} {A E X : Subgroup P}

private theorem measure_eq (X : Subgroup P) : O4.measure X = val X := by
  have h : O4.measure X = CD.weight (CD.greatest X) :=
    IsGreatest.csSup_eq ⟨Set.mem_range_self _, by
      rintro _ ⟨Y, rfl⟩
      exact N12.greatest_max X Y⟩
  exact h.trans (L12.optimal X).2.symm

private theorem two_gap (w : Witness P) {a b : ℕ} (h : a < b)
    (ha : ∃ i : ℕ, a = 2^i) (hb : ∃ i : ℕ, b = 2^i) : 2 * a ≤ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge fun h' =>
    h.not_ge (Nat.pow_le_pow_right (by decide) h'))

private theorem card_pow (w : Witness P) (A E : Subgroup P) :
    ∃ i : ℕ, Nat.card A * Nat.card E = 2^i := by
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup A)
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup E)
  exact ⟨i+j, by rw [pow_add, hi, hj]⟩

private theorem line_top (hb : w.b = 1) {G : Subgroup P} (hg : w.Intermediate G) :
    cdH G ≤ w.HN := by
  have h : w.HN.relIndex (cdH G) ≤ 1 :=
    (w.le_lineMax (fun L => w.HN.relIndex (cdH L)) hg).trans hb.le
  have := rel_ne_zero w.HN (cdH G)
  exact relIndex_eq_one.mp (by omega)

private theorem one_side (hb : w.b = 1) (he : E ≤ w.N) (hc : comm A E) :
    Nat.card A * Nat.card E ≤ val w.N := by
  by_cases h : A ≤ w.N
  · exact (pair h he hc).1
  obtain ⟨x, hx, out⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨G, hg, xg⟩ := w.covered x
  have gn := (line_top hb hg).trans (CD.topRule.inside_le _)
  have mm : val G ≤ val w.N :=
    (pair gn ((val_pair G).trans gn) (kcomm G)).1
  have lt : Nat.card ↥(A ⊓ G) * Nat.card E < val w.N := by
    by_contra! hi
    have p := pair (show A ⊓ G ≤ G from inf_le_right) (he.trans hg.1.le)
      (hc.trans (centralizer_le (show A ⊓ G ≤ A from inf_le_left)))
    exact out (gn ((p.2 (mm.trans hi)).1 ⟨hx, xg⟩))
  have small := two_gap w lt (card_pow w _ _) (card_pow w _ _)
  have i := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero G _)
  rw [relIndex_top_right, (w.index_line hg).2] at i
  rw [← L10.card_cut G A, mul_comm _ (G.relIndex A), mul_assoc]
  exact (Nat.mul_le_mul_right _ i).trans small

-- Joining with the optimal pair of N reduces the ambient bound to pairs
-- having one coordinate in N.
private theorem ambient (hb : w.b = 1) : val (⊤ : Subgroup P) ≤ val w.N := by
  let A := cdH (⊤ : Subgroup P)
  let E := cdK (⊤ : Subgroup P)
  let J := w.HN
  let C := cdK w.N
  have p : L10.Opt ⊤ (val (⊤ : Subgroup P)) A E := ⟨⟨le_top, le_top, kcomm _⟩, rfl⟩
  have q : L10.Opt ⊤ (val w.N) J C := ⟨⟨le_top, le_top, kcomm _⟩, rfl⟩
  have h := one_side hb (show E ⊓ C ≤ w.N from inf_le_right.trans (CD.bottomRule.inside_le _))
    (p.toPair.combine q.toPair).cent
  have k := one_side hb (show A ⊓ J ≤ w.N from inf_le_right.trans (CD.topRule.inside_le _))
    (p.flip.toPair.combine q.flip.toPair).cent
  apply Nat.le_of_mul_le_mul_right _ (show 0 < val w.N from Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    _ = (Nat.card A * Nat.card J) * (Nat.card E * Nat.card C) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := Nat.mul_le_mul (L10.card_join A J) (L10.card_join E C)
    _ = (Nat.card ↥(A ⊔ J) * Nat.card ↥(E ⊓ C)) *
        (Nat.card ↥(E ⊔ C) * Nat.card ↥(A ⊓ J)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul h k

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
  have cn : cdK w.N ≤ w.HM ⊓ w.HN := by
    have p := pair (sup_le (d.trans inf_le_right) (CD.bottomRule.inside_le _))
      (sup_le sub (CD.bottomRule.inside_le w.N)) (le_centralizer_iff.mpr
        (sup_le k.cent ((kcomm w.N).trans (centralizer_le l))))
    have e := p.1
    rw [← k.eq, mul_comm] at e
    exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left
      (Nat.le_of_mul_le_mul_left e Nat.card_pos)).ge
  have bd := (pair (sup_le (le_inf (CD.bottomRule.inside_le _) sub) (cn.trans d)) d k.cent).1
  unfold O4.strictWeight at h
  rw [measure_eq, measure_eq] at h
  have lo := ambient hb
  rw [k.eq] at bd
  have pos : 0 < val w.D := Nat.mul_pos Nat.card_pos Nat.card_pos
  have bad : 4 * val w.D ≤ val w.D := h.ge.trans (lo.trans bd)
  omega

private abbrev Z (X : Subgroup P) := X ⊓ centralizer (X : Set P)

private theorem z_le (X : Subgroup P) : Z X ≤ cdK X :=
  intoK inf_le_left (inf_le_right.trans (centralizer_le (CD.topRule.inside_le X)))

private theorem z_send {Y : Subgroup P} (e : X ≃* Y) (x : X) :
    (e x : P) ∈ Z Y ↔ (x : P) ∈ Z X := by
  have iff (H : Subgroup P) (y : H) : (y : P) ∈ Z H ↔ y ∈ center H := by
    rw [mem_center_iff]
    exact ⟨fun h z => Subtype.ext (mem_centralizer_iff.mp h.2 _ z.property),
      fun h => ⟨y.property, mem_centralizer_iff.mpr fun a ha =>
        congrArg H.subtype (h ⟨a,ha⟩)⟩⟩
  rw [iff, iff, mem_center_iff, mem_center_iff]
  constructor
  · intro h y
    exact e.injective (by rw [map_mul, map_mul]; exact h _)
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h]

private theorem rule_send {Y : Subgroup P} (r : Rule) (e : X ≃* Y) (x : X) :
    (e x : P) ∈ r.inside Y ↔ (x : P) ∈ r.inside X := by
  have iff (H : Subgroup P) (y : H) : (y : P) ∈ r.inside H ↔ y ∈ r.obj H := by
    constructor
    · rintro ⟨z,hz,eq⟩
      exact H.subtype_injective eq ▸ hz
    · exact fun h => ⟨y,h,rfl⟩
  rw [iff, iff, ← r.transport e, mem_map_equiv, e.symm_apply_apply]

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

private theorem zr_eq (X : Subgroup P) : zr.inside X = Z X := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property, mem_centralizer_iff.mpr fun z hz =>
      congrArg X.subtype (mem_center_iff.mp hy ⟨z,hz⟩)⟩
  · intro hx
    exact ⟨⟨x,hx.1⟩, mem_center_iff.mpr fun z =>
      Subtype.ext (mem_centralizer_iff.mp hx.2 _ z.property), rfl⟩

private theorem z_card (w : Witness P) : Nat.card (Z w.M) = Nat.card (Z w.N) := by
  rw [← zr_eq, ← zr_eq]
  exact zr.card_inside w.iso.some

private theorem checkW (c : w.Branch 1 1) {x : P} (hx : x ∈ centralizer (w.W : Set P)) :
    x ∈ w.N := by
  obtain ⟨G, hg, xg⟩ := w.covered x
  exact fixed_only w c.toSafe c.rank.1.ge hg (zpowers_le.mpr xg)
    (le_centralizer_iff.mp (zpowers_le.mpr hx)) (mem_zpowers x)

private theorem zm_in (c : w.Branch 1 1) : Z w.M ≤ w.D := fun _ hx =>
  ⟨hx.1, checkW c (centralizer_le (c.safe.trans inf_le_left) hx.2)⟩

private theorem center_bot (c : w.Branch 1 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) : cdK w.M ⊓ w.N = Z w.M := by
  have out : ¬ w.W ≤ w.HM := by
    intro h
    have l : cdK w.M ≤ w.N := fun _ hx =>
      checkW c (centralizer_le h (kcomm _ hx))
    rw [sup_eq_right.mpr l] at full
    have := w.indexN
    rw [full, index_top] at this
    contradiction
  have fill := L12.fills (CD.topRule.inside_le w.M) he (c.safe.trans inf_le_left) out
  refine le_antisymm (le_inf (inf_le_left.trans (CD.bottomRule.inside_le _)) ?_)
    (le_inf (z_le _) ((zm_in c).trans inf_le_right))
  have co : w.W ≤ centralizer (w.N : Set P) := fun _ hx => (mem_B.mp hx).2.2
  refine le_trans ?_ (centralizer_le fill.ge)
  exact L12.cent_join (inf_le_right.trans (le_centralizer_iff.mp co))
    (inf_le_left.trans (kcomm _))

private theorem two_cover {T : Subgroup P} (le : T ≤ X)
    (h : ∀ x ∈ X, x ∉ T → ∀ y ∈ X, y ∉ T → y * x⁻¹ ∈ T) :
    T.relIndex X ≤ 2 := by
  by_cases sub : X ≤ T
  · rw [relIndex_eq_one.mpr sub]; decide
  obtain ⟨x,hx,ne⟩ := SetLike.not_le_iff_exists.mp sub
  have e := Escape.double_card le (X.inv_mem hx)
    (mt inv_mem_iff.mp ne) (fun y hy => or_iff_not_imp_left.mpr (h x hx ne y hy))
  exact Nat.le_of_mul_le_mul_right ((N12.index_card le).trans e).le Nat.card_pos

private theorem zrank (c : w.Branch 1 1) :
    w.R ≤ w.U ∧ w.R.relIndex w.U = 2 ∧ w.R ≤ w.W ∧ w.R.relIndex w.W = 2 := by
  have rw' : w.R ≤ w.W := by
    intro x hx
    exact mem_B.mpr ⟨checkW c (centralizer_le le_top (mem_B.mp hx).2.2),
      (mem_B.mp hx).2.1, centralizer_le le_top (mem_B.mp hx).2.2⟩
  have ru : w.R ≤ w.U := fun x hx =>
    mem_B.mpr ⟨(c.safe (rw' hx)).1, (mem_B.mp hx).2.1, centralizer_le le_top (mem_B.mp hx).2.2⟩
  obtain ⟨n,hn⟩ := (w.two.to_subgroup w.W).index (w.R.subgroupOf w.W)
  change w.R.relIndex w.W = 2^n at hn
  have hr := c.rank.1
  unfold Witness.r at hr
  rw [hn, Nat.log_pow (by decide : 1 < 2)] at hr
  subst n
  refine ⟨ru, ?_, rw', hn⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := w.R))
  rw [N12.index_card ru, centerRule.card_inside w.iso.some, ← N12.index_card rw', hn]
  rfl

private theorem prod_two {Y : Subgroup P} (hi : Y.relIndex X = 2)
    {x y : P} (hx : x ∈ X) (xn : x ∉ Y) (hy : y ∈ X) (yn : y ∉ Y) :
    x * y⁻¹ ∈ Y := by
  obtain ⟨a,_,ha⟩ := relIndex_eq_two_iff.mp hi
  have m := Y.mul_mem ((ha _ hx).resolve_right (fun h => xn h.1)).1
    (Y.inv_mem ((ha _ hy).resolve_right (fun h => yn h.1)).1)
  simpa [mul_assoc] using m

private theorem sq_fix (c : w.Branch 1 1) {u : P} (hu : u ∈ w.U) (x : P) :
    Commute (x^2) u := by
  by_cases hr : u ∈ w.R
  · exact mem_centralizer_iff.mp (mem_B.mp hr).2.2 _ (mem_top _)
  have n : x * u * x⁻¹ ∉ w.R := by
    intro h
    have := (centerRule.inside_normal (⊤ : Subgroup P)).conj_mem _ h x⁻¹
    exact hr (by simpa [mul_assoc] using this)
  have r : ⁅x,u⁆ ∈ w.R := prod_two (zrank c).2.1
    ((centerRule.inside_normal w.M).conj_mem _ hu x) n hu hr
  have co : Commute x ⁅x,u⁆ := mem_centralizer_iff.mp (mem_B.mp r).2.2 _ (mem_top _)
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [sq, Escape.mul_bracket, co.mul_inv_cancel, ← sq, (mem_B.mp r).2.1]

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
  have ru : w.U ≤ w.R := by
    intro u hu
    have ux : Commute x u := (mem_centralizer_iff.mp (kcomm _ hx) _ (uj hu)).symm
    refine mem_B.mpr ⟨mem_top _,(mem_B.mp hu).2.1,mem_centralizer_iff.mpr ?_⟩
    intro y _
    by_cases even : f y ^ 2 = 1
    · exact fix u hu _ ((kf _).mp (by rw [map_pow,even]))
    have e : (y*x⁻¹)^2 ∈ w.M := (kf _).mp (by
      rw [map_pow,map_mul,map_inv]
      exact (by decide : ∀ a b : Four, a^2 ≠ 1 → b^2 ≠ 1 → (b*a⁻¹)^2 = 1)
        _ _ odd even)
    simpa using ((fix u hu _ e).mul_left ux).eq
  have k := (zrank c).2.1
  rw [relIndex_eq_one.mpr ru] at k
  contradiction

private theorem even_split {v : P} (ht : v ∈ w.N) (ho : v ∉ w.M) (hv : v^2 ∈ w.M)
    {y : P} (hy : y ∈ w.N) (e : y^2 ∈ w.M) :
    y ∈ w.D ∨ y*v⁻¹ ∈ w.D := by
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  have e' := (kf _).mpr e
  have o := mt (kf _).mp ho
  have v' := (kf _).mpr hv
  rw [map_pow] at e' v'
  rcases (by decide : ∀ a b : Four, a^2 = 1 → b ≠ 1 → b^2 = 1 →
      a = 1 ∨ a * b⁻¹ = 1) _ _ e' o v' with h|h
  · exact Or.inl ⟨(kf _).mp h,hy⟩
  exact Or.inr ⟨(kf _).mp (by rw [map_mul,map_inv,h]), w.N.mul_mem hy (w.N.inv_mem ht)⟩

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
    have ax : Commute (a⁻¹ * b) x := by
      simpa [mul_assoc] using (p.inv_left.mul_left (fix _ dn)).mul_left q
    have : a⁻¹ * b ∈ A := ⟨(cdK G).mul_mem ((cdK G).inv_mem ha) hb',mem_centralizer_singleton_iff.mpr ax⟩
    have ab : Commute a b := mem_centralizer_iff.mp (kcomm G hb') _ (val_pair G ha)
    rw [← ab.inv_left.eq]
    exact this
  have inG := strict inf_le_left i xg (mem_centralizer_iff.mpr fun _ h =>
    mem_centralizer_singleton_iff.mp h.2)
  exact CD.topRule.inside_le w.N (line_top hb hg inG)

private abbrev I (w : Witness P) := Z w.M ⊓ Z w.N

private theorem middle (full : cdK w.M ⊔ w.N = ⊤) : Z w.N ⊓ w.HM ≤ I w := by
  intro x hx
  have mem : x ∈ w.D := ⟨CD.topRule.inside_le w.M hx.2,hx.1.1⟩
  have cm : w.M ≤ centralizer ({x} : Set P) := by
    intro m hm
    obtain ⟨b,hb,n,hn,rfl⟩ := mem_sup_of_normal_right.mp
      (show m ∈ cdK w.M ⊔ w.N by rw [full]; exact mem_top _)
    exact mem_centralizer_singleton_iff.mpr
      ((show Commute b x from (mem_centralizer_iff.mp (kcomm _ hb) _ hx.2).symm).mul_left
      (show Commute n x from mem_centralizer_iff.mp hx.1.2 _ hn))
  exact ⟨⟨mem.1,mem_centralizer_iff.mpr fun _ h => mem_centralizer_singleton_iff.mp (cm h)⟩,hx.1⟩

private theorem boundI (c : w.Branch 1 1) (he : O4.e w = 2)
    (full : cdK w.M ⊔ w.N = ⊤) : (I w).relIndex (Z w.N) ≤ 4 := by
  have sub : I w ≤ w.M ⊓ Z w.N := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have i := relIndex_le_of_le_left (middle full) (rel_ne_zero _ (w.M ⊓ Z w.N))
  rw [inf_comm (Z w.N) w.HM, rel_inf_of_le (X := w.HM)
    (show w.M ⊓ Z w.N ≤ Z w.N from inf_le_right)] at i
  have j := relIndex_le_of_le_right (show w.M ⊓ Z w.N ≤ w.M from inf_le_left)
    (rel_ne_zero w.HM _)
  have k : (w.M ⊓ Z w.N).relIndex (Z w.N) ≤ 2 := by
    apply two_cover inf_le_right
    intro a ha an b hb bn
    exact ⟨((even_split ha.1 (fun h => an ⟨h,ha⟩) (even_bot c (z_le _ ha))
      hb.1 (even_bot c (z_le _ hb))).resolve_left (fun h => bn ⟨h.1,hb⟩)).1,
      (Z w.N).mul_mem hb ((Z w.N).inv_mem ha)⟩
  rw [← relIndex_mul_relIndex _ _ _ sub inf_le_right]
  exact Nat.mul_le_mul (i.trans (j.trans he.le)) k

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
    have i : (G ⊓ cdK w.M).relIndex (cdK w.M) ≤ 2 := by
      rw [inf_relIndex_right]
      have h := relIndex_le_of_le_right (show cdK w.M ≤ ⊤ from le_top) (rel_ne_zero G _)
      rwa [relIndex_top_right, (w.index_line hg).2] at h
    exact middle full ⟨xn,strict inf_le_right i xm
      (centralizer_le (show G ⊓ cdK w.M ≤ G from inf_le_left) hx.2)⟩
  · intro x hx
    have k : I w ≤ centralizer (↑(w.M ⊔ w.N) : Set P) :=
      L12.cent_join (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    rw [c.full] at k
    exact ⟨hg.1.le hx.2.1,centralizer_le le_top (k hx)⟩

private theorem forth (w : Witness P) (x : P) : (x^2)^2 ∈ w.M := by
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  exact (kf _).mp (by rw [map_pow,map_pow]; exact (by decide : ∀ a : Four, (a^2)^2 = 1) _)

private theorem inI (c : w.Branch 1 1) {t : P} (ho : t^2 ∉ w.M)
    {x : P} (hx : x ∈ Z w.M) (co : Commute t x) : x ∈ I w := by
  obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
  have odd : f t ^ 2 ≠ 1 := by rw [← map_pow]; exact mt (kf _).mp ho
  refine ⟨hx, (zm_in c hx).2, mem_centralizer_iff.mpr ?_⟩
  intro y _
  obtain ⟨n,hn⟩ : ∃ n : ℕ, f y = f t ^ n := by
    rcases (by decide : ∀ a b : Four, a^2 ≠ 1 → b = 1 ∨ b = a ∨ b = a^2 ∨ b = a^3)
      _ _ odd with h|h|h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have d : y * (t^n)⁻¹ ∈ w.M := (kf _).mp (by rw [map_mul,map_inv,map_pow,hn,mul_inv_cancel])
  have e : Commute (y * (t^n)⁻¹) x := mem_centralizer_iff.mp hx.2 _ d
  simpa using (e.mul_left (co.pow_left n)).eq

private theorem kcomm' {x y : P} (hx : x ∈ cdK X) (hy : y ∈ cdK X) : Commute x y :=
  mem_centralizer_iff.mp (kcomm _ hy) _ (val_pair _ hx)

private theorem dif_mem (h : cdK w.M ⊓ w.N = Z w.M) {b : P} (hb : b ∈ cdK w.M)
    (x : P) : ⁅x,b⁆ ∈ Z w.M :=
  h.le ⟨(cdK w.M).mul_mem ((CD.bottomRule.inside_normal w.M).conj_mem _ hb x)
    ((cdK w.M).inv_mem hb), (Escape.old w _ _).2⟩

private theorem bsq (h : cdK w.M ⊓ w.N = Z w.M) {b : P} (hb : b ∈ cdK w.M) :
    b^2 ∈ Z w.M := by
  obtain ⟨f,_,kf⟩ := quotient_map w.N w.klein.some
  exact h.le ⟨pow_mem hb _,(kf _).mp (by rw [map_pow]; exact (by decide : ∀ a : Klein, a^2 = 1) _)⟩

private theorem dif_mul (h : cdK w.M ⊓ w.N = Z w.M) {a b : P}
    (ha : a ∈ cdK w.M) (hb : b ∈ cdK w.M) (t : P) :
    ⁅t,a*b⁆ = ⁅t,a⁆ * ⁅t,b⁆ := by
  rw [Escape.bracket_mul, (kcomm' ha (z_le _ (dif_mem h hb t))).mul_inv_cancel]

private theorem norm_eq (h : cdK w.M ⊓ w.N = Z w.M) {b : P}
    (hb : b ∈ cdK w.M) (t : P) :
    ⁅t^2,b⁆ = ⁅t,⁅t,b⁆ * b^2⁆ := by
  rw [sq,Escape.br_mul,dif_mul h (z_le _ (dif_mem h hb t)) (pow_mem hb _),sq,dif_mul h hb hb]

private def act (h : cdK w.M ⊓ w.N = Z w.M) (a : A ≤ cdK w.M) (x : P) :
    A →* P where
  toFun b := ⁅x, (b : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' b d := dif_mul h (a b.property) (a d.property) x

private theorem act_card (h : cdK w.M ⊓ w.N = Z w.M) (a : A ≤ cdK w.M) (x : P) :
    Nat.card (act h a x).range = (centralizer ({x} : Set P) ⊓ A).relIndex A := by
  have e : (act h a x).ker = (centralizer ({x} : Set P)).subgroupOf A := by
    ext b
    rw [MonoidHom.mem_ker,mem_subgroupOf,mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm.trans eq_comm
  rw [← index_ker,e,inf_relIndex_right]
  rfl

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
  have s : S = Z w.M := by
    apply eq_of_le_of_card_ge sub
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    rw [← low, N12.index_card (z_le _), low]
    exact (N12.index_card (show S ≤ cdK w.M from inf_le_right)).ge.trans
      (Nat.mul_le_mul_right _ (ranks.trans high))
  have same := eq_of_le_of_card_ge incl (by rw [act_card,act_card,eq,r]; exact i)
  refine ⟨c, he, ht, ho, h, fun _ hg => zg c hb he full hg, r, low,
    fun x hx => (mem_centralizer_singleton_iff.mp (s.ge hx).1).symm, ?_⟩
  intro x hx
  obtain ⟨b,e⟩ := same.ge (show ⁅t,x⁆ ∈ (act h (z_le _) t).range from ⟨⟨x,hx⟩,rfl⟩)
  exact ⟨b,b.property,e.symm⟩

private abbrev small (w : Witness P) := w.U ⊔ I w

private theorem u_le (w : Witness P) : w.U ≤ Z w.M :=
  fun _ hx => ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩

private theorem small_le (w : Witness P) : small w ≤ Z w.M := sup_le (u_le _) inf_le_left

private theorem split_small {x : P} (hx : x ∈ small w) :
    ∃ u ∈ w.U, ∃ i ∈ I w, u*i = x := by
  have : w.U.Normal := centerRule.inside_normal _
  exact mem_sup_of_normal_left.mp hx

private theorem small_sq {x : P} (hx : x ∈ Z w.M) :
    x ∈ small w ↔ ∃ z ∈ I w, z^2 = x^2 := by
  constructor
  · intro h
    obtain ⟨u,hu,i,hi,rfl⟩ := split_small h
    exact ⟨i,hi,by rw [(kcomm' (z_le _ (u_le w hu)) (z_le _ hi.1)).mul_pow,
      (mem_B.mp hu).2.1,one_mul]⟩
  rintro ⟨z,hz,e⟩
  have xz := (Z w.M).mul_mem hx ((Z w.M).inv_mem hz.1)
  have m : x*z⁻¹ ∈ w.U := mem_B.mpr ⟨xz.1,by
    rw [(kcomm' (z_le _ hx) (z_le _ hz.1)).inv_right.mul_pow, inv_pow,e,mul_inv_cancel],xz.2⟩
  simpa using (small w).mul_mem (mem_sup_left m) (mem_sup_right hz)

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

private theorem cpow_le (n : ℕ) : (cpow n).inside X ≤ A ↔ ∀ z ∈ Z X, z^n ∈ A := by
  rw [← zr_eq]
  change (closure {x | ∃ z ∈ center X, z^n = x}).map X.subtype ≤ A ↔ _
  rw [map_le_iff_le_comap,closure_le]
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    rw [← map_pow]
    exact h (show z^n ∈ {x | ∃ y ∈ center X, y^n = x} from ⟨z,hz,rfl⟩)
  · rintro h _ ⟨z,hz,rfl⟩
    change X.subtype (z^n) ∈ A
    rw [map_pow]
    exact h _ ⟨z,hz,rfl⟩

private theorem pow_transfer {Y : Subgroup P} (e : X ≃* Y) (r : Rule) {n : ℕ}
    (h : ∀ x ∈ r.inside X, x^n = 1) : ∀ y ∈ r.inside Y, y^n = 1 := by
  intro y hy
  let x := e.symm ⟨y,r.inside_le _ hy⟩
  have eq : (e x : P) = y := congrArg Y.subtype (e.apply_symm_apply _)
  have hx := h _ ((rule_send r e x).mp (eq.symm ▸ hy))
  have hx' : x^n = 1 := Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hx)
  rw [← eq, ← Subgroup.coe_pow, ← map_pow, hx', map_one, Subgroup.coe_one]

namespace Data

variable {t : P} (a : Data w t)
include a

private theorem sqI {x : P} (hx : x ∈ Z w.M) : x^2 ∈ I w := by
  obtain ⟨b,hb,e⟩ := a.onto _ hx
  refine inI a.branch a.odd (pow_mem hx _) (commutatorElement_eq_one_iff_mul_comm.mp ?_)
  rw [sq,dif_mul a.ker (z_le _ hx) (z_le _ hx), e, ← dif_mul a.ker hb hb, ← sq]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (a.fix _ (bsq a.ker hb))

private theorem even {x y : P} (hx : x ∈ Z w.M) (hy : y ∈ w.N) (hy' : y^2 ∈ w.M) :
    Commute y x := by
  rcases even_split (w.N.pow_mem a.nt 2) a.odd (forth w t) hy hy' with h|h
  · exact mem_centralizer_iff.mp hx.2 y h.1
  have s : Commute (y*(t^2)⁻¹) x := mem_centralizer_iff.mp hx.2 _ h.1
  simpa using s.mul_left (a.fix x hx)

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
    have fx (x : P) (hx : x ∈ w.HN) (hn : x ∉ L) : f x ^ 2 ≠ 1 := by
      rw [← map_pow]
      exact fun e => hn ⟨hx,mem_centralizer_iff.mpr fun z hz =>
        (a.even hz (CD.topRule.inside_le _ hx) ((hf _).mp e)).symm⟩
    apply two_cover inf_le_left
    intro u hu un v hv vn
    have j := w.HN.mul_mem hv (w.HN.inv_mem hu)
    exact ⟨j,mem_centralizer_iff.mpr fun _ hz =>
      (a.even hz (CD.topRule.inside_le _ j) ((hf _).mp (by
        rw [map_pow,map_mul,map_inv]
        exact (by decide : ∀ a b : Four, a^2 ≠ 1 → b^2 ≠ 1 → (b*a⁻¹)^2 = 1)
          _ _ (fx u hu un) (fx v hv vn)))).symm⟩
  have hi := relIndex_le_of_le_left sub (rel_ne_zero _ (Z w.M))
  rw [a.rank,inf_relIndex_right] at hi
  have lo := hi.trans (relIndex_le_of_le_right (show Z w.M ≤ cdK w.N ⊔ Z w.M from le_sup_right)
    (rel_ne_zero (cdK w.N) _))
  have k := (pair (show L ≤ w.N from inf_le_left.trans (CD.topRule.inside_le _))
    (sup_le (CD.bottomRule.inside_le _) m)
    (sup_le ((kcomm w.N).trans (centralizer_le (show L ≤ w.HN from inf_le_left)))
      (le_centralizer_iff.mp inf_le_right))).1
  unfold val at k
  rw [← N12.index_card (show L ≤ w.HN from inf_le_left),
    ← N12.index_card (show cdK w.N ≤ cdK w.N ⊔ Z w.M from le_sup_left),
    ← mul_assoc, mul_comm (Nat.card L), mul_assoc, mul_assoc] at k
  have lt := Nat.le_of_mul_le_mul_right k (Nat.mul_pos Nat.card_pos Nat.card_pos)
  omega

private theorem decomposition : cdK w.N = Z w.M ⊔ Z w.N := by
  apply Eq.symm
  apply eq_of_le_of_card_ge (sup_le a.bot (z_le _))
  have low := a.rank
  unfold I at low
  rw [inf_comm,inf_relIndex_right] at low
  rw [← CD.bottomRule.card_inside w.iso.some,← N12.index_card (z_le w.M),a.idx,
    z_card,← N12.index_card (show Z w.N ≤ Z w.M ⊔ Z w.N from le_sup_right)]
  exact Nat.mul_le_mul_right _ (low.ge.trans (relIndex_le_of_le_right le_sup_left (rel_ne_zero _ _)))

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
  have j : (I w).relIndex (small w) = 2 := by
    unfold small
    rw [relIndex_sup_right,← inf_relIndex_right,e,r.2.1]
  rw [j,a.rank] at i
  omega

private theorem large : ∃ x ∈ Z w.M, x ∉ small w := by
  apply SetLike.not_le_iff_exists.mp
  intro h
  have := a.idx_small
  rw [relIndex_eq_one.mpr h] at this
  contradiction

private theorem splitC {x : P} (hx : x ∈ cdK w.N) :
    ∃ y ∈ Z w.M, ∃ z ∈ Z w.N, y*z = x := by
  have : (Z w.N).Normal := (zr_eq w.N) ▸ zr.inside_normal w.N
  rw [a.decomposition] at hx
  exact mem_sup_of_normal_right.mp hx

private theorem cap {n : ℕ} (h : ∀ x ∈ Z w.M, x^n = 1) :
    ∀ b ∈ cdK w.M, b^n = 1 := by
  have hz := pow_transfer w.iso.some zr (n := n) (by rw [zr_eq]; exact h)
  rw [zr_eq] at hz
  apply pow_transfer w.iso.some.symm CD.bottomRule
  intro x hx
  obtain ⟨y,hy,z,hz',rfl⟩ := a.splitC hx
  rw [(kcomm' (a.bot hy) (z_le _ hz')).mul_pow,h _ hy,hz _ hz',one_mul]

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
  have nz : r.inside w.M ≠ ⊥ := by
    intro zero
    apply Nat.find_min ex (show k < Nat.find ex by omega)
    exact fun x hx => mem_bot.mp ((cpow_le _).mp zero.le x hx)
  apply descent w a.branch.minimal r r _ nz rfl eq.symm
  intro G hg
  refine le_antisymm ?_ (sub _ (a.center G hg).ge)
  apply (cpow_le _).mpr
  intro x hx
  exact (cpow_le _).mp le_rfl x ((a.center G hg).le hx).1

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
  have co : Commute t (x*v⁻¹) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change act a.ker (z_le _) t (⟨x,hx⟩ * ⟨v,small_le w hv⟩⁻¹) = 1
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact p
  have i := inI a.branch a.odd z co
  simpa using (small w).mul_mem (mem_sup_right i) hv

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
  have k : ⁅u*y,b⁆ ∈ w.W := by
    rw [Escape.mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (kcomm _ hb) _ hy),mul_one,mul_inv_cancel,one_mul]
    have : w.W.Normal := centerRule.inside_normal _
    exact Escape.flip_mem (Escape.norm_bracket w.W hu b)
  exact ⟨dif_mem a.ker hb _,(mem_B.mp k).1,(mem_B.mp k).2.2⟩

-- Pull the cyclic-side squares back along the kernel isomorphism. The
-- preimage of a square from the centre, or of a displacement on the
-- cyclic-side bottom, lies in the common centre.
private theorem pull_square (e : w.M ≃* w.N) (z : w.N) (hz : (z : P) ∈ Z w.N) :
    (e.symm (z^2) : P) ∈ I w := by
  rw [map_pow,Subgroup.coe_pow]
  exact a.sqI ((z_send e.symm z).mpr hz)

private theorem pull_diff (e : w.M ≃* w.N) (x : w.N) (hx : (x : P) ∈ cdK w.N) :
    (e.symm ⁅(⟨t,a.nt⟩ : w.N),x⁆ : P) ∈ I w := by
  rw [map_commutatorElement]
  change w.M.subtype ⁅e.symm ⟨t,a.nt⟩,e.symm x⁆ ∈ I w
  rw [map_commutatorElement]
  exact a.mcomm (e.symm _).property ((rule_send CD.bottomRule e.symm x).mpr hx)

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
  have p : d^2 = ((⟨i,hi.2.1⟩ : w.N)^2 * ⁅(⟨t,a.nt⟩ : w.N),x⁆) * ⟨z,hz.1⟩^2 := by
    apply Subtype.ext
    have br : (↑⁅(⟨t,a.nt⟩ : w.N),x⁆ : P) = ⁅t,b^2⁆ :=
      map_commutatorElement w.N.subtype ⟨t,a.nt⟩ x
    simp only [Subgroup.coe_mul,Subgroup.coe_pow,br]
    rw [eq,ei,← e,inv_mul_cancel_right]
  apply notPull
  change g (d^2) ∈ I w
  rw [p,map_mul,map_mul]
  exact mul_mem (mul_mem (transfer i hi) (a.pull_diff f x (a.bot (bsq a.ker hb)))) pull

end Data
end O4Two

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, strict weight, central-layer comparison. -/
theorem leaf_O4_strictTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictTwo w) : False := by
  obtain ⟨t,ht,ho⟩ := w.square_outside c.full
  exact (O4Two.setup c hb h.2 (O4Two.bottom_full c hb h.1) ht ho).finish

namespace O4Mixed

open Subgroup Stationary

variable {w : Witness P}

private theorem line_data (c : w.Branch 1 1) (hb : w.b = 1)
    {G : Subgroup P} (hg : w.Intermediate G) :
    val G = val w.N ∧ cdH G = w.HN ∧ cdK G = cdK w.N := by
  obtain ⟨eq, meet, le, _⟩ := line_eq w c.toSafe c.rank.1.ge hg
  have hi : w.HN.relIndex (cdH G) ≤ 1 :=
    (w.le_lineMax (fun L => w.HN.relIndex (cdH L)) hg).trans hb.le
  have nz := rel_ne_zero w.HN (cdH G)
  have ht : cdH G = w.HN := le_antisymm (relIndex_eq_one.mp (by omega))
    (meet.ge.trans inf_le_right)
  refine ⟨eq, ht, eq_of_le_of_card_ge le ?_⟩
  change Nat.card (cdH G) * Nat.card (cdK G) = Nat.card w.HN * Nat.card (cdK w.N) at eq
  rw [ht] at eq
  exact Nat.le_of_mul_le_mul_left eq.ge Nat.card_pos

private theorem half {A E X Y : Subgroup P} (w : Witness P)
    (lt : Nat.card A * Nat.card E < Nat.card X * Nat.card Y) :
    2 * (Nat.card A * Nat.card E) ≤ Nat.card X * Nat.card Y := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup A)
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup E)
  obtain ⟨x, hx⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup X)
  obtain ⟨y, hy⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup Y)
  rw [ha, he, hx, hy, ← pow_add, ← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at lt
  rw [ha, he, hx, hy, ← pow_add, ← pow_add, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) lt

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
  have lt : Nat.card ↥(G ⊓ A) * Nat.card E < val G := by
    apply lt_of_not_ge
    intro h
    exact out (((p.2 h).1.trans (ht.le.trans (CD.topRule.inside_le _))) ⟨hxg, hx⟩)
  have hi := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero G _)
  rw [relIndex_top_right, (w.index_line hg).2] at hi
  rw [← eq, ← N12.index_card_inf G A, mul_assoc]
  exact (Nat.mul_le_mul_right _ hi).trans (half w lt)

private theorem ambient (c : w.Branch 1 1) (hb : w.b = 1) {A E : Subgroup P}
    (hc : comm A E) : Nat.card A * Nat.card E ≤ val w.N := by
  have p : L10.Pair (⊤ : Subgroup P) A E := ⟨le_top, le_top, hc⟩
  have q : L10.Pair (⊤ : Subgroup P) w.HN (cdK w.N) := ⟨le_top, le_top, kcomm _⟩
  have p' : L10.Pair (⊤ : Subgroup P) E A := ⟨le_top, le_top, le_centralizer_iff.mp hc⟩
  have q' : L10.Pair (⊤ : Subgroup P) (cdK w.N) w.HN :=
    ⟨le_top, le_top, le_centralizer_iff.mp (kcomm _)⟩
  have h₁ := one_side c hb (inf_le_right.trans (CD.bottomRule.inside_le w.N))
    (p.combine q).cent
  have h₂ := one_side c hb (inf_le_right.trans (CD.topRule.inside_le w.N))
    (p'.combine q').cent
  apply Nat.le_of_mul_le_mul_right _ (show 0 < val w.N from Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    _ = (Nat.card A * Nat.card w.HN) * (Nat.card E * Nat.card (cdK w.N)) :=
      mul_mul_mul_comm _ _ _ _
    _ ≤ _ := Nat.mul_le_mul (prod_bound _ _) (prod_bound _ _)
    _ = (Nat.card ↥(A ⊔ w.HN) * Nat.card ↥(E ⊓ cdK w.N)) *
        (Nat.card ↥(E ⊔ cdK w.N) * Nat.card ↥(A ⊓ w.HN)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul h₁ h₂

private theorem measure_eq (X : Subgroup P) : O4.measure X = val X := by
  change _ = Nat.card (cdH X) * Nat.card (cdK X)
  rw [(L12.optimal X).2]
  exact IsGreatest.csSup_eq ⟨⟨CD.greatest X, rfl⟩, by
    rintro _ ⟨A, rfl⟩
    exact greatest_max A⟩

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
  have high : val w.M ≤ 2 * val w.D := by
    change Nat.card w.HM * Nat.card (cdK w.M) ≤ _
    rw [← N12.index_card_inf G w.HM, mul_assoc]
    exact Nat.mul_le_mul hi' (cut.trans_eq mid)
  have pos : 0 < val w.D := Nat.mul_pos Nat.card_pos Nat.card_pos
  omega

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
  have idx : (w.HM ⊓ w.HN).relIndex w.HN = (w.HM ⊓ w.HN).relIndex w.HM := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(w.HM ⊓ w.HN)))
    rw [N12.index_card inf_le_right, N12.index_card inf_le_left, eq]
  rw [idx, ← relIndex_mul_relIndex _ _ _ le inf_le_left, hi]
  exact Nat.mul_le_mul_right 4 ha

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
  have idx : (O4.I w).relIndex (cdK w.M) ≤ (w.HM ⊓ w.HN).relIndex w.HN := by
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < Nat.card (cdK w.N) * Nat.card ↥(w.HM ⊓ w.HN) from
        Nat.mul_pos Nat.card_pos Nat.card_pos)
    rw [O4.I, inf_relIndex_left, ← relIndex_sup_right, ← mul_assoc,
      N12.index_card le_sup_right, mul_comm (Nat.card (cdK w.N)), ← mul_assoc,
      N12.index_card inf_le_right]
    exact bound
  have le : O4.I w ≤ w.N ⊓ cdK w.M :=
    le_inf (inf_le_right.trans (CD.bottomRule.inside_le _)) inf_le_left
  have hi := idx.trans topIdx
  rw [← relIndex_mul_relIndex _ _ _ le inf_le_right, inf_relIndex_right, proj] at hi
  omega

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
  have fixed : MulAut.conj t (MulAut.conj t (b : P) * b) = MulAut.conj t (b : P) * b := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact mem_centralizer_iff.mp (kcomm _ hi.2) t ht
  have co : (b : P) * MulAut.conj t (b : P) = MulAut.conj t (b : P) * b :=
    mem_centralizer_iff.mp (kcomm _ ((CD.bottomRule.inside_normal w.M).conj_mem b b.property t))
      _ (val_pair _ b.property)
  rw [map_mul] at fixed
  have eq := mul_right_cancel (fixed.trans co.symm)
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at eq
  exact eq

private theorem factor {A E : Subgroup P} (lt : A < E) : 2 ≤ A.relIndex E := by
  have nz := rel_ne_zero A E
  have ne : A.relIndex E ≠ 1 := mt relIndex_eq_one.mp lt.not_ge
  omega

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
  have two : t ^ 2 ∈ centralizer ({u} : Set P) := by
    have h := fixed prod
    rw [map_mul] at h
    have he := mul_right_cancel (h.trans (mem_centralizer_iff.mp (mem_B.mp hu).2.2 _
      (centerRule.inside_le _ gu)))
    unfold g at he
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
    exact mem_centralizer_singleton_iff.mpr he
  have ml : w.M ≤ centralizer ({u} : Set P) := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (mem_B.mp hu).2.2 x hx)
  refine ⟨u, un hu, ml, two, fun h => out ?_⟩
  have nl : w.N ≤ centralizer ({u} : Set P) := gen.ge.trans (sup_le h (inf_le_left.trans ml))
  have all : ⊤ ≤ centralizer ({u} : Set P) := c.full.ge.trans (sup_le ml nl)
  exact ⟨mem_B.mpr ⟨mem_top _, (mem_B.mp hu).2.1, mem_centralizer_iff.mpr fun _ hx =>
    mem_centralizer_singleton_iff.mp (all hx)⟩, mem_B.mpr ⟨un hu, (mem_B.mp hu).2.1,
    mem_centralizer_iff.mpr fun _ hx => mem_centralizer_singleton_iff.mp (nl hx)⟩⟩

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
  have iz : Z.relIndex E ≤ 2 := by
    have hi := (Nat.mul_le_mul_right _ (factor xl)).trans_eq
      (relIndex_mul_relIndex _ _ _ xl.le inf_le_right)
    have hj := (Nat.mul_le_mul_left _ (factor ej)).trans_eq
      (relIndex_mul_relIndex _ _ _ (xl.le.trans inf_le_right) ej.le)
    omega
  obtain ⟨G, hg, bg⟩ := w.covered b
  obtain ⟨_, topEq, botEq⟩ := line_data c hb hg
  apply bn
  apply (topEq.le.trans (CD.topRule.inside_le w.N))
  apply into_top bg
  rw [botEq]
  rw [show Z = centralizer ({b} : Set P) ⊓ E from rfl, inf_relIndex_right] at iz
  exact (relIndex_le_of_le_right ce (rel_ne_zero _ _)).trans iz

end O4Mixed

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, mixed projection j = 4 forces a ≥ 4. -/
theorem leaf_O4_strictMixedSmall (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictMixedSmall w) : False := by
  exact O4Mixed.contradiction c hb h.2.1 (O4Mixed.small_top plane h.2.2)
    (O4Mixed.projection c hb h.1)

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

private theorem dbl (h : A < E) : 2 * Nat.card A ≤ Nat.card E := by
  have nz := rel_ne_zero A E
  have ne := mt relIndex_eq_one.mp h.not_ge
  rw [mul_comm, ← card h.le]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem step (w : Witness P) (A E : Subgroup P) :
    A.relIndex E = 1 ∨ A.relIndex E = 2 ∨ 4 ≤ A.relIndex E := by
  obtain ⟨k, hk⟩ := (w.two.to_subgroup E).index (A.subgroupOf E)
  change A.relIndex E = _ at hk
  rw [hk]
  rcases k with _ | _ | k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2 ≤ k + 1 + 1)))

private theorem measure (X : Subgroup P) : O4.measure X = m X := by
  rw [show m X = CD.weight (CD.greatest X) from (L12.optimal X).2]
  exact IsGreatest.csSup_eq ⟨Set.mem_range_self _, Set.forall_mem_range.mpr (L12.greatest_max X)⟩

private theorem line (hb : w.b = 1) (hg : w.Intermediate X) :
    cdH X = w.HN ∧ cdK X = C w ∧ m X = m w.N := by
  have hi : w.HN.relIndex (cdH X) ≤ w.b :=
    w.le_lineMax (fun Y => w.HN.relIndex (cdH Y)) hg
  have nz := rel_ne_zero w.HN (cdH X)
  have sub : cdH X ≤ w.HN := relIndex_eq_one.mp (by omega)
  have p := (CD.topRule.inside_le w.N)
  have k := (Stationary.val_pair X).trans (sub.trans p)
  have eq : m X = m w.N := le_antisymm
    (N12.pair_bound (sub.trans p) k (N12.commute_HK X)).1
    (N12.pair_bound (p.trans hg.1.le)
      ((CD.bottomRule.inside_le w.N).trans hg.1.le) (N12.commute_HK w.N)).1
  have top := le_antisymm sub ((N12.pair_bound (p.trans hg.1.le)
    ((CD.bottomRule.inside_le w.N).trans hg.1.le) (N12.commute_HK w.N)).2 eq.le)
  refine ⟨top, eq_of_le_of_card_ge (Stationary.intoK k ?_) ?_, eq⟩
  · change cdK X ≤ cent w.HN
    rw [← top]
    exact N12.commute_HK _
  · unfold m at eq
    rw [top] at eq
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq).ge

private theorem half {A E : Subgroup P} (w : Witness P) (h : Nat.card A * Nat.card E < m w.N) :
    2 * (Nat.card A * Nat.card E) ≤ m w.N := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup A)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup E)
  obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup w.HN)
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp (w.two.to_subgroup (C w))
  change Nat.card A * Nat.card E < Nat.card w.HN * Nat.card (C w) at h
  change _ ≤ Nat.card w.HN * Nat.card (C w)
  rw [ha,hb,hd,he,← pow_add,← pow_add] at h ⊢
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt
    (lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h')))

private theorem oneSide (hb : w.b = 1) (le : E ≤ w.N) (hc : E ≤ cent A) :
    Nat.card A * Nat.card E ≤ m w.N := by
  by_cases la : A ≤ w.N
  · exact (N12.pair_bound la le hc).1
  obtain ⟨x,hx,xn⟩ := Set.not_subset.mp (show ¬ (A : Set P) ⊆ w.N from la)
  obtain ⟨G,hg,xg⟩ := w.covered x
  have lt : Nat.card ↥(A ⊓ G) * Nat.card E < m w.N := by
    apply lt_of_not_ge
    intro ge
    have top := (N12.pair_bound (show A ⊓ G ≤ G from inf_le_right) (le.trans hg.1.le)
      (hc.trans (centralizer_le (show A ⊓ G ≤ A from inf_le_left)))).2
      ((line hb hg).2.2.le.trans ge)
    rw [(line hb hg).1] at top
    exact xn (CD.topRule.inside_le _ (top ⟨hx,xg⟩))
  have hi := relIndex_le_of_le_right (show A ≤ ⊤ from le_top) (rel_ne_zero G _)
  rw [relIndex_top_right,(w.index_line hg).2] at hi
  rw [← cut A G, mul_comm (Nat.card ↥(A ⊓ G)), mul_assoc]
  exact (Nat.mul_le_mul_right _ hi).trans (half w lt)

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
    _ = (Nat.card A * Nat.card w.HN) * (Nat.card E * Nat.card (C w)) := by
      unfold m; rw [mul_mul_mul_comm]
    _ ≤ _ := Nat.mul_le_mul (L10.card_join _ _) (L10.card_join _ _)
    _ = (Nat.card ↥(A ⊔ w.HN) * Nat.card ↥(E ⊓ C w)) *
        (Nat.card ↥(E ⊔ C w) * Nat.card ↥(A ⊓ w.HN)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul l₁ l₂

private theorem same (w : Witness P) : m w.M = m w.N :=
  congrArg₂ (· * ·) (CD.topRule.card_inside w.iso.some) (CD.bottomRule.card_inside w.iso.some)

private theorem sup_card (A E : Subgroup P) [E.Normal] :
    Nat.card ↥(A ⊔ E) = Nat.card E * E.relIndex A := by
  rw [← relIndex_sup_right, card le_sup_right]

private theorem bottom (la : A ≤ X) (le : E ≤ X) (hc : E ≤ cent A)
    (eq : m X ≤ Nat.card A * Nat.card E) : cdK X ≤ E := by
  have top := (N12.pair_bound la le hc).2 eq
  have h := (N12.pair_bound la (sup_le le (CD.bottomRule.inside_le X))
    (sup_le hc ((N12.commute_HK X).trans (centralizer_le top)))).1
  exact le_sup_right.trans (eq_of_le_of_card_ge le_sup_left
    (Nat.le_of_mul_le_mul_left (h.trans eq) Nat.card_pos)).ge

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
  have full : K w ⊔ w.N = ⊤ := by
    by_contra hf
    by_cases kn : K w ≤ w.N
    · have le := sup_le kn (CD.bottomRule.inside_le w.N)
      have k := bottom le (inf_le_right.trans (CD.topRule.inside_le w.N))
        r.cent r.eq.ge
      exact nc (k.trans (inf_le_left.trans (CD.topRule.inside_le _)))
    have hg : w.Intermediate (K w ⊔ w.N) :=
      ⟨⟨le_sup_right,fun le => kn (le_sup_left.trans le)⟩,lt_top_iff_ne_top.mpr hf⟩
    have hl := (N12.pair_bound
      (show K w ⊔ C w ≤ K w ⊔ w.N from sup_le_sup_left (CD.bottomRule.inside_le _) _)
      (inf_le_right.trans ((CD.topRule.inside_le w.N).trans hg.1.le)) r.cent).2
      ((line hb hg).2.2.le.trans r.eq.ge)
    exact kn (le_sup_left.trans (hl.trans ((line hb hg).1.le.trans (CD.topRule.inside_le _))))
  refine ⟨full,nc,?_,?_⟩
  · have t := (p.join q bd).eq.trans p.eq.symm
    rw [sup_card,show Nat.card w.HN = Nat.card w.HM from
      (CD.topRule.card_inside w.iso.some).symm,mul_assoc,
      mul_comm (w.HN.relIndex w.HM),← card (show I w ≤ K w from inf_le_left)] at t
    rw [inf_comm w.HM,inf_relIndex_right]
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos t)).symm
  · have t := (p.join q.flip bd).eq.trans p.eq.symm
    rw [sup_comm,sup_card,mul_assoc,mul_comm (w.HM.relIndex (C w))] at t
    have s := Nat.eq_of_mul_eq_mul_left Nat.card_pos t
    rw [← card (show K w ⊓ w.HN ≤ K w from inf_le_left)] at s
    rw [inf_relIndex_right]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos s

private theorem off (hi : A.relIndex E = 2) (hx : x ∈ E) (nx : x ∉ A)
    (hy : y ∈ E) (ny : y ∉ A) : x * y ∈ A := by
  obtain ⟨a,_,h⟩ := relIndex_eq_two_iff.mp hi
  have l := ((h x hx).resolve_right fun t => nx t.1).1
  have r := ((h y⁻¹ (E.inv_mem hy)).resolve_right fun t => ny (inv_mem_iff.mp t.1)).1
  simpa using A.mul_mem l (A.inv_mem r)

private theorem sq2 (hi : A.relIndex E = 2) (hx : x ∈ E) : x^2 ∈ A := by
  by_cases nx : x ∈ A
  · exact A.pow_mem nx _
  rw [pow_two]; exact off hi hx nx hx nx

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

private theorem memZ : x ∈ Z X ↔ x ∈ X ∧ x ∈ cent X := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,mem_centralizer_iff.mpr fun z hz =>
      congrArg X.subtype (mem_center_iff.mp hy ⟨z,hz⟩)⟩
  · rintro ⟨hx,hc⟩
    exact ⟨⟨x,hx⟩,mem_center_iff.mpr fun y =>
      Subtype.ext (mem_centralizer_iff.mp hc y y.property),rfl⟩

private theorem zK (X : Subgroup P) : Z X ≤ cdK X :=
  Stationary.intoK (zr.inside_le X) (fun _ hz =>
    centralizer_le (CD.topRule.inside_le X) (memZ.mp hz).2)

private theorem zD (c : w.Branch 1 1) : Z w.M ≤ w.D := by
  intro x hx
  obtain ⟨G,hg,xg⟩ := w.covered x
  refine ⟨(memZ.mp hx).1,Stationary.fixed_only w c.toSafe c.rank.1.ge hg
    (show G ⊓ Z w.M ≤ G from inf_le_left) ?_ (show x ∈ G ⊓ Z w.M from ⟨xg,hx⟩)⟩
  exact le_centralizer_iff.mpr fun y hy =>
    centralizer_le (c.safe.trans inf_le_left) (memZ.mp hy.2).2

private theorem sqK {b : P} (h : b ∈ K w) : b^2 ∈ T w := by
  obtain ⟨f,_,kf⟩ := quotient_map w.N w.klein.some
  exact ⟨(K w).pow_mem h _,w.M.pow_mem (CD.bottomRule.inside_le _ h) _,
    (kf _).mp (by rw [map_pow]; exact (by decide : ∀ u : Klein, u^2 = 1) _)⟩

private theorem ab {a b : P} (ha : a ∈ cdK X) (hb : b ∈ cdK X) : Commute a b :=
  mem_centralizer_iff.mp (N12.commute_HK X hb) _ (Stationary.val_pair X ha)

private theorem commute {a b : P} (ha : a ∈ cdH X) (hb : b ∈ cdK X) : Commute a b :=
  mem_centralizer_iff.mp (N12.commute_HK X hb) _ ha

private theorem proj (le : A ≤ w.M) (g : A ⊔ w.N = ⊤) :
    w.D.relIndex A = 4 := by
  rw [Witness.D,inf_comm,rel_inf_of_le le,← relIndex_sup_right,g,relIndex_top_right,w.indexN]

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
  have te : (T w).relIndex (K w) = 4 := by
    rw [T,inf_comm,inf_relIndex_right]; exact proj (CD.bottomRule.inside_le _) full
  refine ⟨c,hb,full,nc,he,je,te,?_,?_,j⟩
  · have h₁ := relIndex_mul_relIndex (F w) w.HM w.M inf_le_left (CD.topRule.inside_le _)
    have h₂ := relIndex_mul_relIndex (F w) w.D w.M inf_le_right inf_le_left
    rw [fe,he] at h₁
    rw [proj le_rfl c.full,h₁.symm] at h₂
    omega
  · have k : I w ≤ T w := le_inf inf_le_left
      (inf_le_inf (CD.bottomRule.inside_le _) (CD.bottomRule.inside_le _))
    have l : w.HM ⊓ w.HN ≤ F w := le_inf inf_le_left
      (inf_le_inf (CD.topRule.inside_le _) (CD.topRule.inside_le _))
    have h₁ := relIndex_mul_relIndex _ _ _ k (show T w ≤ K w from inf_le_left)
    have h₂ := relIndex_mul_relIndex _ _ _ l (show F w ≤ w.HM from inf_le_left)
    rw [te,i,← h₂,fe] at h₁
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h₁

private theorem splitM (d : Data w) (hx : x ∈ w.M) :
    ∃ b ∈ K w, ∃ y ∈ w.D, b*y = x := by
  obtain ⟨b,hb,y,hy,rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ K w ⊔ w.N by rw [d.full]; exact mem_top x)
  exact ⟨b,hb,y,⟨(w.M.mul_mem_cancel_left (CD.bottomRule.inside_le _ hb)).mp hx,hy⟩,rfl⟩

private theorem noW (d : Data w) : ¬ w.W ≤ w.HM := by
  intro le
  obtain ⟨x,hx,xn⟩ := Set.not_subset.mp (show ¬ (K w : Set P) ⊆ w.N from fun s =>
    (by have hi := d.te
        have sub : K w ≤ T w := le_inf le_rfl (le_inf (CD.bottomRule.inside_le _) s)
        rw [relIndex_eq_one.mpr sub] at hi; contradiction))
  obtain ⟨G,hg,xg⟩ := w.covered x
  apply xn
  apply Stationary.fixed_only w d.c.toSafe d.c.rank.1.ge hg
    (show G ⊓ K w ≤ G from inf_le_left) _ (show x ∈ G ⊓ K w from ⟨xg,hx⟩)
  exact le.trans (le_centralizer_iff.mp
    (inf_le_right.trans (N12.commute_HK w.M)))

private def diff (X : Subgroup P) [X.Normal] (x : P) : cdK X →* P where
  toFun b := ⁅x,(b : P)⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro a b
    change ⁅x,(a : P)*(b : P)⁆ = ⁅x,(a : P)⁆ * ⁅x,(b : P)⁆
    rw [Escape.bracket_mul,(ab a.property (Escape.norm_bracket _ b.property x)).mul_inv_cancel]

private theorem size (X : Subgroup P) [X.Normal] (x : P) :
    Nat.card (diff X x).range = (centralizer ({x} : Set P)).relIndex (cdK X) := by
  have h : (diff X x).ker = (centralizer ({x} : Set P)).subgroupOf (cdK X) := by
    ext a
    rw [MonoidHom.mem_ker,mem_subgroupOf,mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm.trans eq_comm
  rw [← index_ker,h]
  rfl

private theorem small [X.Normal] (hx : x ∈ X) (h : Nat.card (diff X x).range ≤ 2) :
    x ∈ cdH X := by
  rw [size] at h
  exact Stationary.strict (show centralizer ({x} : Set P) ⊓ cdK X ≤ cdK X from inf_le_right)
    (by rw [inf_relIndex_right];exact h) hx
    (mem_centralizer_iff.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.1)

private theorem twice {b : P} (hb : b ∈ K w) (g : P) :
    ⁅g^2,b⁆ = ⁅g,⁅g,b⁆⁆ * ⁅g,b⁆^2 := by
  rw [pow_two,Escape.br_mul,pow_two]

private theorem square {b : P} (hb : b ∈ K w) (g : P) :
    ⁅g,b^2⁆ = ⁅g,b⁆^2 := by
  exact map_pow (diff w.M g) (⟨b,hb⟩ : K w) 2

private theorem brT {b : P} (hb : b ∈ K w) (g : P) : ⁅g,b⁆ ∈ T w :=
  ⟨Escape.norm_bracket _ hb _,Escape.old w _ _⟩

private theorem shift {a b t : P} (h : a*b ∈ cdH X) (ht : t ∈ cdK X) :
    ⁅b,t⁆ = ⁅a⁻¹,t⁆ := by
  have he := (commute h ht).eq
  rw [commutatorElement_def,commutatorElement_def]
  calc
    _ = a⁻¹ * ((a*b)*t) * b⁻¹ * t⁻¹ := by group
    _ = _ := by rw [he]; group

private def delta (w : Witness P) (g : P) : T w →* P :=
  (diff w.M g).comp (inclusion (show T w ≤ K w from inf_le_left))

private theorem deltaSize {g : P} (fix : ∀ a ∈ A, Commute g a) :
    Nat.card (delta w g).range ≤ A.relIndex (T w) := by
  rw [← index_ker]
  change _ ≤ (A.subgroupOf (T w)).index
  rw [← relIndex_top_right,← relIndex_top_right]
  exact relIndex_le_of_le_left (show A.subgroupOf (T w) ≤ (delta w g).ker from fun a ha =>
    MonoidHom.mem_ker.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (fix a ha)))
    (rel_ne_zero _ _)

private theorem double (w : Witness P) (g : P) :
    (diff w.M (g^2)).range ≤ (delta w g).range := by
  rintro _ ⟨b,rfl⟩
  refine ⟨(⟨_,brT b.property g⟩ : T w) * ⟨_,sqK b.property⟩,?_⟩
  rw [map_mul]
  change ⁅g,⁅g,(b : P)⁆⁆ * ⁅g,(b : P)^2⁆ = ⁅g^2,(b : P)⁆
  rw [twice b.property,square b.property]

private theorem cardEq {n : ℕ} (le : A ≤ E) (h : Nat.card A * n = Nat.card E) :
    A.relIndex E = n := Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card le).trans h.symm)

private theorem projectJ (d : Data w) :
    w.HN.relIndex w.D = w.imageN := by
  have e := proj le_rfl d.c.full
  have i : w.D.relIndex w.N = 4 := by
    rw [Witness.D,rel_inf_of_le le_rfl,← relIndex_sup_left,d.c.full,relIndex_top_right,w.indexM]
  have a := card (CD.topRule.inside_le w.N)
  rw [d.je,← card (show w.D ≤ w.N from inf_le_right),i] at a
  have b := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) a
  have h := cut w.D w.HN
  rw [inf_comm,← b,← cut w.HN w.D] at h
  unfold Witness.imageN
  rw [relIndex_sup_right]
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

private theorem Xeq (w : Witness P) :
    F w ⊓ w.HN = w.HM ⊓ w.HN :=
  le_antisymm (inf_le_inf_right _ inf_le_left)
    (le_inf (le_inf inf_le_left (inf_le_inf (CD.topRule.inside_le _) (CD.topRule.inside_le _))) inf_le_right)

private theorem FL (d : Data w) (a : O4.a w = w.imageN) : w.D ≤ F w ⊔ L w := by
  have j : (L w).relIndex w.D = w.imageN := by
    rw [L,inf_relIndex_right,projectJ d]
  have k : (L w).relIndex (F w) = w.imageN := by
    rw [L,rel_inf_of_le (show F w ≤ w.D from inf_le_right),← inf_relIndex_right,
      inf_comm,Xeq]
    exact a
  exact (eq_of_le_of_card_ge (show F w ⊔ L w ≤ w.D from sup_le inf_le_right inf_le_right)
    (by rw [sup_card,k,← j,card inf_le_right])).ge

private theorem inZM (d : Data w) (hx : x ∈ K w) (hc : x ∈ cent w.D) : x ∈ Z w.M := by
  refine memZ.mpr ⟨CD.bottomRule.inside_le _ hx,mem_centralizer_iff.mpr ?_⟩
  intro y hy
  obtain ⟨b,hb,u,hu,rfl⟩ := splitM d hy
  exact (ab hb hx).mul_left (mem_centralizer_iff.mp hc _ hu)

private theorem zT (d : Data w) : Z w.M ≤ T w := le_inf (zK _) (zD d.c)

private theorem notT (d : Data w) : ¬ T w ≤ Z w.M := by
  intro le
  have s := (N12.pair_bound (le_refl w.M)
    (inf_le_left.trans (CD.bottomRule.inside_le w.M) : T w ≤ w.M)
    (fun _ h => (memZ.mp (le h)).2)).2
  have hi := d.he
  have ge : Nat.card w.HM * Nat.card (K w) ≤ Nat.card w.M * Nat.card (T w) := by
    rw [← card (show T w ≤ K w from inf_le_left), d.te,
        ← card (CD.topRule.inside_le w.M),d.he]
    change Nat.card w.HM * (Nat.card (T w) * 4) ≤ Nat.card w.HM * 4 * Nat.card (T w)
    exact le_of_eq (by ac_rfl)
  rw [relIndex_eq_one.mpr (s ge)] at hi
  contradiction

private theorem zLine (d : Data w) (hg : w.Intermediate X) : Z X ≤ Z w.N := by
  intro x hx
  obtain ⟨_,hc⟩ := memZ.mp hx
  have h := zK X hx
  rw [(line d.hb hg).2.1] at h
  exact memZ.mpr ⟨CD.bottomRule.inside_le _ h,centralizer_le hg.1.le hc⟩

private theorem el_center (d : Data w) (h : Z w.N ≤ Z w.M ⊔ w.W) : Z w.M = w.U := by
  let S := Escape.squareOn zr
  have sq : ∀ x ∈ Z w.N, x^2 ∈ S.inside w.M ∧ x^2 ∈ Z w.M := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (h hx)
    have c : Commute a b := mem_centralizer_iff.mp (mem_B.mp hb).2.2 _ (zD d.c ha).2
    rw [c.mul_pow,(mem_B.mp hb).2.1,mul_one]
    exact ⟨(Escape.squareOn_le zr).mp le_rfl a ha,(Z w.M).pow_mem ha _⟩
  have hg (X) (hi : w.Intermediate X) : S.inside X = S.inside w.N := by
    apply le_antisymm
    · exact (Escape.squareOn_le zr).mpr fun x hx =>
        (Escape.squareOn_le zr).mp le_rfl _ (zLine d hi hx)
    apply (Escape.squareOn_le zr).mpr
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (h hx)
    have c : Commute a b := mem_centralizer_iff.mp (mem_B.mp hb).2.2 _ (zD d.c ha).2
    rw [c.mul_pow,(mem_B.mp hb).2.1,mul_one]
    -- The central part of a kernel centre is obtained by removing its W factor.
    have az : a ∈ Z w.N := ((Z w.N).mul_mem_cancel_right
      (memZ.mpr ⟨(mem_B.mp hb).1,(mem_B.mp hb).2.2⟩)).mp hx
    have p : w.M ⊔ w.N ≤ centralizer ({a} : Set P) := sup_le
      (fun _ h => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (memZ.mp ha).2 _ h))
      (fun _ h => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (memZ.mp az).2 _ h))
    rw [d.c.full] at p
    exact (Escape.squareOn_le zr).mp le_rfl _ (memZ.mpr
      ⟨hi.1.le (memZ.mp az).1,mem_centralizer_iff.mpr fun z _ =>
        mem_centralizer_singleton_iff.mp (p (mem_top z))⟩)
  have sm : S.inside w.N ≤ S.inside w.M :=
    (Escape.squareOn_le zr).mpr fun x hx => (sq x hx).1
  have ze := Escape.common_zero w d.c.minimal S hg (Or.inr sm)
  have eq := eq_of_le_of_card_ge sm (S.card_inside w.iso.some).le
  rw [ze] at eq
  exact le_antisymm (fun x hx => mem_B.mpr ⟨(memZ.mp hx).1,
    mem_bot.mp ((Escape.squareOn_le zr).mp eq.ge x hx),(memZ.mp hx).2⟩)
    fun _ hx => memZ.mpr ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩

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
      have inc : I w ⊔ w.W ≤ Z w.N := by
        apply sup_le _ wz
        have z : I w ≤ cent (w.HN ⊔ w.D) :=
          L12.cent_join (inf_le_right.trans (N12.commute_HK _))
            (fun _ h => centralizer_le (show w.D ≤ w.M from inf_le_left) (memZ.mp (iz h)).2)
        rw [jd] at z
        exact fun _ h => memZ.mpr ⟨CD.bottomRule.inside_le _ h.2,z h⟩
      have sz := card_le_of_le inc
      exact ⟨cardEq (zT d) (by omega),(eq_of_le_of_card_ge inc (by omega)).ge.trans
        (sup_le_sup_right iz _)⟩
  have e := el_center d aux.2
  exact ⟨iz.trans e.le,e,e ▸ aux.1⟩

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
  have i : w.U.relIndex w.W = 2 := by
    rw [← inf_relIndex_right,eq,inf_relIndex_right,hk]; rfl
  have e := cut w.W w.U
  rw [i,inf_comm,← show Nat.card w.U = Nat.card w.W from centerRule.card_inside w.iso.some,
    ← cut w.U w.W] at e
  exact ⟨i,(Nat.eq_of_mul_eq_mul_left Nat.card_pos e).symm⟩

private theorem Wfixed (d : Data w) {g u : P} (hu : u ∈ w.W) : ⁅g,u⁆ ∈ w.U := by
  have h₁ : g*u*g⁻¹ ∈ w.W := (centerRule.inside_normal w.N).conj_mem _ hu g
  rw [commutatorElement_def]
  by_cases h : u ∈ w.U
  · exact w.U.mul_mem ((centerRule.inside_normal w.M).conj_mem _ h g) (w.U.inv_mem h)
  have h₂ : g*u*g⁻¹ ∉ w.U := fun h' => h (by
    simpa [mul_assoc] using (centerRule.inside_normal w.M).conj_mem _ h' g⁻¹)
  exact off (WU d).1 h₁ h₂ (w.W.inv_mem hu) (mt inv_mem_iff.mp h)

private theorem Ufix (d : Data w) (g : P) {u : P} (hu : u ∈ w.U) :
    Commute (g^2) u := by
  have h₁ := (centerRule.inside_normal w.M).conj_mem _ hu g
  have h : ⁅g,u⁆ ∈ w.U ⊓ w.W := by
    refine ⟨Escape.norm_bracket _ hu _,?_⟩
    rw [commutatorElement_def]
    by_cases h : u ∈ w.W
    · exact w.W.mul_mem ((centerRule.inside_normal w.N).conj_mem _ h g) (w.W.inv_mem h)
    have h₂ : g*u*g⁻¹ ∉ w.W := fun h' => h (by
      simpa [mul_assoc] using (centerRule.inside_normal w.N).conj_mem _ h' g⁻¹)
    exact off (WU d).2 h₁ h₂ (w.U.inv_mem hu) (mt inv_mem_iff.mp h)
  have fix : w.U ⊓ w.W ≤ cent (w.M ⊔ w.N) := L12.cent_join
    (fun _ hz => (mem_B.mp hz.1).2.2) (fun _ hz => (mem_B.mp hz.2).2.2)
  rw [d.c.full] at fix
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [twice (Stationary.centerK _ hu),commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp (fix h) g (mem_top _)),one_mul,(mem_B.mp h.1).2.1]

private theorem FW (d : Data w) : (F w ⊔ w.W : Subgroup P).relIndex w.D = 2 := by
  have fw : (F w).relIndex w.W = 2 := by
    have nz := rel_ne_zero (F w) w.W
    have ne : (F w).relIndex w.W ≠ 1 := fun h => noW d ((relIndex_eq_one.mp h).trans inf_le_left)
    have u : w.U ≤ F w := le_inf ((Stationary.centerK _).trans (Stationary.val_pair _))
      ((show w.U ≤ Z w.M from fun _ hx => memZ.mpr ⟨(mem_B.mp hx).1,(mem_B.mp hx).2.2⟩).trans
        (zD d.c))
    have hi := relIndex_le_of_le_left u (rel_ne_zero w.U w.W)
    rw [(WU d).1] at hi
    omega
  have j := relIndex_mul_relIndex (F w) (F w ⊔ w.W) w.D le_sup_left
    (sup_le inf_le_right d.c.safe)
  rw [relIndex_sup_left,fw,d.fe] at j
  omega

private theorem fixT (d : Data w) : F w ⊔ w.W ≤ cent (T w) :=
  sup_le (inf_le_left.trans ((le_centralizer_iff.mp (N12.commute_HK w.M)).trans
    (centralizer_le (show T w ≤ K w from inf_le_left))))
    (fun _ hx => centralizer_le (show T w ≤ w.N from inf_le_right.trans inf_le_right)
      (mem_B.mp hx).2.2)

private theorem testT (d : Data w) (hx : x ∈ w.D) (xc : x ∈ cent (T w)) :
    x ∈ F w ⊔ w.W := by
  by_contra h
  have le : w.D ≤ cent (T w) := by
    intro y hy
    by_cases h' : y ∈ F w ⊔ w.W
    · exact fixT d h'
    exact ((cent (T w)).mul_mem_cancel_right xc).mp (fixT d (off (FW d) hy h' hx h))
  exact notT d fun _ ht => inZM d ht.1 (le_centralizer_iff.mp le ht)

private theorem smallSquare (d : Data w) (idx : w.U.relIndex (T w) = 2)
    (hx : x ∈ w.M) : x^2 ∈ w.HM := by
  have h : ∀ u ∈ w.U, Commute x u :=
    fun _ hu => mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ hx
  exact small (w.M.pow_mem hx _) ((card_le_of_le (double w x)).trans
    ((deltaSize h).trans idx.le))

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
      Nat.card ↥(squareRule.inside w.N ⊔ w.W) := by
    have e := (Escape.joinRule squareRule centerRule).card_inside w.iso.some
    unfold Rule.inside Escape.joinRule at e
    simp only [Subgroup.map_sup] at e
    exact e
  have sN : S ≤ squareRule.inside w.N :=
    square_le.mpr fun _ hx => square_le.mp le_rfl _ hx.2
  have eq := eq_of_le_of_card_ge (sup_le_sup_right sN w.W)
    (iso.ge.trans ((card_le_of_le up).trans cmp))
  obtain ⟨t,ht,out⟩ := w.square_outside d.c.full
  exact out ((sup_le ((squareRule.inside_le w.D).trans inf_le_left)
    (d.c.safe.trans inf_le_left)) (eq.ge (mem_sup_left (square_le.mp le_rfl t ht))))

private def du (w : Witness P) (t : P) : w.U →* P :=
  (diff w.M t).comp (inclusion (Stationary.centerK w.M))

private theorem du_size (d : Data w) {t : P} (ht : t ∈ w.N) :
    Nat.card (du w t).range ≤ 2 := by
  rw [← index_ker,← (WU d).2]
  change _ ≤ (w.W.subgroupOf w.U).index
  rw [← relIndex_top_right,← relIndex_top_right]
  exact relIndex_le_of_le_left (show w.W.subgroupOf w.U ≤ (du w t).ker from fun a ha =>
    MonoidHom.mem_ker.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_B.mp ha).2.2 _ ht))) (rel_ne_zero _ _)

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
  have fix : Commute (t^2) (b^2) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [square hb]
    obtain ⟨u,hu⟩ := le (show ⁅t^2,b⁆ ∈ (diff w.M (t^2)).range from ⟨⟨b,hb⟩,rfl⟩)
    rw [← hu]
    exact (mem_B.mp (Escape.norm_bracket w.U u.property t)).2.1
  simpa using ((Ufix d t (off idx hy ny (sqK hb) out)).mul_right fix.inv_right).symm.eq

private theorem evenC (d : Data w) (iz : I w ≤ w.U) (z : P) (hz : z ∈ C w) :
    z^2 ∈ w.HM ∧ ∀ b ∈ K w, Commute z (b^2) := by
  have com {b : P} (hb : b ∈ K w) : ⁅z,b⁆ ∈ w.U :=
    iz ⟨(brT hb z).1,Escape.flip_mem (Escape.norm_bracket _ hz _)⟩
  have fix : z^2 ∈ cent (K w) := by
    apply mem_centralizer_iff.mpr
    intro b hb
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have i : ⁅b,z⁆ ∈ w.U := Escape.flip_mem (com hb)
    exact (show ⁅b,z^2⁆ = ⁅b,z⁆^2 from map_pow (diff w.N b)
      (⟨z,hz⟩ : C w) 2).trans (mem_B.mp i).2.1
  have ub := ambient d.hb (A := cent (K w)) (T := K w)
    ⟨le_top,le_top,le_centralizer_iff.mpr le_rfl⟩
  rw [← same w] at ub
  have eq := eq_of_le_of_card_ge (le_centralizer_iff.mp (N12.commute_HK w.M))
    (Nat.le_of_mul_le_mul_right ub Nat.card_pos)
  refine ⟨eq.ge fix,?_⟩
  intro b hb
  exact commutatorElement_eq_one_iff_mul_comm.mp ((square hb z).trans (mem_B.mp (com hb)).2.1)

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
  have up : A.relIndex (C w) ≤ 2 := by
    have e := (Nat.mul_le_mul_right (A.relIndex (C w)) lo).trans prod.le
    omega
  have gc := (line d.hb hg).2.1
  have m := Stationary.strict (show A ≤ cdK G by rw [gc];exact inf_le_left)
    (by rw [gc];exact up) bg (mem_centralizer_iff.mpr fun _ hy =>
      mem_centralizer_singleton_iff.mp hy.2)
  rw [(line d.hb hg).1] at m
  exact bn (CD.topRule.inside_le _ m)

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
  have co : Commute (z*v*y) k := by
    rw [eq']
    exact (show Commute k (t^2) from mem_centralizer_singleton_iff.mp hk.1).symm
  simpa using co.mul_left (commute hy.1 hk.2).inv_left

private abbrev sqr (X : Subgroup P) := squareRule.inside X
private abbrev sr := Escape.bracketRule squareRule CD.bottomRule

private theorem srEq (X : Subgroup P) : sr.inside X = ⁅sqr X,cdK X⁆ :=
  Subgroup.map_commutator _ _ _

-- It suffices to bound the commutators of individual squares.
private theorem sqcomm {Y V : Subgroup P} [V.Normal]
    (h : ∀ x ∈ X, ∀ y ∈ Y, ⁅x^2,y⁆ ∈ V) : ⁅sqr X,Y⁆ ≤ V := by
  let q := QuotientGroup.mk' V
  have eq : (sqr X).map q ≤ centralizer (Y.map q : Set (P ⧸ V)) := by
    apply map_le_iff_le_comap.mpr
    apply square_le.mpr
    intro x hx
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (commutatorElement_eq_one_iff_mul_comm.mp
      (show ⁅q (x^2),q y⁆ = 1 by rw [← map_commutatorElement]
                                 exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy))).symm
  rwa [← commutator_eq_bot_iff_le_centralizer,← Subgroup.map_commutator,
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at eq

private theorem mixedSq (d : Data w) (tc : T w ≤ C w) (X : Subgroup P) :
    sqr X ≤ sqr w.N ⊔ w.HN := by
  apply square_le.mpr
  intro x _
  obtain ⟨b,hb,g,hg,rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ K w ⊔ w.N by rw [d.full];exact mem_top _)
  have aux : (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
    have e := (ab hb (brT hb g).1).eq
    calc
      _ = b * ⁅g,b⁆ * b * g^2 := by
        simp only [commutatorElement_def,pow_two,mul_assoc,inv_mul_cancel_left]
      _ = _ := by rw [e];group
  rw [aux]
  have tj := tc.trans (Stationary.val_pair w.N)
  exact mul_mem (mem_sup_right (tj (brT hb g)))
    (mul_mem (mem_sup_right (tj (sqK hb))) (mem_sup_left (square_le.mp le_rfl _ hg)))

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
  have sub : sr.inside w.M ≤ sr.inside w.N := by
    rw [srEq w.M]
    apply sqcomm
    intro x hx y hy
    obtain ⟨b,hb,g,hg,rfl⟩ := splitM d hx
    obtain ⟨z,hz⟩ := double w (b*g) (show ⁅(b*g)^2,y⁆ ∈ (diff w.M ((b*g)^2)).range from
      ⟨⟨y,hy⟩,rfl⟩)
    change ⁅b*g,(z : P)⁆ = ⁅(b*g)^2,y⁆ at hz
    rw [← hz,Escape.mul_bracket,(ab hb (brT z.property.1 g).1).mul_inv_cancel,
      commutatorElement_eq_one_iff_mul_comm.mpr (ab hb z.property.1),mul_one]
    exact ub (Escape.bracket (dn hg) (tc z.property))
  refine descent w d.c.minimal sr sr _ nz
    (eq_of_le_of_card_ge sub (sr.card_inside w.iso.some).ge) rfl ?_
  intro G hg
  apply le_antisymm
  · rw [srEq G,(line d.hb hg).2.1]
    exact (commutator_mono (mixedSq d tc G) le_rfl).trans ub
  rw [srEq,srEq,(line d.hb hg).2.1]
  exact commutator_mono (square_le.mpr fun _ h => square_le.mp le_rfl _ (hg.1.le h)) le_rfl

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
      have q : v^(2^k) = 1 := by
        obtain ⟨n,hn⟩ := dvd_pow_self 2 (by omega : k ≠ 0)
        rw [hn,pow_mul,show v^2 = 1 from Subtype.ext (by
          rw [Subgroup.coe_pow,Subgroup.coe_one];exact v2),one_pow]
      unfold z
      rw [(cv.pow_right 2).mul_pow,q,← map_pow,← map_pow,xp,map_one,one_mul]
    apply Nat.find_min ex (show k < Nat.find ex by rw [hk];omega)
    exact ⟨⟨z,zm⟩,⟨zm,z.property⟩,zn,Subtype.ext (by
      rw [Subgroup.coe_pow,Subgroup.coe_one]
      simpa only [Subgroup.coe_pow,Subgroup.coe_one] using congrArg Subtype.val zp)⟩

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
  have l : ∃ y ∈ w.D, y ∉ w.HN ∧ y ∈ sqr w.N ⊔ w.HN := by
    have sub : x^2 ∈ sqr w.N := square_le.mp le_rfl _ hx
    by_cases m : x^2 ∈ w.M
    · exact ⟨_,⟨m,w.N.pow_mem hx _⟩,xj,mem_sup_left sub⟩
    obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
    have z2 : f z ^ 2 = 1 := by rw [← map_pow];exact (kf _).mpr (sq2 e zJ).1
    have q : z*x^2 ∈ w.M := (kf _).mp (by
      rw [map_mul,map_pow]
      exact (by decide : ∀ a b : Four, a^2 = 1 → a ≠ 1 → b^2 ≠ 1 → a*b^2 = 1)
        _ _ z2 (mt (kf _).mp zm) (by rw [← map_pow];exact mt (kf _).mp m))
    exact ⟨_,⟨q,w.N.mul_mem (CD.bottomRule.inside_le _ hz) (w.N.pow_mem hx _)⟩,
      fun h => xj ((w.HN.mul_mem_cancel_left zJ).mp h),
      mul_mem (mem_sup_right zJ) (mem_sup_left sub)⟩
  obtain ⟨y,hy,yn,ys⟩ := l
  intro a ha
  by_cases aj : a ∈ w.HN
  · exact mem_sup_right aj
  exact ((sqr w.N ⊔ w.HN).mul_mem_cancel_right ys).mp (mem_sup_right (off hj ha aj hy yn))

end SF4

/-- [CLOSED-VERIFIED] L2/leaf_O4_draft.md, excluding e = 4, j = 2 and
the remaining index-four case j = 4 (scalar triple ranks). -/
theorem leaf_O4_strictFour (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictFour w) : False := by
  have d := SF4.data c hb plane h
  rcases h.2.2 with ⟨j,a|a⟩ | ⟨j,a⟩
  · exact SF4.small_case d j a
  · exact SF4.large_cases d (a.trans j.symm) (Or.inl j)
  · exact SF4.large_cases d (a.trans j.symm) (Or.inr j)

/-- [OPEN] L2/leaf_O4_draft.md, residual equal weight, e ≥ 4, j = 2. -/
theorem leaf_O4_equalEven (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalEven w) : False := by
  sorry

/-- [OPEN] L2/leaf_O4_draft.md, residual equal weight, e ≥ 4, j = 4. -/
theorem leaf_O4_equalMixed (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.equalMixed w) : False := by
  sorry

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
    have z' : ⁅X₀ w,cdK w.M⁆ ≤ ⁅w.HN,w.HN⁆ := by
      rw [commutator_comm]
      exact (commutator_mono le_rfl inf_le_left).trans (z.le.trans bot_le)
    have part := Stationary.comm_join' (commutator_mono
      (show X₀ w ≤ w.HN from inf_le_right) (show X₀ w ≤ w.HN from inf_le_right)) z'
    rw [gen] at part
    have joint := Stationary.comm_join part (z.le.trans bot_le)
    rwa [gen] at joint
  let T := Escape.bracketRule CD.topRule CD.topRule
  have td (Y : Subgroup P) : T.inside Y = ⁅cdH Y, cdH Y⁆ := map_commutator _ _ _
  have trivial := Escape.common_zero w c.minimal T (by
    intro G hg
    have lg : mass G = mass w.N := le_antisymm
      ((mono le_top).trans (ambient c hb).le) (mono hg.1.le)
    have htop : cdH G = w.HN := le_antisymm (lineTop hb hg)
      (upper (show L10.Opt G (mass G) w.HN (cdK w.N) by
        rw [lg]
        exact (best w.N).enlarge hg.1.le))
    rw [td, td, htop]) (Or.inl (by rw [td, td]; exact inc))
  rw [td] at trivial
  have ab (X : Subgroup P) (h : ⁅cdH X,cdH X⁆ ≤ ⊥) : cdH X = cdK X :=
    le_antisymm (Stationary.intoK (CD.topRule.inside_le _)
      (commutator_eq_bot_iff_le_centralizer.mp (bot_unique h))) (Stationary.val_pair _)
  have m := ab w.M (inc.trans trivial.le)
  have n := ab w.N trivial.le
  exact ⟨m, n, congrArg₂ (· ⊓ ·) m n⟩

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
    have bound : 4 ≤ i := by
      by_contra! lt
      interval_cases i <;> norm_num at hi <;> omega
    rw [hi]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) bound
  · right; right; right; right
    by_cases one : O4.k w = 1
    · exact Or.inl ⟨partialProd, one, O4.singleton_of_one c hb plane one⟩
    have pos : O4.k w ≠ 0 := rel_ne_zero _ _
    exact Or.inr ⟨partialProd, by omega⟩

namespace O4

open Subgroup
open scoped commutatorElement

-- For singleton tops, both factors are abelian. Their commutators lie
-- in the elementary centre of M, so every square of M is central.
private theorem fullOneSquares {w : Witness P}
    (gen : w.M ≤ cdK w.M ⊔ cdK w.N) (iu : I w = w.U) :
    squareRule.inside w.M ≤ zRule.inside w.M := by
  have : (cdK w.M).Normal := CD.bottomRule.inside_normal _
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  have : w.U.Normal := centerRule.inside_normal _
  have ab (X : Subgroup P) : ⁅cdK X,cdK X⁆ ≤ w.U :=
    (commutator_eq_bot_iff_le_centralizer.mpr
      ((best X).cent.trans (centralizer_le (Stationary.val_pair X)))).le.trans bot_le
  have cross : ⁅cdK w.M,cdK w.N⁆ ≤ w.U := (commutator_le_inf _ _).trans iu.le
  have derived : ⁅w.M,w.M⁆ ≤ w.U :=
    (commutator_mono gen gen).trans (Stationary.comm_join
      (Stationary.comm_join' (ab w.M) cross)
      (Stationary.comm_join' (by rw [commutator_comm]; exact cross) (ab w.N)))
  apply square_le.mpr
  intro y hy
  refine zMem.mpr ⟨w.M.pow_mem hy _, mem_centralizer_iff.mpr ?_⟩
  intro x hx
  have u := mem_B.mp (derived (commutator_mem_commutator hx hy))
  have co : Commute ⁅x,y⁆ y := (mem_centralizer_iff.mp u.2.2 y hy).symm
  rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_pow, conjDiff,
    co.mul_pow, u.2.1, one_mul]

end O4

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §§3–4. -/
theorem leaf_O4_strictEven_fullOne (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.k w = 1) : False := by
  obtain ⟨hm,hn,_⟩ := O4.singleton_of_one c hb plane row.2
  have fill : 4 * O4.a w = O4.e w * w.imageN := by
    rw [h.2.2.1, ← row.1]
    ring
  have gen := (O4.sat c plane).2 fill
  rw [hm,hn] at gen
  have sq := O4.fullOneSquares gen (h.2.2.2.2.2 row.1).1
  have strict := h.1
  rw [O4.strictWeight, O4.meas, O4.meas, O4.ambient c hb] at strict
  have zn := O4.znD c hb plane strict fill h.2.1
  obtain ⟨x,hx,out⟩ := w.square_outside c.full
  let e := w.iso.some.symm
  let y : w.N := ⟨x,hx⟩
  exact out (zn ((O4Two.rule_send O4.zRule e (y^2)).mp
    (sq ((O4Two.rule_send squareRule e (y^2)).mpr
      (square_le.mp le_rfl x hx))))).1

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

private theorem bm (d : Data w) (hg : g ∈ w.M) (hb : b ∈ cdK w.M) : ⁅g,b⁆ ∈ T₀ w := by
  obtain ⟨x,hx,j,hj,rfl⟩ := mem_sup_of_normal_right.mp (d.cover hg)
  rw [Escape.mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (SF4.commute hx hb),
    mul_one,(SF4.commute hx (bj hj hb).1).mul_inv_cancel]
  exact bj hj hb

private theorem bs (d : Data w) (hb : b ∈ cdK w.M) : b^2 ∈ T₀ w := by
  refine ⟨(cdK w.M).pow_mem hb _, ?_⟩
  have h := inN w
  rw [← ambient d.c d.hb] at h
  apply fullCent h (show cent (cdK w.N) ≤ ⊤ from le_top) le_rfl
  apply mem_centralizer_iff.mpr
  intro z hz
  have u : ⁅z,b⁆ ∈ w.U :=
    d.iu.le ⟨Escape.norm_bracket _ hb z, Escape.flip_mem (Escape.norm_bracket _ hz b)⟩
  exact commutatorElement_eq_one_iff_mul_comm.mp ((SF4.square hb z).trans (mem_B.mp u).2.1)

-- The image of the square operator factors through T₀/U in the sense
-- that [g²,B] is contained in the image of [g,-] on T₀.
private theorem phiM (d : Data w) : Φ w.M ≤ w.HM := by
  refine square_le.mpr fun g hg => SF4.small (w.M.pow_mem hg _) ?_
  let δ := (SF4.diff w.M g).comp (inclusion (show T₀ w ≤ cdK w.M from inf_le_left))
  have sub : (SF4.diff w.M (g^2)).range ≤ δ.range := by
    rintro _ ⟨b,rfl⟩
    refine ⟨(⟨_,bm d hg b.property⟩ : T₀ w) * ⟨_,bs d b.property⟩,?_⟩
    rw [map_mul]
    change ⁅g,⁅g,(b : P)⁆⁆ * ⁅g,(b : P)^2⁆ = ⁅g^2,(b : P)⁆
    rw [SF4.twice b.property,SF4.square b.property]
  refine (card_le_of_le sub).trans ?_
  rw [← index_ker, ← d.idx]
  change _ ≤ (w.U.subgroupOf (T₀ w)).index
  rw [← relIndex_top_right,← relIndex_top_right]
  refine relIndex_le_of_le_left ?_ (rel_ne_zero _ _)
  intro a ha
  exact MonoidHom.mem_ker.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp (mem_B.mp (show (a : P) ∈ w.U from ha)).2.2 _ hg))

private theorem phiN (d : Data w) : Φ w.N ≤ w.HN := by
  intro x hx
  let e := w.iso.some.symm
  let y : w.N := ⟨x,squareRule.inside_le _ hx⟩
  exact (Escape.rule_mem CD.topRule e y).mp (phiM d ((Escape.rule_mem squareRule e y).mpr hx))

private theorem cut (d : Data w) (ht : t ∈ T₀ w)
    (hc : t ∈ cent w.M) : t ∈ w.U := by
  have z : t ∈ centerD w := ⟨⟨CD.bottomRule.inside_le _ ht.1, CD.topRule.inside_le _ ht.2⟩,
    centralizer_le inf_le_left hc⟩
  have h : centerD w ≤ cdK w.N := by
    rw [d.zd]
    exact sup_le (d.iu.ge.trans inf_le_right) (Stationary.centerK _)
  exact d.iu.le ⟨ht.1,h z⟩

private theorem productSq (hb : b ∈ cdK w.M) (g : P) :
    (b*g)^2 = ⁅g,b⁆ * (b^2 * g^2) := by
  calc
    _ = b * ⁅g,b⁆ * b * g^2 := by
      simp only [commutatorElement_def,pow_two,mul_assoc,inv_mul_cancel_left]
    _ = _ := by rw [(SF4.ab hb (SF4.brT hb g).1).eq]; group

private theorem split (d : Data w) (x : P) : ∃ b ∈ cdK w.M, ∃ g ∈ w.N, b*g = x :=
  mem_sup_of_normal_right.mp (show x ∈ cdK w.M ⊔ w.N by rw [d.full]; exact mem_top _)

private theorem phiBound (d : Data w) : Φ w.M ≤ Φ w.D ⊔ T₀ w := by
  refine square_le.mpr ?_
  intro x hx
  obtain ⟨b,hb,g,hg,rfl⟩ := split d x
  have gm := (w.M.mul_mem_cancel_left (CD.bottomRule.inside_le _ hb)).mp hx
  rw [productSq hb]
  exact mul_mem (mem_sup_right (bm d gm hb))
    (mul_mem (mem_sup_right (bs d hb)) (mem_sup_left (square_le.mp le_rfl _ ⟨gm,hg⟩)))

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
  have iso : Nat.card ↥(Φ w.M ⊔ w.U) = Nat.card ↥(Φ w.N ⊔ w.W) := by
    have e := (Escape.joinRule squareRule centerRule).card_inside w.iso.some
    unfold Rule.inside Escape.joinRule at e
    simp only [Subgroup.map_sup] at e
    exact e
  have sN : S ≤ Φ w.N := phiMono inf_le_right
  have eq := eq_of_le_of_card_ge (sup_le_sup_right sN w.W)
    (iso.ge.trans ((card_le_of_le up).trans cmp))
  obtain ⟨t,ht,out⟩ := w.square_outside d.c.full
  exact out ((sup_le ((squareRule.inside_le w.D).trans inf_le_left)
    (d.c.safe.trans inf_le_left)) (eq.ge (mem_sup_left (square_le.mp le_rfl t ht))))

private theorem factor (d : Data w) {p : P} (hp : p ∈ T₀ w) (np : p ∉ w.U)
    (ht : t ∈ T₀ w) (nt : t ∉ w.U) : ∃ u ∈ w.U, t = u*p :=
  ⟨_,twoCoset d.idx ht hp nt np,by group⟩

private theorem sameSq (d : Data w) {p : P} (hp : p ∈ T₀ w) (np : p ∉ w.U)
    (ht : t ∈ T₀ w) (nt : t ∉ w.U) : t^2 = p^2 := by
  obtain ⟨u,hu,rfl⟩ := factor d hp np ht nt
  rw [(uc d hp.2 hu).symm.mul_pow,(mem_B.mp hu).2.1,one_mul]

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
    · have out : ⁅m*g,b⁆ ∉ w.U := by
        rw [Escape.mul_bracket]
        exact fun h => np ((w.U.mul_mem_cancel_left
          ((centerRule.inside_normal w.M).conj_mem _ ng m)).mp h)
      simpa using ((fix m hm np).inv_left.mul_left (fix _ (w.M.mul_mem hm hg) out)).eq
    exact (fix g hg ng).eq
  refine ⟨m,hm,b,hb,np,nz,fun h => nz ?_⟩
  rw [← SF4.square hb]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (mem_B.mp h).2.2 _ hm)

private theorem goodLift (d : Data w) : ∃ b ∈ cdK w.M, b ∉ w.N ∧ b^2 ∈ w.U := by
  have out (X : Subgroup P) (xn : w.N ≤ X) (xt : X < ⊤) : ¬ cdK w.M ≤ X :=
    fun h => xt.ne (top_unique (d.full.ge.trans (sup_le h xn)))
  obtain ⟨G,hg,_⟩ := w.covered 1
  obtain ⟨b,hb,bn⟩ := SetLike.not_le_iff_exists.mp (out w.N le_rfl (hg.1.trans hg.2))
  obtain ⟨H,hh,bh⟩ := w.covered b
  obtain ⟨a,ha,an⟩ := SetLike.not_le_iff_exists.mp (out H hh.1.le hh.2)
  by_cases sb : b^2 ∈ w.U
  · exact ⟨b,hb,bn,sb⟩
  by_cases sa : a^2 ∈ w.U
  · exact ⟨a,ha,fun h => an (hh.1.le h),sa⟩
  refine ⟨b*a,mul_mem hb ha,fun h => an ((H.mul_mem_cancel_left bh).mp (hh.1.le h)),?_⟩
  rw [(SF4.ab hb ha).mul_pow]
  exact SF4.off d.idx (bs d hb) sb (bs d ha) sa

private abbrev br := Escape.bracketRule CD.topRule allRule

private theorem brEq (X : Subgroup P) : br.inside X = ⁅cdH X,X⁆ := by
  change (⁅CD.topRule.obj X,(⊤ : Subgroup X)⁆).map X.subtype = _
  rw [map_commutator,← MonoidHom.range_eq_map,range_subtype]
  rfl

private theorem squareOnEq (A : Rule) (X : Subgroup P) :
    (Escape.squareOn A).inside X = Φ (A.inside X) := by
  exact le_antisymm ((Escape.squareOn_le A).mpr (square_le.mp le_rfl))
    (square_le.mpr ((Escape.squareOn_le A).mp le_rfl))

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
    have jb : ⁅j,b⁆ ∈ w.U := by
      by_contra nj
      apply nz
      rw [← sameSq d (bm d hm ha) np (bj hj hb) nj,← SF4.square hb]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (uc d hj sb)
    have hgb := Escape.bracket hj (SF4.off (w.index_line hg).1 h gn bg bn)
    rw [Escape.bracket_mul] at hgb
    exact ((⁅w.HN,w.N⁆ ⊔ w.U : Subgroup P).mul_mem_cancel_right (mem_sup_right
      ((centerRule.inside_normal w.M).conj_mem _ jb g))).mp (mem_sup_left hgb)
  refine ⟨G,hg,(phiMono sub).trans (square_le.mpr ?_)⟩
  intro x hx
  obtain ⟨z,hz,u,hu,rfl⟩ := mem_sup_of_normal_right.mp hx
  rw [(uc d (commutator_le_left _ _ hz) hu).mul_pow,(mem_B.mp hu).2.1,mul_one]
  exact square_le.mp le_rfl _ hz

private theorem lineSq (d : Data w) (hg : w.Intermediate X) :
    Φ ⁅w.HN,X⁆ = Φ ⁅w.HN,w.N⁆ := by
  obtain ⟨G,hG,sub⟩ := goodLine d
  have iso := (Escape.squareOn br).card_inside (w.overIso X G hg.1 hg.2 hG.1 hG.2).some
  rw [squareOnEq,squareOnEq,brEq,brEq,(SF4.line d.hb hg).1,(SF4.line d.hb hG).1] at iso
  exact (eq_of_le_of_card_ge (phiMono (commutator_mono le_rfl hg.1.le))
    (iso.le.trans (card_le_of_le sub))).symm

private theorem brPhi : ⁅w.HN,w.N⁆ ≤ Φ w.N := by
  refine commutator_le.mpr ?_
  intro x hx y hy
  have xn := CD.topRule.inside_le w.N hx
  have eq : ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y^2)⁻¹ := by
    simp only [commutatorElement_def, pow_two, mul_inv_rev]
    group
  rw [eq]
  exact mul_mem (mul_mem (square_le.mp le_rfl _ xn)
    (square_le.mp le_rfl _ (w.N.mul_mem (w.N.inv_mem xn) hy)))
    (inv_mem (square_le.mp le_rfl _ hy))

private theorem jbSq (d : Data w) (hg : g ∈ w.HN) (b : P) : ⁅g,b⁆^2 ∈ Φ (Φ w.N) := by
  obtain ⟨X,hx,bx⟩ := w.covered b
  have h : ⁅g,b⁆^2 ∈ Φ ⁅w.HN,X⁆ := square_le.mp le_rfl _ (Escape.bracket hg bx)
  rw [lineSq d hx] at h
  exact phiMono brPhi h

private theorem tSquares (d : Data w) :
    Φ (T₀ w) ≤ Φ (Φ w.N) ∧ Φ (Φ w.N) ≠ ⊥ := by
  obtain ⟨m,hm,b,hb,np,nz,_⟩ := moved d
  have y : ⁅m,b⁆^2 ∈ Φ (Φ w.N) := by
    obtain ⟨x,hx,j,hj,rfl⟩ := mem_sup_of_normal_right.mp (d.cover hm)
    rw [Escape.mul_bracket,commutatorElement_eq_one_iff_mul_comm.mpr (SF4.commute hx hb),
      mul_one,(SF4.commute hx (bj hj hb).1).mul_inv_cancel]
    exact jbSq d hj _
  refine ⟨square_le.mpr ?_,fun eq => nz (mem_bot.mp (eq.le y))⟩
  intro t ht
  by_cases hu : t ∈ w.U
  · rw [(mem_B.mp hu).2.1]; exact one_mem _
  rwa [sameSq d (bm d hm hb) np ht hu]

private theorem jAction (d : Data w) (hg : g ∈ w.HN) (ht : t ∈ T₀ w) :
    ⁅g,t⁆ ∈ Φ (Φ w.N) := by
  by_cases hu : t ∈ w.U
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr (uc d hg hu)]; exact one_mem _
  obtain ⟨_,_,b,hb,_,_,nb⟩ := moved d
  obtain ⟨u,hU,rfl⟩ := factor d (bs d hb) nb ht hu
  rw [Escape.bracket_mul,commutatorElement_eq_one_iff_mul_comm.mpr (uc d hg hU),
    one_mul,SF4.square hb]
  exact (squareRule.inside_normal (Φ w.N)).conj_mem _ (jbSq d hg b) _

private theorem kernels (d : Data w) : Φ (Φ w.M) ≤ Φ (Φ w.N) := by
  refine (phiMono (phiBound d)).trans (square_le.mpr ?_)
  intro x hx
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_sup_of_normal_right.mp hx
  have hh := phiM d (phiMono (show w.D ≤ w.M from inf_le_left) ha)
  rw [(SF4.commute hh ht.1).mul_pow]
  exact mul_mem (square_le.mp le_rfl _ (phiMono (show w.D ≤ w.N from inf_le_right) ha))
    ((tSquares d).1 (square_le.mp le_rfl _ ht))

private theorem inLine (d : Data w) (X : Subgroup P) : Φ X ⊓ w.HN ≤ T₀ w ⊔ Φ w.N := by
  have s : Φ X ≤ cdK w.M ⊔ Φ w.N := by
    refine square_le.mpr ?_
    intro x _
    obtain ⟨b,hb,g,hg,rfl⟩ := split d x
    rw [productSq hb]
    exact mul_mem (mem_sup_left (SF4.brT hb g).1)
      (mul_mem (mem_sup_left (bs d hb).1) (mem_sup_right (square_le.mp le_rfl _ hg)))
  intro x hx
  obtain ⟨b,hb,a,ha,eq⟩ := mem_sup_of_normal_right.mp (s hx.1)
  have bj : b ∈ w.HN := (w.HN.mul_mem_cancel_right (phiN d ha)).mp (eq.symm ▸ hx.2)
  exact mem_sup_of_normal_right.mpr ⟨b,⟨hb,bj⟩,a,ha,eq⟩

private def truncRule : Rule where
  obj G _ _ := squareRule.obj G ⊓ CD.topRule.obj G
  transport := by
    intro G H _ _ _ _ e
    ext y
    rw [mem_map_equiv,mem_inf,mem_inf,← squareRule.transport e,← CD.topRule.transport e,
      mem_map_equiv,mem_map_equiv]

private theorem truncEq (X : Subgroup P) : truncRule.inside X = Φ X ⊓ cdH X := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy.1,rfl⟩,⟨y,hy.2,rfl⟩⟩
  · rintro ⟨⟨y,hy,rfl⟩,⟨z,hz,eq⟩⟩
    have zy : z = y := Subtype.ext eq
    subst z
    exact ⟨y,⟨hy,hz⟩,rfl⟩

private theorem finish (d : Data w) : False := by
  have card := (Escape.squareOn squareRule).card_inside w.iso.some
  rw [squareOnEq,squareOnEq] at card
  refine descent w d.c.minimal (Escape.squareOn squareRule) (Escape.squareOn truncRule)
    (Φ (Φ w.N)) (tSquares d).2 ((squareOnEq _ _).trans
      (eq_of_le_of_card_ge (kernels d) card.ge)) (squareOnEq _ _) ?_
  intro X hg
  rw [squareOnEq,truncEq,(SF4.line d.hb hg).1]
  refine le_antisymm ((phiMono (inLine d X)).trans (square_le.mpr ?_))
    (phiMono (le_inf (phiMono hg.1.le) (phiN d)))
  intro x hx
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_sup_of_normal_right.mp hx
  rw [productSq ht.1]
  exact mul_mem (jAction d (phiN d hg) ht)
    (mul_mem ((tSquares d).1 (square_le.mp le_rfl _ ht)) (square_le.mp le_rfl _ hg))

end O4.FullTwo

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §§4–5. -/
theorem leaf_O4_strictEven_fullTwo (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.k w = 2) : False := by
  obtain ⟨iu,zd⟩ := h.2.2.2.2.2 row.1
  have fill : 4 * O4.a w = O4.e w * w.imageN := by rw [h.2.2.1,← row.1]; omega
  exact O4.FullTwo.finish ⟨c,hb,(SF4.setup hb h.1).1,(O4.sat c plane).2 fill,
    iu,zd,by rw [← iu]; exact row.2⟩

/-- [CLOSED-VERIFIED] L3/leaf_O4_strictEven_draft.md §10, using §§3–5, 7–8. -/
theorem leaf_O4_strictEven_fullEight (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ O4.e w = 8) : False := by
  sorry

/-- [OPEN] L3/leaf_O4_strictEven_draft.md §11: n = 1, large e and k. -/
theorem leaf_O4_strictEven_fullLarge (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w = O4.e w ∧ 16 ≤ O4.e w ∧ 4 ≤ O4.k w) : False := by
  sorry

/-- [OPEN] L3/leaf_O4_strictEven_draft.md §11: n > 1 with singleton CD lattices. -/
theorem leaf_O4_strictEven_partialOne (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w < O4.e w ∧ O4.k w = 1 ∧ O4.singletonTops w) : False := by
  sorry

/-- [OPEN] L3/leaf_O4_strictEven_draft.md §11: n > 1, k ≥ 2. -/
theorem leaf_O4_strictEven_partialLarge (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w)
    (row : 2 * O4.a w < O4.e w ∧ 2 ≤ O4.k w) : False := by
  sorry

theorem leaf_O4_strictEven (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictEven w) : False := by
  rcases split_O4_strictEven w c hb plane hs h with t | t | t | t | t | t
  · exact leaf_O4_strictEven_fullOne w c hb plane hs h t
  · exact leaf_O4_strictEven_fullTwo w c hb plane hs h t
  · exact leaf_O4_strictEven_fullEight w c hb plane hs h t
  · exact leaf_O4_strictEven_fullLarge w c hb plane hs h t
  · exact leaf_O4_strictEven_partialOne w c hb plane hs h t
  · exact leaf_O4_strictEven_partialLarge w c hb plane hs h t

/-- [OPEN] L2/leaf_O4_draft.md, residual strict weight, e ≥ 8, j = 4. -/
theorem leaf_O4_strictMixed (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) (h : O4.strictMixed w) : False := by
  sorry

/-- O4 assembly, retaining the original branch statement. -/
theorem leaf_O4 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : w.s = 1) : False := by
  rcases split_O4 w c hb plane hs with h | h | h | h | h | h | h | h | h
  · exact leaf_O4_equalSmall w c hb plane hs h
  · exact leaf_O4_equalMixedTwo w c hb plane hs h
  · exact leaf_O4_strictTwo w c hb plane hs h
  · exact leaf_O4_strictMixedSmall w c hb plane hs h
  · exact leaf_O4_strictFour w c hb plane hs h
  · exact leaf_O4_equalEven w c hb plane hs h
  · exact leaf_O4_equalMixed w c hb plane hs h
  · exact leaf_O4_strictEven w c hb plane hs h
  · exact leaf_O4_strictMixed w c hb plane hs h

theorem split_N15 (w : Witness P) (c : w.Branch 1 1) :
    w.HN ≤ w.D ∨ w.HN ⊔ w.D = w.N ∨ w.imageN = 2 := w.imageN_cases c.full

-- If all optimal subgroups of N lie in M, both coordinates of every optimal
-- commuting pair transfer to M, whose maximum weight is the same.
private theorem cdH_transfer_L14 {M N : Subgroup P} (e : M ≃* N) (h : cdH N ≤ M) :
    cdH N ≤ cdH M := by
  have inside {A : Subgroup N} (ha : CD.MaximalWeight A) : A.map N.subtype ≤ M :=
    (Subgroup.map_mono (show A ≤ CD.greatest N from
      le_iSup_of_le A (le_iSup_of_le ha le_rfl))).trans h
  change (CD.greatest N).map N.subtype ≤ cdH M
  unfold CD.greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro X
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hx
  let C := Subgroup.centralizer (X : Set N)
  have hd : X ≤ Subgroup.centralizer (C : Set N) := by
    intro x hX
    exact Subgroup.mem_centralizer_iff.mpr fun z hz =>
      (Subgroup.mem_centralizer_iff.mp hz x hX).symm
  have hc : CD.MaximalWeight C := by
    intro A
    refine (hx A).trans ?_
    change Nat.card X * Nat.card C ≤ Nat.card C * _
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hd)
  let Y := (X.map N.subtype).subgroupOf M
  let Z := (C.map N.subtype).subgroupOf M
  have yz : Z ≤ Subgroup.centralizer (Y : Set M) := by
    intro z hz
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨a, ha, ea⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hy)
    obtain ⟨b, hb, eb⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hz)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ea, ← eb]
    exact congrArg N.subtype (Subgroup.mem_centralizer_iff.mp hb a ha)
  have card {A : Subgroup N} (ha : CD.MaximalWeight A) :
      Nat.card ((A.map N.subtype).subgroupOf M) = Nat.card A := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inside ha)).toEquiv,
      Subgroup.card_map_of_injective N.subtype_injective]
  have hy : CD.MaximalWeight Y := by
    intro A
    rw [← CD.weight_map e A]
    refine (hx _).trans ?_
    change Nat.card X * Nat.card C ≤ Nat.card Y * _
    exact Nat.mul_le_mul (card hx).ge ((card hc).ge.trans (Subgroup.card_le_of_le yz))
  have m : Y ≤ CD.greatest M := le_iSup_of_le Y (le_iSup_of_le hy le_rfl)
  calc
    X.map N.subtype = Y.map M.subtype := (Subgroup.map_subgroupOf_eq_of_le (inside hx)).symm
    _ ≤ cdH M := Subgroup.map_mono m

/-- [CLOSED-VERIFIED] c4/test1/report.md H2.3 application, as in L9. -/
theorem leaf_L14 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (trivial : w.HN ≤ w.D) : False := by
  have le : w.HN ≤ w.HM := cdH_transfer_L14 w.iso.some (trivial.trans inf_le_left)
  have eq := Subgroup.eq_of_le_of_card_ge le (CD.topRule.card_inside w.iso.some).le
  exact c.moving (eq.ge.trans trivial)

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

/-- [CLOSED-VERIFIED] L3/leaf_O5_draft.md §§2–3 and L3/leaf_O5_review.md, residual dichotomy. -/
theorem split_O5 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) :
    O5.reroot w ∨ O5.deep w ∨ O5.absorbed w ∨ O5.apart w ∨ O5.escaping w := by
  sorry

/-- [CLOSED-VERIFIED] L3/leaf_O5_review.md O5a: re-root at M, of order |P|/4. -/
theorem leaf_O5a (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.reroot w) : False := by
  obtain ⟨f⟩ := w.iso
  let J := w.M.subgroupOf w.N
  let K := J.comap f.toMonoidHom
  have image : K.map f.toMonoidHom = J :=
    Subgroup.map_comap_eq_self_of_surjective f.surjective J
  let swap : J ≃* w.N.subgroupOf w.M := (O5.cut w.N w.M).trans
    ((MulEquiv.subgroupCongr (inf_comm w.N w.M)).trans (O5.cut w.M w.N).symm)
  have smaller : Nat.card w.M < Nat.card P := by
    rw [← w.M.card_mul_index, w.indexM]
    exact lt_mul_of_one_lt_right Nat.card_pos (by decide)
  refine c.minimal w.M smaller
    { M := K
      N := w.N.subgroupOf w.M
      normalM := inferInstance
      normalN := inferInstance
      two := w.two.to_subgroup w.M
      iso := ⟨((f.subgroupMap K).trans (MulEquiv.subgroupCongr image)).trans swap⟩
      cyclic := ⟨(QuotientGroup.congr K J f image).trans
        ((L12.quotientCut w.N w.M ((sup_comm _ _).trans c.full)).trans w.cyclic.some)⟩
      klein := ⟨(L12.quotientCut w.M w.N c.full).trans w.klein.some⟩
      overIso := ?_ }
  intro T U ht hT hu hU
  obtain ⟨G, hg, rfl⟩ := L12.lift_line w ht hT
  obtain ⟨H, hh, rfl⟩ := L12.lift_line w hu hU
  exact ⟨(O5.cut w.M G).trans ((h G H hg hh).some.trans (O5.cut w.M H).symm)⟩

/-- [CLOSED-VERIFIED] L3/leaf_O5_draft.md Lemma 5, O5b: depth ≥ 2. -/
theorem leaf_O5b (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.deep w) : False := by
  sorry

/-- [CLOSED-VERIFIED] L3/leaf_O5_draft.md Lemma 4, O5c: level-one absorption on every line. -/
theorem leaf_O5c (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.absorbed w) : False := by
  have md := L15.mass_D w hb hs plane
  have km : cdK w.M ≤ cdK w.D := ((L15.biggest w.D).swap.extend inf_le_left md).bottom
  have kn : cdK w.N ≤ cdK w.D := ((L15.biggest w.D).swap.extend inf_le_right
    (md.trans (L15.mass_iso w.iso.some))).bottom
  have kd : cdK w.D ≤ cdK w.M ⊔ w.SD := by
    have cut := (L15.retract_pair w hs (L15.biggest w.M) (Or.inr plane)
      (Or.inl (km.trans (L15.biggest w.D).right))).1
    exact cut.swap.bottom.trans (sup_le_sup inf_le_left le_rfl)
  have fixed : ⁅cdK w.M, w.HM⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Stationary.kcomm _)
  have : (cdK w.M).Normal := CD.bottomRule.inside_normal _
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  have : (cdK w.D).Normal := CD.bottomRule.inside_normal _
  have eq : ⁅cdK w.M, w.M⁆ = ⁅cdK w.D, w.D⁆ := by
    refine le_antisymm ?_ ?_
    · have gen := L15.gen_M w (CD.topRule.inside_le _) plane
      exact (Subgroup.commutator_mono le_rfl gen).trans
        (Stationary.comm_join' (fixed.le.trans bot_le) (Subgroup.commutator_mono km le_rfl))
    · have z : ⁅w.SD, w.D⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
        (fun _ hx => (mem_B.mp hx).2.2)
      exact (Subgroup.commutator_mono kd le_rfl).trans
        (Stationary.comm_join (Subgroup.commutator_mono le_rfl inf_le_left) (z.le.trans bot_le))
  have rule (X : Subgroup P) : Stationary.commRule.inside X = ⁅cdK X, X⁆ := by
    rw [Stationary.commRule_eq, Subgroup.commutator_comm]
  have zero := Escape.common_zero w c.minimal Stationary.commRule (by
    intro G hg
    rw [rule, rule, (O4Mixed.line_data c hb hg).2.2]
    refine le_antisymm ?_ (Subgroup.commutator_mono le_rfl hg.1.le)
    have gen : G ≤ (w.HM ⊓ G) ⊔ w.N := by
      intro x hx
      obtain ⟨m, hm, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
        (show x ∈ w.HM ⊔ w.N by rw [plane]; exact Subgroup.mem_top _)
      exact mul_mem (Subgroup.mem_sup_left ⟨hm, (G.mul_mem_cancel_right
        (hg.1.le hn)).mp hx⟩) (Subgroup.mem_sup_right hn)
    refine (Subgroup.commutator_mono le_rfl gen).trans (Stationary.comm_join' ?_ le_rfl)
    refine (Subgroup.commutator_mono (kn.trans kd) le_rfl).trans (Stationary.comm_join ?_ ?_)
    · exact (Subgroup.commutator_mono le_rfl inf_le_left).trans (fixed.le.trans bot_le)
    · exact (Subgroup.commutator_mono le_rfl
        (inf_le_inf_right G (CD.topRule.inside_le w.M))).trans (h.2 G hg)) (by
    rw [rule, rule, eq]
    exact h.1)
  rw [rule] at zero
  have full : w.N ≤ w.HN := (L15.biggest w.N).enlarge
    ⟨le_rfl, CD.bottomRule.inside_le _, Subgroup.commutator_eq_bot_iff_le_centralizer.mp zero⟩
    (CD.topRule.inside_le _)
  have hn : w.HN = w.N := le_antisymm (CD.topRule.inside_le _) full
  rw [Witness.imageN, hn, sup_eq_left.mpr (show w.D ≤ w.N from inf_le_right), O4.iN c] at middle
  contradiction

/-- [OPEN] L3/leaf_O5_draft.md §3 O5d-1: incomparable towers up to the first vanishing level. -/
theorem leaf_O5d_1 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.apart w) : False := by
  sorry

/-- [OPEN] L3/leaf_O5_draft.md §3 O5d-2: equality at level one with some escaping line. -/
theorem leaf_O5d_2 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2)
    (h : O5.escaping w) : False := by
  sorry

theorem leaf_O5 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) : False := by
  rcases split_O5 w c hb plane hs middle with h | h | h | h | h
  · exact leaf_O5a w c hb plane hs middle h
  · exact leaf_O5b w c hb plane hs middle h
  · exact leaf_O5c w c hb plane hs middle h
  · exact leaf_O5d_1 w c hb plane hs middle h
  · exact leaf_O5d_2 w c hb plane hs middle h

namespace N16

open Subgroup

omit [Finite P] in
private theorem card_rel (X Y : Subgroup P) :
    Nat.card (X ⊓ Y : Subgroup P) * X.relIndex Y = Nat.card Y := by
  have h := (X.subgroupOf Y).card_mul_index
  have e : X.subgroupOf Y = (X ⊓ Y).subgroupOf Y := by
    ext y
    exact ⟨fun hy => ⟨hy, y.property⟩, fun hy => hy.1⟩
  have hc : Nat.card (X.subgroupOf Y) = Nat.card (X ⊓ Y : Subgroup P) := by
    rw [e]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv
  rw [hc] at h
  exact h

private theorem card_lattice (X Y : Subgroup P) :
    Nat.card X * Nat.card Y ≤
      Nat.card (X ⊔ Y : Subgroup P) * Nat.card (X ⊓ Y : Subgroup P) := by
  have h := relIndex_le_of_le_right (show Y ≤ X ⊔ Y from le_sup_right) (rel_ne_zero X _)
  have hX := card_rel X (X ⊔ Y)
  rw [inf_eq_left.mpr le_sup_left] at hX
  rw [← card_rel X Y, ← hX, ← mul_assoc, mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

private theorem weight_sup {X Y : Subgroup P} (hx : CD.MaximalWeight X)
    (hy : CD.MaximalWeight Y) : CD.MaximalWeight (X ⊔ Y) := by
  have h₁ : centralizer (X : Set P) ⊔ centralizer (Y : Set P) ≤
      centralizer ((X ⊓ Y : Subgroup P) : Set P) :=
    sup_le (centralizer_le (show (↑(X ⊓ Y : Subgroup P) : Set P) ⊆ ↑X from inf_le_left))
      (centralizer_le (show (↑(X ⊓ Y : Subgroup P) : Set P) ⊆ ↑Y from inf_le_right))
  have h₂ : centralizer (X : Set P) ⊓ centralizer (Y : Set P) ≤
      centralizer ((X ⊔ Y : Subgroup P) : Set P) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right))
  have prod : CD.weight X * CD.weight Y ≤ CD.weight (X ⊔ Y) * CD.weight (X ⊓ Y) := by
    unfold CD.weight
    rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card (X ⊔ Y : Subgroup P)), mul_comm
      (Nat.card (centralizer ((X ⊔ Y : Subgroup P) : Set P)))]
    exact Nat.mul_le_mul (card_lattice X Y) ((card_lattice _ _).trans
      (Nat.mul_le_mul (card_le_of_le h₁) (card_le_of_le h₂)))
  intro Z
  apply (hx Z).trans
  exact Nat.le_of_mul_le_mul_right (prod.trans (Nat.mul_le_mul_left _ (hy _)))
    (Nat.mul_pos Nat.card_pos Nat.card_pos)

-- A maximal member among the maximizers contains all of them, by closure under joins.
private theorem greatest_max (G : Type) [Group G] [Finite G] :
    CD.MaximalWeight (CD.greatest G) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨X, _, hX⟩ := Finset.univ.exists_max_image
    (CD.weight (P := G)) Finset.univ_nonempty
  have mx : CD.MaximalWeight X := fun Y => hX Y (Finset.mem_univ _)
  let S := Finset.univ.filter (CD.MaximalWeight (P := G))
  have mem (Y : Subgroup G) : Y ∈ S ↔ CD.MaximalWeight Y := by simp [S]
  obtain ⟨A, ha, largest⟩ := S.exists_max_image (fun Y => Nat.card Y) ⟨X, (mem X).mpr mx⟩
  have ma := (mem A).mp ha
  have e : CD.greatest G = A := by
    apply le_antisymm
    · refine iSup_le fun Y => iSup_le fun hY => ?_
      have eq : A = A ⊔ Y := eq_of_le_of_card_ge le_sup_left
        (largest _ ((mem _).mpr (weight_sup ma hY)))
      exact le_sup_right.trans eq.ge
    · exact le_iSup_of_le A (le_iSup_of_le ma le_rfl)
  exact e.symm ▸ ma

private theorem comm (G : Subgroup P) :
    cdH G ≤ centralizer (cdK G : Set P) := by
  apply le_centralizer_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg G.subtype (mem_centralizer_iff.mp
    (show x ∈ centralizer (CD.greatest G : Set G) from hx) y hy)

-- A commuting pair in G that matches both cardinalities must be the extreme pair.
private theorem bottom_eq {G X Y : Subgroup P} (hx : X ≤ G) (hy : Y ≤ G)
    (hc : X ≤ centralizer (Y : Set P)) (hX : Nat.card (cdH G) ≤ Nat.card X)
    (hY : Nat.card (cdK G) ≤ Nat.card Y) : Y = cdK G := by
  have sub : Y.subgroupOf G ≤ centralizer (X.subgroupOf G : Set G) := by
    intro y h
    apply mem_centralizer_iff.mpr
    intro x h'
    exact Subtype.ext (mem_centralizer_iff.mp ((le_centralizer_iff.mp hc) h) _ h')
  have m : CD.MaximalWeight (X.subgroupOf G) := by
    intro Z
    apply (greatest_max G Z).trans
    change Nat.card ((CD.greatest G).map G.subtype) ≤ _ at hX
    change Nat.card ((centralizer (CD.greatest G : Set G)).map G.subtype) ≤ _ at hY
    rw [card_map_of_injective G.subtype_injective,
      ← Nat.card_congr (subgroupOfEquivOfLe hx).toEquiv] at hX
    rw [card_map_of_injective G.subtype_injective,
      ← Nat.card_congr (subgroupOfEquivOfLe hy).toEquiv] at hY
    exact Nat.mul_le_mul hX (hY.trans (card_le_of_le sub))
  have le : X.subgroupOf G ≤ CD.greatest G :=
    le_iSup_of_le _ (le_iSup_of_le m le_rfl)
  have eq : X = cdH G := eq_of_le_of_card_ge (by
    rw [← map_subgroupOf_eq_of_le hx]
    exact map_mono le) hX
  subst X
  apply eq_of_le_of_card_ge _ hY
  intro y h
  refine ⟨⟨y, hy h⟩, ?_, rfl⟩
  apply mem_centralizer_iff.mpr
  intro x h'
  exact Subtype.ext (mem_centralizer_iff.mp ((le_centralizer_iff.mp hc) h) _
    ⟨x, h', rfl⟩)

private theorem meet_lines (w : Witness P) {G H : Subgroup P} (hg : w.Intermediate G)
    (hh : w.Intermediate H) (ne : G ≠ H) : G ⊓ H ≤ w.N := by
  have lo : w.N ≤ G ⊓ H := le_inf hg.1.le hh.1.le
  have hi : G ⊓ H ≤ G := inf_le_left
  have p := relIndex_mul_relIndex _ _ _ lo hi
  rw [(w.index_line hg).1] at p
  rcases (Nat.dvd_prime Nat.prime_two).mp
    (show w.N.relIndex (G ⊓ H) ∣ 2 from ⟨_, p.symm⟩) with e | e
  · exact relIndex_eq_one.mp e
  rw [e] at p
  have le : G ≤ H := (show G ≤ G ⊓ H from relIndex_eq_one.mp (by omega)).trans inf_le_right
  exact (ne (eq_of_le_of_card_ge le
    (Nat.card_congr (w.overIso _ _ hg.1 hg.2 hh.1 hh.2).some.toEquiv).ge)).elim

private theorem card_meet {C L T : Subgroup P} (hn : ¬ C ≤ L) (ht : T.index = 2) :
    Nat.card (L ⊓ C : Subgroup P) ≤ Nat.card (T ⊓ C : Subgroup P) := by
  have hl : L.relIndex C ≠ 1 := mt relIndex_eq_one.mp hn
  have nz := rel_ne_zero L C
  have hi := relIndex_le_of_le_right (show C ≤ ⊤ from le_top) (rel_ne_zero T _)
  rw [relIndex_top_right, ht] at hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (rel_ne_zero T C))
  exact (Nat.mul_le_mul_left _ (show T.relIndex C ≤ L.relIndex C by omega)).trans
    ((card_rel L C).trans (card_rel T C).symm).le

-- If two distinct lines share K, their common ambient centralizer meets every
-- line in at least |H_G| elements: it lies in N or loses at most a factor two.
private theorem propagate (w : Witness P) {G H : Subgroup P} (hg : w.Intermediate G)
    (hh : w.Intermediate H) (ne : G ≠ H) (eq : cdK G = cdK H)
    (T : Subgroup P) (ht : w.Intermediate T) : cdK G = cdK T := by
  let C := centralizer (cdK G : Set P)
  have kn : cdK G ≤ w.N := (le_inf (CD.bottomRule.inside_le G)
    (eq.le.trans (CD.bottomRule.inside_le H))).trans (meet_lines w hg hh ne)
  have g : cdH G ≤ G ⊓ C := le_inf (CD.topRule.inside_le _) (comm G)
  have h : cdH H ≤ H ⊓ C := le_inf (CD.topRule.inside_le _) (by
    unfold C
    rw [eq]
    exact comm H)
  have e := (w.overIso T G ht.1 ht.2 hg.1 hg.2).some
  refine bottom_eq (X := T ⊓ C) inf_le_left (kn.trans ht.1.le) inf_le_right ?_
    (CD.bottomRule.card_inside e).le
  by_cases cg : C ≤ G
  · by_cases ch : C ≤ H
    · have ct := ((le_inf cg ch).trans (meet_lines w hg hh ne)).trans ht.1.le
      exact (CD.topRule.card_inside e).le.trans
        (card_le_of_le (g.trans (inf_le_right.trans (le_inf ct le_rfl))))
    · have f := (w.overIso T H ht.1 ht.2 hh.1 hh.2).some
      exact (CD.topRule.card_inside f).le.trans
        ((card_le_of_le h).trans (card_meet ch (w.index_line ht).2))
  · exact (CD.topRule.card_inside e).le.trans
      ((card_le_of_le g).trans (card_meet cg (w.index_line ht).2))

end N16

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.7; c4/test1/report.md H2.7.
Exactly two equal character kernels are excluded. -/
theorem split_N16 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) :
    w.Independent ∨ w.Common := by
  by_cases hi : w.Independent
  · exact Or.inl hi
  unfold Witness.Independent at hi
  push Not at hi
  obtain ⟨G, H, hg, hh, ne, eq⟩ := hi
  have all := N16.propagate w hg hh ne eq
  exact Or.inr fun X Y hx hy => (all X hx).symm.trans (all Y hy)

namespace O6

variable (w : Witness P)

def plane : Prop := w.D.relIndex (w.HM ⊔ w.D) = 4

def line : Prop := w.D.relIndex (w.HM ⊔ w.D) = 2 ∧ w.q = 2 ∧ w.imageN = 2

/-- Odd in P/M means that the square misses M. For imageN = 2 this
is constant on the exterior coset of a given overgroup top. -/
def oddLift : Prop :=
  ∃ G, w.Intermediate G ∧ ∃ x ∈ cdH G, x ∉ w.HN ∧ x ^ 2 ∉ w.M

def bothEven : Prop := line w ∧ ¬ oddLift w

def planeEqual : Prop :=
  plane w ∧ w.s = 1 ∧ O4.equalWeight w ∧ 4 ≤ w.q ∧ (w.imageN = 2 ∨ w.imageN = 4)

def sharedDirection : Prop :=
  w.q = 4 ∧ (∀ x ∈ cdK w.M, x ^ 2 = 1) ∧ w.imageN = 2 ∧ oddLift w ∧
    ∃ G, w.Intermediate G ∧ O4.I w ≤ cdK G

def planeStrict : Prop :=
  plane w ∧ w.s = 1 ∧ O4.measure w.M = 4 * O4.measure w.D ∧
    cdK w.M ⊔ w.D = w.M ∧ cdK w.M ⊓ w.D ≤ w.HD ∧
    w.D.relIndex (cdK w.N ⊔ w.D) = 2 ∧ (w.imageN = 2 ∨ w.imageN = 4)

open Subgroup L10 O4
variable {w} {G A T : Subgroup P}

private theorem lineInfo (c : w.Branch 1 1) (hb : w.b = 2) (hg : w.Intermediate G) :
    Stationary.Line w G ∧ (cdK G).relIndex (cdK w.N) = 2 := by
  obtain ⟨eq, he, kl, span⟩ := Stationary.line_eq w c.toSafe c.rank.1.ge hg
  have hi : (cdK G).relIndex (cdK w.N) = w.N.relIndex (cdH G) := by
    have card : Nat.card w.HN * w.N.relIndex (cdH G) = Nat.card (cdH G) := by
      rw [← he, ← inf_relIndex_right, Stationary.card_idx inf_le_right]
    change Nat.card (cdH G) * Nat.card (cdK G) = Nat.card w.HN * Nat.card (cdK w.N) at eq
    rw [← card, ← Stationary.card_idx kl, mul_right_comm, mul_assoc] at eq
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos eq)).symm
  have out : ¬ cdH G ≤ w.N := by
    intro l
    have e := (inf_eq_right.mpr l).symm.trans he
    have h : w.b ≤ 1 := by
      apply w.lineMax_le
      intro H hh
      have inc : w.HN ≤ cdH H :=
        (Stationary.line_eq w c.toSafe c.rank.1.ge hh).2.1.ge.trans inf_le_right
      have eq' := eq_of_le_of_card_ge inc
        ((CD.topRule.card_inside (w.overIso H G hh.1 hh.2 hg.1 hg.2).some).le.trans
          (congrArg (fun X : Subgroup P => Nat.card X) e).le)
      exact (relIndex_eq_one.mpr eq'.ge).le
    omega
  have b := relIndex_le_of_le_right (best G).left (rel_ne_zero w.N _)
  rw [(w.index_line hg).1] at b
  have nz := rel_ne_zero w.N (cdH G)
  have ne := mt relIndex_eq_one.mp out
  exact ⟨⟨hg, he, kl, span, hi.le.trans b, out, Stationary.line_gen w hg (best G).left out⟩,
    hi.trans (by omega)⟩

private theorem distinct (indep : w.Independent) :
    ∃ G H, w.Intermediate G ∧ w.Intermediate H ∧ ¬ cdK G ≤ cdK H := by
  obtain ⟨G,H,hg,hh,gen⟩ := w.two_lines
  have ne : G ≠ H := by
    rintro rfl
    exact hg.2.ne (by simpa using gen)
  exact ⟨G,H,hg,hh,fun h => indep G H hg hh ne (eq_of_le_of_card_ge h
    (CD.bottomRule.card_inside (w.overIso G H hg.1 hg.2 hh.1 hh.2).some).ge)⟩

-- A pair beating m(N) with one side in N would optimize after every line cut.
-- Hence that side would contain two distinct hyperplanes of K_N, and thus W.
private theorem oneIn (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (p : Pair ⊤ A T) (tn : T ≤ w.N) :
    Nat.card A * Nat.card T ≤ mass w.N := by
  by_contra! gt
  have all (G) (hg : w.Intermediate G) : cdK G ≤ T := by
    have q : Pair G (A ⊓ G) T :=
      ⟨inf_le_right, tn.trans hg.1.le, p.cent.trans (centralizer_le inf_le_left)⟩
    have b := relIndex_le_of_le_right p.left (rel_ne_zero G _)
    rw [relIndex_top_right, (w.index_line hg).2] at b
    have eq : mass G = mass w.N := (Stationary.line_eq w c.toSafe c.rank.1.ge hg).1
    have opt : Opt G (mass G) (A ⊓ G) T := by
      refine ⟨q, le_antisymm (bound _ q) (le_of_not_gt fun h => gt.not_ge ?_)⟩
      rw [← card_cut G A, mul_right_comm, mul_comm _ (G.relIndex A)]
      exact (Nat.mul_le_mul_right _ b).trans ((gap w h).trans eq.le)
    exact lower opt.flip
  obtain ⟨G,H,hg,hh,ne⟩ := distinct indep
  have span := L12.fills (lineInfo c hb hh).1.sub (lineInfo c hb hh).2 (lineInfo c hb hg).1.sub ne
  have sub : cdK w.N ≤ T := span.ge.trans (sup_le (all G hg) (all H hh))
  have an : A ≤ w.N := by
    by_contra out
    exact movedW c out ((Stationary.centerK _).trans (sub.trans p.cent))
  exact gt.not_ge (bound _ ⟨an, tn, p.cent⟩)

private theorem ambientEq (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent) :
    mass (⊤ : Subgroup P) = mass w.N := by
  have p := best (⊤ : Subgroup P)
  have q := inN w
  refine le_antisymm (Nat.le_of_mul_le_mul_right ?_
    (show 0 < mass w.N from Nat.mul_pos Nat.card_pos Nat.card_pos)) (mono le_top)
  exact (combine_le _ _ _ _).trans (Nat.mul_le_mul
    (oneIn c hb indep (p.toPair.combine q.toPair) (inf_le_right.trans (best w.N).right))
    (oneIn c hb indep (p.flip.toPair.combine q.flip.toPair) (inf_le_right.trans (best w.N).left)))

private theorem lineData (c : w.Branch 1 1) (hg : w.Intermediate (w.HM ⊔ w.N)) :
    line w ∧ w.HD ≤ w.HN := by
  let X := w.HM ⊔ w.D
  have hd : w.D.relIndex X = 2 := by
    unfold X
    rw [relIndex_sup_right, Witness.D, inf_comm, rel_inf_of_le (best w.M).left,
      ← relIndex_sup_right, (w.index_line hg).1]
  have xm : X ≤ w.M := sup_le (best w.M).left inf_le_left
  have move : ¬ X ≤ w.N := fun h => c.moving (le_inf (best w.M).left (le_sup_left.trans h))
  obtain ⟨eq, cut⟩ := L12.wall (show w.D ≤ X from le_sup_right) hd c.safe
    (show w.W ≤ cent w.D from fun _ hz =>
      centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2) (movedW c move)
  have mx : mass w.M = mass X := le_antisymm
    (bound X ⟨le_sup_left, (Stationary.val_pair _).trans le_sup_left, (best w.M).cent⟩) (mono xm)
  have xh : cdH X = w.HM := by
    have o := (best X).enlarge xm
    rw [← mx] at o
    exact le_antisymm (upper o) (upper (show Opt X (mass X) w.HM (cdK w.M) from
      ⟨⟨le_sup_left, (Stationary.val_pair _).trans le_sup_left, (best w.M).cent⟩, mx⟩))
  rw [xh] at cut
  change w.HM ⊓ w.D = w.HD at cut
  have q : w.q = 2 := by
    rw [Witness.q, ← cut, inf_relIndex_left, ← relIndex_sup_right]
    exact hd
  have nd : mass w.N = mass w.D := (mIso w).symm.trans (mx.trans
    ((L12.optimal X).2.trans (eq.trans (L12.optimal w.D).2.symm)))
  have o := (best w.D).enlarge (show w.D ≤ w.N from inf_le_right)
  rw [← nd] at o
  have inc : w.HD ≤ w.HN := upper o
  have k : w.HD.relIndex w.HN = w.q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.HD))
    rw [Witness.q, Stationary.card_idx inc,
      Stationary.card_idx (show w.HD ≤ w.HM from cut.ge.trans inf_le_left)]
    exact (CD.topRule.card_inside w.iso.some).symm
  have l := relIndex_le_of_le_left (best w.D).left (rel_ne_zero _ w.HN)
  rw [projN, k, q] at l
  exact ⟨⟨hd,q,(images c).resolve_right (by omega)⟩, inc⟩

-- With D ≤ H_N and all lifts even, the line tops cover the even subgroup.
-- The latter cannot be a union of two proper centralizers.
private theorem properD (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (ev : bothEven w) (inc : w.HD ≤ w.HN) : w.HD.relIndex w.D ≠ 1 := by
  intro one
  have dn := (relIndex_eq_one.mp one).trans inc
  have idx : w.D.relIndex w.HN = 2 := (projN w).trans ev.1.2.2
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  let E := L10.even f
  have hn : w.HN ≤ E := by
    intro x hx
    change f x ^ 2 = 1
    rw [← map_pow]
    apply (ker _).mpr
    by_cases d : x ∈ w.D
    · exact w.M.pow_mem d.1 _
    have l := O4Two.prod_two idx hx d (w.HN.inv_mem hx) (mt inv_mem_iff.mp d)
    rw [inv_inv, ← sq] at l
    exact l.1
  have ne : w.N ⊓ E ≤ w.HN := by
    have i := relIndex_mul_relIndex _ _ _ dn (best w.N).left
    rw [idx, iN c] at i
    by_contra out
    have full := L12.fills (best w.N).left (by omega : w.HN.relIndex w.N = 2)
      (show w.N ⊓ E ≤ w.N from inf_le_left) out
    have sub : w.N ≤ E := full.ge.trans (sup_le inf_le_right hn)
    obtain ⟨x,hx,h⟩ := w.square_outside c.full
    exact h ((ker _).mp (by rw [map_pow]; exact sub hx))
  have topEven {X} (h : w.Intermediate X) : cdH X ≤ E := by
    intro x hx
    by_cases n : x ∈ w.HN
    · exact hn n
    change f x ^ 2 = 1
    rw [← map_pow]
    exact (ker _).mpr (Classical.byContradiction fun odd => ev.2 ⟨X,h,x,hx,n,odd⟩)
  have cover {x} (hx : x ∈ E) : ∃ X, w.Intermediate X ∧ x ∈ cdH X := by
    obtain ⟨X,hg,hxg⟩ := w.covered x
    have g := (lineInfo c hb hg).1
    obtain ⟨a,ha,n,hn',rfl⟩ := mem_sup_of_normal_right.mp (g.gen.ge hxg)
    have l := ne (show n ∈ w.N ⊓ E from ⟨hn', (E.mul_mem_cancel_left (topEven hg ha)).mp hx⟩)
    exact ⟨X,hg,(cdH X).mul_mem ha (g.meet.ge l).2⟩
  obtain ⟨G,H,hg,hh,out⟩ := distinct indep
  obtain ⟨b,bg,bh⟩ := SetLike.not_le_iff_exists.mp out
  have bn := (lineInfo c hb hg).1.sub bg
  obtain ⟨_,_,rw',ri⟩ := O4Two.zrank c
  obtain ⟨z,hz,zo⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.W ≤ w.R from
    fun h => by have := relIndex_eq_one.mpr h; omega)
  have miss {X} (h : w.Intermediate X) : z ∉ cdK X := by
    intro k
    have fill := L12.fills rw' ri (zpowers_le.mpr hz) (fun l => zo (l (mem_zpowers z)))
    have o := (lineInfo c hb h).1
    apply movedW c o.out
    exact fill.ge.trans (sup_le ((zpowers_le.mpr k).trans (best X).cent)
      (fun _ hr => centralizer_le le_top (mem_B.mp hr).2.2))
  let C (u : P) := centralizer ({u} : Set P)
  have side {x} (hx : x ∈ E) : x ∈ C b ∨ x ∈ C (b*z⁻¹) := by
    obtain ⟨X,hg',hx'⟩ := cover hx
    have commute {u} (hu : u ∈ cdK X) : x ∈ C u :=
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp ((best X).cent hu) _ hx')
    by_cases k : b ∈ cdK X
    · exact Or.inl (commute k)
    exact Or.inr (commute (O4Two.prod_two (lineInfo c hb hg').2 bn k
      (Stationary.centerK _ hz) (miss hg')))
  have not_all {X} (h : w.Intermediate X) {u} (hu : u ∈ cdK w.N) (k : u ∉ cdK X) :
      ¬ cdH X ≤ C u := by
    intro l
    exact k (Stationary.intoK (X := X) (A := zpowers u) (zpowers_le.mpr (h.1.le ((best w.N).right hu)))
      (zpowers_le.mpr (mem_centralizer_iff.mpr fun _ hx =>
        mem_centralizer_singleton_iff.mp (l hx))) (mem_zpowers u))
  have bk : b*z⁻¹ ∉ cdK G := fun h => miss hg
    (inv_mem_iff.mp (((cdK G).mul_mem_cancel_left bg).mp h))
  obtain ⟨x,hx,xo⟩ := SetLike.not_le_iff_exists.mp (not_all hh bn bh)
  obtain ⟨y,hy,yo⟩ := SetLike.not_le_iff_exists.mp (not_all hg
    ((cdK w.N).mul_mem bn ((cdK w.N).inv_mem (Stationary.centerK _ hz))) bk)
  have xe := topEven hh hx
  have ye := topEven hg hy
  rcases side (E.mul_mem xe ye) with k|k
  · exact xo (((C b).mul_mem_cancel_right ((side ye).resolve_right yo)).mp k)
  · exact yo (((C (b*z⁻¹)).mul_mem_cancel_left ((side xe).resolve_left xo)).mp k)

private theorem escapeBoth (ambient : mass (⊤ : Subgroup P) = mass w.N)
    (ne : mass w.N ≠ mass w.D) : ¬ cdK w.M ≤ w.N ∧ ¬ cdK w.N ≤ w.D := by
  have bd : Bound ⊤ (mass w.N) := ambient ▸ bound ⊤
  have p := ((inM w).flip.join (inN w).flip bd).flip
  have out : ¬ cdK w.M ⊔ cdK w.N ≤ w.D := fun sub => ne
    (le_antisymm (p.eq.ge.trans (bound _ ⟨xD w,sub,p.cent⟩)) (mono inf_le_right))
  constructor
  · intro l
    have o : Opt w.N (mass w.N) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
      ⟨⟨(xD w).trans inf_le_right,sup_le l (best w.N).right,p.cent⟩,p.eq⟩
    exact out (sup_le (le_inf (best w.M).right l) ((lower o).trans (xD w)))
  · intro l
    have o : Opt w.M (mass w.M) (X₀ w) (cdK w.M ⊔ cdK w.N) :=
      ⟨⟨(xD w).trans inf_le_left,sup_le (best w.M).right (l.trans inf_le_left),p.cent⟩,
        p.eq.trans (mIso w).symm⟩
    exact out (sup_le ((lower o).trans (xD w)) l)

-- Both pairs obtained by combining the extreme pairs for M and D have a
-- side in D. Each must lose a factor of two if the bottom of M escapes.
private theorem fourLoss (out : ¬ cdK w.M ≤ w.N) : 4 * mass w.D ≤ mass w.M := by
  have h := best w.M
  have d := (best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have loss {A T : Subgroup P} (p : Pair w.M A T) (l : T ≤ w.D) :
      2 * (Nat.card A * Nat.card T) ≤ mass w.M := by
    apply gap w
    exact lt_of_not_ge fun hi => out ((lower (show Opt w.M (mass w.M) A T from
      ⟨p, le_antisymm (bound _ p) hi⟩).flip).trans (l.trans inf_le_right))
  have a1 := loss (h.toPair.combine d.toPair) (inf_le_right.trans (best w.D).right)
  have a2 := loss (h.flip.toPair.combine d.flip.toPair) (inf_le_right.trans (best w.D).left)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < mass w.M from Nat.mul_pos Nat.card_pos Nat.card_pos)
  rw [mul_left_comm]
  have b := Nat.mul_le_mul a1 a2
  rw [mul_mul_mul_comm] at b
  exact (Nat.mul_le_mul_left 4 (combine_le _ _ _ _)).trans b

private theorem planeData (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (full : w.HM ⊔ w.N = ⊤) (s : w.s = 1) : planeEqual w ∨ planeStrict w := by
  have i := idx4 full (best w.M).left
  have pl : plane w := by rw [plane, relIndex_sup_right]; exact i
  have amb := ambientEq c hb indep
  by_cases eq : mass w.N = mass w.D
  · have weight : equalWeight w := by rw [equalWeight,meas,meas,amb,eq]
    have lo := relIndex_le_of_le_left (best w.D).left (rel_ne_zero _ w.HM)
    exact Or.inl ⟨pl,s,weight,i.ge.trans lo,images c⟩
  obtain ⟨out,out'⟩ := escapeBoth amb eq
  have miss : ¬ w.W ≤ w.HM := fun l => movedW c out (l.trans (best w.M).flip.cent)
  have p := cdCut (best w.M).toPair c.safe (show w.W ≤ cent w.D from fun _ hz =>
    centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2)
  have gain := Nat.mul_le_mul
    (twice (show ¬ w.W ≤ w.HM ⊓ w.D from fun l => miss (l.trans inf_le_left)))
    (twice (show ¬ w.W ≤ cdK w.M ⊓ w.D from
      fun l => miss (l.trans (inf_le_left.trans (Stationary.val_pair _)))))
  let a := (2 * Nat.card ↥(w.HM ⊓ w.D)) * (2 * Nat.card ↥(cdK w.M ⊓ w.D))
  have prod : mass w.M = a * w.D.relIndex (cdK w.M) := by
    rw [← (best w.M).eq, ← card_cut w.D (cdH w.M), ← card_cut w.D (cdK w.M), i]
    unfold a
    ring
  have dm := idx4 c.full le_rfl
  have hi := relIndex_le_of_le_right (best w.M).right (rel_ne_zero w.D _)
  rw [dm] at hi
  have low := fourLoss out
  have lim : mass w.M ≤ 4 * a := prod.le.trans
    ((Nat.mul_le_mul_left a hi).trans (mul_comm _ _).le)
  have ad : mass w.D ≤ a := Nat.le_of_mul_le_mul_left (low.trans lim) (by decide)
  have opt : Opt w.D (mass w.D) _ _ := ⟨p,le_antisymm (bound _ p) (ad.trans gain)⟩
  have ratio := le_antisymm (lim.trans (Nat.mul_le_mul_left 4 (gain.trans (bound _ p)))) low
  have ic : w.D.relIndex (cdK w.M) = 4 := by
    apply le_antisymm hi
    apply Nat.le_of_mul_le_mul_left _ ((show 0 < mass w.D from
      Nat.mul_pos Nat.card_pos Nat.card_pos).trans_le ad)
    rw [← prod,ratio,mul_comm]
    exact Nat.mul_le_mul_left _ (gain.trans (bound _ p))
  have gen : cdK w.M ⊔ w.D = w.M := by
    have l := sup_le (best w.M).right (show w.D ≤ w.M from inf_le_left)
    have e := relIndex_mul_relIndex _ _ _ le_sup_right l
    rw [relIndex_sup_right,ic,dm] at e
    exact le_antisymm l (relIndex_eq_one.mp (by omega))
  refine Or.inr ⟨pl,s,by rw [meas,meas,ratio],gen,le_sup_left.trans (upper opt.flip),?_,images c⟩
  rw [relIndex_sup_right]
  have nz := rel_ne_zero w.D (cdK w.N)
  have ne := mt relIndex_eq_one.mp out'
  have u : w.D.relIndex (cdK w.N) ≤ 2 := by
    rw [← inf_relIndex_right]
    apply O4Two.two_cover inf_le_right
    intro x hx xo y hy yo
    have xm : x ∉ w.M := fun h => xo ⟨⟨h,(best w.N).right hx⟩,hx⟩
    have l := O4Two.even_split ((best w.N).right hx) xm (O4Two.even_bot c hx)
      ((best w.N).right hy) (O4Two.even_bot c hy)
    exact ⟨l.resolve_left (fun h => yo ⟨h,hy⟩), (cdK w.N).mul_mem hy ((cdK w.N).inv_mem hx)⟩
  omega

end O6

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §§3–9; L3/leaf_O6_review.md §4.
Split on the projection of H_M before using any projection conclusion for H_N. -/
theorem split_O6 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) :
    (O6.plane w ∧ 2 ≤ w.s) ∨
    (O6.line w ∧ O6.oddLift w) ∨
    (O6.bothEven w ∧ 3 ≤ w.s) ∨
    (O6.bothEven w ∧ w.s = 2) ∨
    (O6.bothEven w ∧ w.s = 1 ∧ w.HD.relIndex w.D = 2) ∨
    (O6.planeEqual w ∧ O6.sharedDirection w) ∨
    (O6.planeEqual w ∧ ¬ O6.sharedDirection w) ∨
    O6.planeStrict w ∨
    (O6.bothEven w ∧ w.s = 1 ∧ 4 ≤ w.HD.relIndex w.D) := by
  rcases w.imageM_cases c.moving with hg|full
  · obtain ⟨line,inc⟩ := O6.lineData c hg
    right
    by_cases odd : O6.oddLift w
    · exact Or.inl ⟨line,odd⟩
    have ev : O6.bothEven w := ⟨line,odd⟩
    right
    rcases split_N14 w c with hs|hs
    · right; right
      by_cases small : w.HD.relIndex w.D < 4
      · exact Or.inl ⟨ev,hs,(O4.nextFour w small).resolve_left (O6.properD c hb indep ev inc)⟩
      right; right; right; right
      exact ⟨ev,hs,le_of_not_gt small⟩
    · rcases hs.eq_or_lt with e|l
      · exact Or.inr (Or.inl ⟨ev,e.symm⟩)
      exact Or.inl ⟨ev,l⟩
  rcases split_N14 w c with hs|hs
  · right; right; right; right; right
    rcases O6.planeData c hb indep full hs with eq|st
    · by_cases h : O6.sharedDirection w
      · exact Or.inl ⟨eq,h⟩
      exact Or.inr (Or.inl ⟨eq,h⟩)
    exact Or.inr (Or.inr (Or.inl st))
  exact Or.inl ⟨by rw [O6.plane,Subgroup.relIndex_sup_right]; exact O4.idx4 full (O4.best w.M).left,hs⟩

namespace O6Plane

open Subgroup Stationary Escape
open scoped commutatorElement

variable {w : Witness P} {G X Y : Subgroup P} {x y v : P}

private theorem line (c : w.Branch 1 1) (hb : w.b = 2) (hg : w.Intermediate G) :
    Line w G := (O6.lineInfo c hb hg).1

private theorem marker (c : w.Branch 1 1) :
    ∃ v ∈ w.W, ∀ x ∉ w.N, x ∉ centralizer ({v} : Set P) := by
  obtain ⟨_, _, _, idx⟩ := O4Two.zrank c
  obtain ⟨v, hv, vr⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ w.W ≤ w.R from fun h => by have := relIndex_eq_one.mpr h; omega)
  refine ⟨v, hv, ?_⟩
  intro x xn xv
  have fix : w.W ≤ centralizer ({x} : Set P) := by
    have inc : w.R ≤ centralizer ({x} : Set P) := fun _ hz =>
      centralizer_le (show ({x} : Set P) ⊆ ↑(⊤ : Subgroup P) from fun _ _ => mem_top _)
        (mem_B.mp hz).2.2
    intro z hz
    by_cases h : z ∈ w.R
    · exact inc h
    have vx := mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp xv).symm
    exact ((centralizer ({x} : Set P)).mul_mem_cancel_right (inv_mem vx)).mp
      (inc (O4.twoCoset idx hz hv h vr))
  exact O4.movedW c (A := zpowers x) (fun h => xn (h (mem_zpowers x)))
    (le_centralizer_iff.mpr (zpowers_le.mpr (mem_centralizer_iff.mpr fun _ hz =>
      mem_centralizer_singleton_iff.mp (fix hz))))

private theorem toggle (l : Line w G) (hx : x ∈ cdH G) (xn : x ∉ w.N)
    (hv : v ∈ w.W) (mv : ∀ t ∉ w.N, t ∉ centralizer ({v} : Set P))
    {a : P} (ha : a ∈ cdK w.N) (na : a ∉ cdK G) : a * v⁻¹ ∈ cdK G := by
  have nv : v ∉ cdK G := fun h => mv x xn (mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp (kcomm G h) x hx))
  have idx : (cdK G).relIndex (cdK w.N) = 2 := by
    have nz := rel_ne_zero (cdK G) (cdK w.N)
    have ne : (cdK G).relIndex (cdK w.N) ≠ 1 := fun h => na (relIndex_eq_one.mp h ha)
    have := l.index
    omega
  exact O4.twoCoset idx ha (centerK _ hv) na nv

private theorem fixes (l : Line w G) (hx : x ∈ cdH G) (xn : x ∉ w.N)
    (hv : v ∈ w.W) (mv : ∀ t ∉ w.N, t ∉ centralizer ({v} : Set P))
    {a : P} (ha : a ∈ cdK w.N) :
    x ∈ centralizer ({a} : Set P) ↔ a ∈ cdK G := by
  have yes {b : P} (hb : b ∈ cdK G) : x ∈ centralizer ({b} : Set P) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (kcomm G hb) x hx)
  refine ⟨fun h => ?_, yes⟩
  by_contra na
  have com : Commute x (a * v⁻¹) := mem_centralizer_singleton_iff.mp
    (yes (toggle l hx xn hv mv ha na))
  have ca : Commute x a := mem_centralizer_singleton_iff.mp h
  apply mv x xn
  apply mem_centralizer_singleton_iff.mpr
  simpa [mul_assoc] using (com.inv_right.mul_right ca).eq

-- Three exterior top lifts cannot have product in H_N. On a point distinguishing
-- two kernels, either that point or its translate by v is moved by just one lift.
private theorem triple_obstruction (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (A : Subgroup P) (cut : A ⊓ w.N ≤ w.HN)
    (lifts : ∀ G, w.Intermediate G → ∃ x ∈ cdH G, x ∉ w.N ∧ x ∈ A) : False := by
  obtain ⟨v, hv, mv⟩ := marker c
  obtain ⟨G, T, hg, ht, gen⟩ := w.two_lines
  have ne : G ≠ T := fun e => hg.2.ne (by rwa [← e, sup_idem] at gen)
  obtain ⟨x, hx, xn, xa⟩ := lifts G hg
  obtain ⟨y, hy, yn, ya⟩ := lifts T ht
  have xy : x * y ∉ w.N := by
    intro h
    have yg := (G.mul_mem_cancel_left (CD.topRule.inside_le _ hx)).mp (hg.1.le h)
    exact yn (N16.meet_lines w hg ht ne ⟨yg, CD.topRule.inside_le _ hy⟩)
  obtain ⟨J, hj, hxy⟩ := w.covered (x*y)
  obtain ⟨z, hz, zn, za⟩ := lifts J hj
  have prod : x*y*z ∈ w.HN := cut ⟨A.mul_mem (A.mul_mem xa ya) za,
    pair_line hj hxy (CD.topRule.inside_le _ hz) xy zn⟩
  have incl : ¬ cdK G ≤ cdK T := fun h => indep _ _ hg ht ne (eq_of_le_of_card_ge h
    (CD.bottomRule.card_inside (w.overIso G T hg.1 hg.2 ht.1 ht.2).some).ge)
  obtain ⟨a, ag, at'⟩ := SetLike.not_le_iff_exists.mp incl
  have lg := line c hb hg
  have lt := line c hb ht
  have lj := line c hb hj
  have ax := fixes lg hx xn hv mv (lg.sub ag)
  have ay := fixes lt hy yn hv mv (lg.sub ag)
  have cent {b : P} (bb : b ∈ cdK w.N) : x*y*z ∈ centralizer ({b} : Set P) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (kcomm w.N bb) _ prod)
  by_cases aj : a ∈ cdK J
  · have az := (fixes lj hz zn hv mv (lg.sub ag)).mpr aj
    exact at' (ay.mp (((centralizer ({a} : Set P)).mul_mem_cancel_left (ax.mpr ag)).mp
      (((centralizer ({a} : Set P)).mul_mem_cancel_right az).mp (cent (lg.sub ag)))))
  let b := a * v⁻¹
  have bt : b ∈ cdK T := toggle lt hy yn hv mv (lg.sub ag) at'
  have bj : b ∈ cdK J := toggle lj hz zn hv mv (lg.sub ag) aj
  have by' := (fixes lt hy yn hv mv (lt.sub bt)).mpr bt
  have bz := (fixes lj hz zn hv mv (lt.sub bt)).mpr bj
  have bg := (fixes lg hx xn hv mv (lt.sub bt)).mp
    (((centralizer ({b} : Set P)).mul_mem_cancel_right by').mp
      (((centralizer ({b} : Set P)).mul_mem_cancel_right bz).mp (cent (lt.sub bt))))
  have vg := inv_mem_iff.mp (((cdK G).mul_mem_cancel_left ag).mp bg)
  exact mv x xn ((fixes lg hx xn hv mv (lg.sub vg)).mpr vg)

private theorem plane_data (c : w.Branch 1 1) (h : O6.plane w ∧ 2 ≤ w.s) :
    w.HM ⊔ w.N = ⊤ ∧ w.HM ⊓ w.N ≤ w.HN ∧ cdK w.M ≤ w.D ∧
      cdK w.N ≤ cdK w.M ⊔ w.SD := by
  have d : w.D.relIndex w.HM = 4 := by
    rw [← relIndex_sup_right]
    exact h.1
  have full : w.HM ⊔ w.N = ⊤ := by
    rcases w.imageM_cases c.moving with hg | e
    · rw [Witness.D, inf_comm, rel_inf_of_le (CD.topRule.inside_le w.M),
        ← relIndex_sup_right, (w.index_line hg).1] at d
      contradiction
    exact e
  have sd := centerRule.inside_le w.D
  have sc : w.SD ≤ centralizer (w.D : Set P) := fun _ hz => (mem_B.mp hz).2.2
  have bound : L15.mass w.M ≤
      Nat.card ↥(w.HM ⊓ w.D) * Nat.card ↥(cdK w.M ⊔ w.SD) := by
    have grow := L15.gain_full w h.2 (L15.biggest w.M).swap.toPair full
    change Nat.card w.HM * Nat.card (cdK w.M) ≤ _
    rw [← L15.size_inf w.HM w.D, d, mul_assoc, mul_comm 4]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ grow).trans (L15.size_le _ _))
  have co : cdK w.M ⊔ w.SD ≤ centralizer (↑(w.HM ⊓ w.D) : Set P) :=
    sup_le ((kcomm _).trans (centralizer_le inf_le_left)) (sc.trans (centralizer_le inf_le_right))
  have p : L15.Pair w.M (w.HM ⊓ w.D) (cdK w.M ⊔ w.SD) :=
    ⟨inf_le_right.trans inf_le_left, sup_le (CD.bottomRule.inside_le _)
      (sd.trans inf_le_left), co⟩
  have ws : w.W ≤ w.SD := fun _ hz => mem_B.mpr
    ⟨c.safe hz, (mem_B.mp hz).2.1, centralizer_le inf_le_right (mem_B.mp hz).2.2⟩
  have wm : w.W ≤ w.HM := ws.trans (le_sup_right.trans (p.opt bound).swap.top)
  have kd : cdK w.M ≤ w.D := by
    refine le_inf (CD.bottomRule.inside_le _) ?_
    by_contra out
    exact O4.movedW c out (wm.trans (le_centralizer_iff.mp (kcomm _)))
  have q : L15.Pair w.N (w.HM ⊓ w.D) (cdK w.M ⊔ w.SD) :=
    ⟨inf_le_right.trans inf_le_right, (sup_le kd sd).trans inf_le_right, co⟩
  have o := q.opt ((L15.mass_iso w.iso.some).ge.trans bound)
  exact ⟨full, (le_inf inf_le_left (le_inf (inf_le_left.trans (CD.topRule.inside_le _))
    inf_le_right)).trans o.top, kd, o.swap.bottom⟩

-- If S is not in K_N the reverse replacement is also optimal: on a full
-- projection the intersection K_N ∩ S is contained in W.
private theorem reverse_cut (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    (bd : cdK w.N ≤ w.D) (no : ¬ w.SD ≤ cdK w.N) :
    cdK w.M ≤ cdK w.N ⊔ w.SD := by
  have gain : w.D.relIndex w.HN ≤ (cdK w.N).relIndex w.SD := by
    rw [O4.projN]
    rcases O4.images c with j | j
    · have nz := rel_ne_zero (cdK w.N) w.SD
      have ne := mt relIndex_eq_one.mp no
      omega
    have le : cdK w.N ⊓ w.SD ≤ w.W := by
      have comm : cdK w.N ⊓ w.SD ≤ centralizer (↑(w.HN ⊔ w.D) : Set P) :=
        L12.cent_join (inf_le_left.trans (kcomm w.N))
          (fun _ hz => (mem_B.mp hz.2).2.2)
      rw [O4.cyclicN c j] at comm
      exact fun _ hz => mem_B.mpr ⟨(mem_B.mp hz.2).1.2, (mem_B.mp hz.2).2.1, comm hz⟩
    have us : w.U ≤ w.SD := fun _ hz => mem_B.mpr
      ⟨O4.ud c hz, (mem_B.mp hz).2.1, centralizer_le inf_le_left (mem_B.mp hz).2.2⟩
    have four : 4 ≤ w.U.relIndex w.SD :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (rel_ne_zero _ _)).mp hs
    have size : Nat.card ↥(cdK w.N ⊓ w.SD) ≤ Nat.card w.U :=
      (card_le_of_le le).trans (centerRule.card_inside w.iso.some).ge
    rw [j]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := ↥(cdK w.N ⊓ w.SD)))
    exact (Nat.mul_le_mul size four).trans
      ((card_idx us).trans (N16.card_rel (cdK w.N) w.SD).symm).le
  have p : L15.Pair w.M (w.HN ⊓ w.D) (cdK w.N ⊔ w.SD) :=
    ⟨inf_le_right.trans inf_le_left, (sup_le bd (centerRule.inside_le _)).trans inf_le_left,
      sup_le ((kcomm _).trans (centralizer_le inf_le_left))
        (fun _ hz => centralizer_le inf_le_right (mem_B.mp hz).2.2)⟩
  refine (p.opt ?_).swap.bottom
  rw [L15.mass_iso w.iso.some]
  change Nat.card w.HN * Nat.card (cdK w.N) ≤ _
  rw [← L15.size_inf w.HN w.D, mul_assoc, mul_comm (w.D.relIndex w.HN)]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ gain).trans (L15.size_le _ _))

private theorem contains_S (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (hs : 2 ≤ w.s) (full : w.HM ⊔ w.N = ⊤) (bd : cdK w.N ≤ w.D) : w.SD ≤ cdK w.N := by
  by_contra no
  have cm := reverse_cut c hs bd no
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  have sub : commRule.inside w.M ≤ commRule.inside w.N := by
    rw [commRule_eq, commRule_eq]
    have z : ⁅w.D, w.SD⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff.mpr (fun _ hz => (mem_B.mp hz).2.2))
    have d : ⁅w.D, cdK w.M⁆ ≤ ⁅w.N, cdK w.N⁆ :=
      (commutator_mono le_rfl cm).trans
        (comm_join' (commutator_mono inf_le_right le_rfl) (z.le.trans bot_le))
    have a : ⁅w.HM, cdK w.M⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp (kcomm _))
    exact (commutator_mono (L15.gen_M w (CD.topRule.inside_le _) full) le_rfl).trans
      (comm_join (a.le.trans bot_le) d)
  have zero := common_zero w c.minimal commRule (by
    intro G hg
    rw [commRule_eq, commRule_eq, line_comm (line c hb hg)]) (Or.inl sub)
  rw [commRule_eq] at zero
  have incl : w.N ≤ w.HN := fun x hx => strict le_rfl
    (by rw [relIndex_eq_one.mpr le_rfl]; decide) hx
    (commutator_eq_bot_iff_le_centralizer.mp zero hx)
  apply triple_obstruction c hb indep ⊤ (inf_le_right.trans incl)
  intro G hg
  obtain ⟨x, hx, xn⟩ := SetLike.not_le_iff_exists.mp (line c hb hg).out
  exact ⟨x, hx, xn, mem_top _⟩

private def Shared (w : Witness P) (G : Subgroup P) : Prop := w.HM ⊓ G ≤ cdH G

private theorem normalize (c : w.Branch 1 1) (sb : w.SD ≤ cdK w.N) (l : Line w G)
    (hx : x ∈ cdH G) (xn : x ∉ w.N) (ev : x ^ 2 ∈ w.M) :
    ∃ y ∈ cdH G, y ∉ w.N ∧ y ∈ w.M := by
  by_cases xm : x ∈ w.M
  · exact ⟨x, hx, xn, xm⟩
  have us : w.U ≤ w.SD := fun _ hz => mem_B.mpr
    ⟨O4.ud c hz, (mem_B.mp hz).2.1, centralizer_le inf_le_left (mem_B.mp hz).2.2⟩
  have j := (O4.images c).resolve_right (fun j => O4.uOut c j (us.trans sb))
  have i : w.M.relIndex w.HN = 2 := by
    rw [← O4.projN, rel_inf_of_le (CD.topRule.inside_le w.N)] at j
    exact j
  obtain ⟨n, hn, nm⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ w.HN ≤ w.M from fun h => by have := relIndex_eq_one.mpr h; omega)
  have nn := CD.topRule.inside_le w.N hn
  have n2 : n ^ 2 ∈ w.M := by
    simpa [sq] using O4.twoCoset i hn (w.HN.inv_mem hn) nm (mt inv_mem_iff.mp nm)
  refine ⟨x*n, (cdH G).mul_mem hx (l.meet.ge hn).2,
    fun h => xn ((w.N.mul_mem_cancel_right nn).mp h), ?_⟩
  obtain ⟨f, _, ker⟩ := quotient_map w.M w.cyclic.some
  rw [← ker, map_mul]
  exact (by decide : ∀ a b : Four, a ≠ 1 → b ≠ 1 → a ^ 2 = 1 → b ^ 2 = 1 → a*b = 1)
    _ _ (mt (ker _).mp xm) (mt (ker _).mp nm) (by rw [← map_pow]; exact (ker _).mpr ev)
    (by rw [← map_pow]; exact (ker _).mpr n2)

-- An M-lift in the line top has the same action on S as each exterior
-- element of H_M in that direction. Thus the latter fixes at least half of K_N.
private theorem shared_of_lift (c : w.Branch 1 1) (sb : w.SD ≤ cdK w.N)
    (span : cdK w.N ≤ cdK w.M ⊔ w.SD) (cut : w.HM ⊓ w.N ≤ w.HN)
    (l : Line w G) (hy : y ∈ cdH G) (yn : y ∉ w.N) (ym : y ∈ w.M) :
    Shared w G := by
  obtain ⟨v, hv, mv⟩ := marker c
  have vs : v ∈ w.SD := mem_B.mpr
    ⟨c.safe hv, (mem_B.mp hv).2.1, centralizer_le inf_le_right (mem_B.mp hv).2.2⟩
  intro x hx
  by_cases xn : x ∈ w.N
  · exact (l.meet.ge (cut ⟨hx.1, xn⟩)).2
  have d : x*y ∈ w.D := ⟨w.M.mul_mem (CD.topRule.inside_le _ hx.1) ym,
    pair_line l.inter hx.2 (CD.topRule.inside_le G hy) xn yn⟩
  let Z := centralizer ({x} : Set P)
  have fix {a : P} (ha : a ∈ w.SD) (ag : a ∈ cdK G) : a ∈ Z := by
    have xy := mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (mem_B.mp ha).2.2 _ d)
    have ya := mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (kcomm G ag) _ hy)
    exact mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (((centralizer ({a} : Set P)).mul_mem_cancel_right ya).mp xy)).symm
  have idx : Z.relIndex (cdK w.N) = 2 := by
    have : w.SD.Normal := centerRule.inside_normal _
    have nv : v⁻¹ ∉ Z := fun h => mv x xn (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (show v ∈ Z from inv_mem_iff.mp h)).symm)
    refine relIndex_eq_two_iff.mpr ⟨v⁻¹, (cdK w.N).inv_mem (sb vs), ?_⟩
    intro a ha
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_sup_of_normal_right.mp (span ha)
    have kz : k ∈ Z := mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (kcomm w.M hk) _ hx.1).symm
    by_cases sg : s ∈ cdK G
    · have az := Z.mul_mem kz (fix hs sg)
      exact Or.inr ⟨az, fun h => nv ((Z.mul_mem_cancel_left az).mp h)⟩
    have az : k*s*v⁻¹ ∈ Z := by
      rw [mul_assoc]
      exact Z.mul_mem kz (fix (w.SD.mul_mem hs (w.SD.inv_mem vs))
        (toggle l hy yn hv mv (sb hs) sg))
    exact Or.inl ⟨az, fun h => nv ((Z.mul_mem_cancel_left h).mp az)⟩
  apply strict (show Z ⊓ cdK G ≤ cdK G from inf_le_right) _ hx.2
  · exact mem_centralizer_iff.mpr fun _ ha => mem_centralizer_singleton_iff.mp ha.1
  · rw [inf_relIndex_right]
    exact (relIndex_le_of_le_right l.sub (rel_ne_zero _ _)).trans idx.le

private theorem some_shared (c : w.Branch 1 1) (hb : w.b = 2)
    (sb : w.SD ≤ cdK w.N) (span : cdK w.N ≤ cdK w.M ⊔ w.SD)
    (cut : w.HM ⊓ w.N ≤ w.HN) : ∃ G, w.Intermediate G ∧ Shared w G := by
  by_contra! no
  obtain ⟨v, hv, mv⟩ := marker c
  obtain ⟨u, hu, un⟩ := SetLike.not_le_iff_exists.mp (O4.movedU c)
  have ub : u ∈ cdK w.N := sb (mem_B.mpr
    ⟨O4.ud c hu, (mem_B.mp hu).2.1, centralizer_le inf_le_left (mem_B.mp hu).2.2⟩)
  have um : w.M ≤ centralizer ({u} : Set P) := fun _ hm =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (mem_B.mp hu).2.2 _ hm)
  have lift (T : Subgroup P) (ht : w.Intermediate T) :
      ∃ t ∈ T, t ∉ w.N ∧ t ^ 2 ∉ w.M ∧ t ∈ centralizer ({u*v⁻¹} : Set P) := by
    have l := line c hb ht
    obtain ⟨t, ht', tn⟩ := SetLike.not_le_iff_exists.mp l.out
    have odd : t ^ 2 ∉ w.M := by
      intro h
      obtain ⟨y, hy, yn, ym⟩ := normalize c sb l ht' tn h
      exact no T ht (shared_of_lift c sb span cut l hy yn ym)
    have ut : u ∉ cdK T := by
      intro h
      have all := sup_le um (zpowers_le.mpr ((fixes l ht' tn hv mv ub).mpr h))
      rw [O4.generateOdd w odd] at all
      exact un (mem_centralizer_iff.mpr fun _ _ =>
        mem_centralizer_singleton_iff.mp (all (mem_top _)))
    exact ⟨t, CD.topRule.inside_le T ht', tn, odd, mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (kcomm T (toggle l ht' tn hv mv ub ut)) _ ht')⟩
  obtain ⟨G, T, hg, ht, gen⟩ := w.two_lines
  obtain ⟨x, xg, xn, xo, xc⟩ := lift G hg
  obtain ⟨y, yt, yn, yo, yc⟩ := lift T ht
  have ne : G ≠ T := fun e => hg.2.ne (by rwa [← e, sup_idem] at gen)
  have aux {z : P} (zt : z ∈ T) (zn : z ∉ w.N)
      (zc : z ∈ centralizer ({u*v⁻¹} : Set P)) (xm : x*z ∈ w.M) : False := by
    have out : x*z ∉ w.N := by
      intro h
      exact zn (N16.meet_lines w hg ht ne ⟨(G.mul_mem_cancel_left xg).mp (hg.1.le h), zt⟩)
    have cu : Commute (x*z) u := mem_centralizer_singleton_iff.mp (um xm)
    have cb : Commute (x*z) (u*v⁻¹) := mem_centralizer_singleton_iff.mp (mul_mem xc zc)
    apply mv _ out
    apply mem_centralizer_singleton_iff.mpr
    simpa [mul_assoc] using (cb.inv_right.mul_right cu).eq
  obtain ⟨f, _, ker⟩ := quotient_map w.M w.cyclic.some
  rcases (by decide : ∀ a b : Four, a^2 ≠ 1 → b^2 ≠ 1 → a*b = 1 ∨ a*b⁻¹ = 1)
      (f x) (f y) (by rw [← map_pow]; exact mt (ker _).mp xo)
      (by rw [← map_pow]; exact mt (ker _).mp yo) with e | e
  · exact aux yt yn yc ((ker _).mp (by rw [map_mul, e]))
  · exact aux (T.inv_mem yt) (mt inv_mem_iff.mp yn) (inv_mem yc)
      ((ker _).mp (by rw [map_mul, map_inv, e]))

private theorem top_involutions (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (sb : w.SD ≤ cdK w.N) (span : cdK w.N ≤ cdK w.M ⊔ w.SD)
    (cut : w.HM ⊓ w.N ≤ w.HN) (full : w.HM ⊔ w.N = ⊤)
    (hg : w.Intermediate G) (hx : x ∈ cdH G) (pow : x^2 = 1) : x ∈ w.N := by
  by_contra xn
  apply triple_obstruction c hb indep w.HM cut
  intro T ht
  have l := line c hb ht
  have ex : ∃ z ∈ cdH T, z ∉ w.N ∧ z^2 = 1 := by
    by_cases xt : x ∈ cdH T
    · exact ⟨x, xt, xn, pow⟩
    let e := (w.overIso G T hg.1 hg.2 ht.1 ht.2).some
    let a := CD.topRule.obj G
    let b := CD.topRule.obj T
    let iso : cdH G ≃* cdH T :=
      (a.equivMapOfInjective G.subtype G.subtype_injective).symm.trans
        ((e.subgroupMap a).trans ((MulEquiv.subgroupCongr (CD.topRule.transport e)).trans
          (b.equivMapOfInjective T.subtype T.subtype_injective)))
    obtain ⟨z, hz, zg, pz⟩ := transfer_power iso hx xt pow
    exact ⟨z, hz, fun h => zg (((line c hb hg).meet.ge (l.meet.le ⟨h, hz⟩)).2), pz⟩
  obtain ⟨z, hz, zn, pz⟩ := ex
  obtain ⟨y, hy, yn, ym⟩ := normalize c sb l hz zn (by rw [pz]; exact one_mem _)
  have share := shared_of_lift c sb span cut l hy yn ym
  have yt := CD.topRule.inside_le _ hy
  obtain ⟨m, hm, n, hn, rfl⟩ := mem_sup_of_normal_right.mp
    (show y ∈ w.HM ⊔ w.N by rw [full]; exact mem_top _)
  exact ⟨m, share ⟨hm, (T.mul_mem_cancel_right (ht.1.le hn)).mp yt⟩,
    fun h => yn (w.N.mul_mem h hn), hm⟩

private theorem elementary (c : w.Branch 1 1) (hb : w.b = 2)
    (kd : cdK w.M ≤ w.D) (span : cdK w.N ≤ cdK w.M ⊔ w.SD) :
    El (cdK w.M) ∧ El (cdK w.N) := by
  let A := squareOn CD.bottomRule
  have incl : A.inside w.N ≤ A.inside w.M := by
    have : w.SD.Normal := centerRule.inside_normal _
    apply (squareOn_le _).mpr
    intro b hb'
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_sup_of_normal_right.mp (span hb')
    have co : Commute k s := mem_centralizer_iff.mp (mem_B.mp hs).2.2 _ (kd hk)
    rw [co.mul_pow, (mem_B.mp hs).2.1, mul_one]
    exact (squareOn_le CD.bottomRule).mp le_rfl _ hk
  have zero := common_zero w c.minimal A (by
    intro G hg
    have l := line c hb hg
    apply le_antisymm
    · exact (squareOn_le _).mpr fun b h => (squareOn_le CD.bottomRule).mp le_rfl _ (l.sub h)
    have : w.W.Normal := centerRule.inside_normal _
    apply (squareOn_le _).mpr
    intro b h
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_sup_of_normal_right.mp (l.span.ge h)
    have co : Commute k s := mem_centralizer_iff.mp (mem_B.mp hs).2.2 _
      (CD.bottomRule.inside_le w.N (l.sub hk))
    rw [co.mul_pow, (mem_B.mp hs).2.1, mul_one]
    exact (squareOn_le CD.bottomRule).mp le_rfl _ hk) (Or.inr incl)
  have z := (eq_of_le_of_card_ge incl (A.card_inside w.iso.some).le).symm.trans zero
  exact ⟨fun _ ha => mem_bot.mp ((squareOn_le CD.bottomRule).mp z.le _ ha),
    fun _ ha => mem_bot.mp ((squareOn_le CD.bottomRule).mp zero.le _ ha)⟩

-- Localize largest elementary abelian subgroups by comparing (Q ∩ H)K with Q.
private theorem localize [X.Normal] {Q : Subgroup P} (e : El (cdK X)) (h : Best X Q) :
    Q ≤ cdH X := by
  have : (cdK X).Normal := CD.bottomRule.inside_normal _
  let T := cdH X ⊓ Q
  have el : El (T ⊔ cdK X) := by
    intro a ha
    obtain ⟨t, ht, k, hk, rfl⟩ := mem_sup_of_normal_right.mp ha
    have co : Commute t k := mem_centralizer_iff.mp (kcomm _ hk) _ ht.1
    rw [co.mul_pow, e _ hk, h.2.1 _ ht.2, one_mul]
  have size := h.2.2 (T ⊔ cdK X)
    (sup_le (inf_le_right.trans h.1) (CD.bottomRule.inside_le _)) el
  have cost : Nat.card T * Nat.card (cdK X) ≤ Nat.card Q * Nat.card ↥(Q ⊓ cdK X) :=
    (prod_bound T (cdK X)).trans (Nat.mul_le_mul size (card_le_of_le (inf_le_inf_right _
      (show T ≤ Q from inf_le_right))))
  have comm : Q ⊓ cdK X ≤ centralizer (↑(cdH X ⊔ Q) : Set P) :=
    L12.cent_join (inf_le_right.trans (kcomm _)) (fun _ ha =>
      mem_centralizer_iff.mpr fun _ hq => h.2.1.comm hq ha.1)
  apply le_sup_right.trans
  apply ((pair (sup_le (CD.topRule.inside_le X) h.1)
    (show Q ⊓ cdK X ≤ X from inf_le_left.trans h.1) comm).2 ?_).1
  apply Nat.le_of_mul_le_mul_right (c := Nat.card Q) _ Nat.card_pos
  unfold Stationary.val
  rw [mul_right_comm]
  calc
    _ ≤ (Nat.card ↥(cdH X ⊔ Q) * Nat.card T) * Nat.card (cdK X) :=
      Nat.mul_le_mul_right _ (prod_bound (cdH X) Q)
    _ ≤ Nat.card ↥(cdH X ⊔ Q) * (Nat.card Q * Nat.card ↥(Q ⊓ cdK X)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ cost
    _ = _ := by ac_rfl

private theorem descend (c : w.Branch 1 1) (hb : w.b = 2)
    (em : El (cdK w.M)) (en : El (cdK w.N))
    (top : ∀ G, w.Intermediate G → ∀ x ∈ cdH G, x^2 = 1 → x ∈ w.N)
    (shared : ∃ G, w.Intermediate G ∧ Shared w G) : False := by
  have bestG (T : Subgroup P) (ht : w.Intermediate T) (Q : Subgroup P) :
      Best T Q ↔ Best w.N Q := by
    have into {A : Subgroup P} (ha : Best T A) : A ≤ w.N := by
      have : T.Normal := normal_of_index_eq_two (w.index_line ht).2
      have et : El (cdK T) := fun _ h => en _ ((line c hb ht).sub h)
      exact fun _ hx => top _ ht _ (localize et ha hx) (ha.2.1 _ hx)
    constructor
    · intro ha
      exact ⟨into ha, ha.2.1, fun A sub => ha.2.2 _ (sub.trans ht.1.le)⟩
    · intro ha
      obtain ⟨A, hA⟩ := exists_best T
      exact ⟨ha.1.trans ht.1.le, ha.2.1, fun B sub el =>
        (hA.2.2 B sub el).trans (ha.2.2 A (into hA) hA.2.1)⟩
  have bestM {Q : Subgroup P} (h : Best w.M Q) : Best w.N Q := by
    have eq (A : Subgroup P) (ha : Best w.N A) := best_iso w.iso.some h ha
    have sub : Q ≤ w.N := by
      by_cases qn : Q ≤ w.N
      · exact qn
      by_cases full : Q ⊔ w.N = ⊤
      · obtain ⟨T, ht, sh⟩ := shared
        obtain ⟨x, xt, xn⟩ := SetLike.exists_of_lt ht.1
        obtain ⟨a, ha, n, hn, rfl⟩ := mem_sup_of_normal_right.mp
          (show x ∈ Q ⊔ w.N by rw [full]; exact mem_top _)
        have at' := (T.mul_mem_cancel_right (ht.1.le hn)).mp xt
        exact (xn (w.N.mul_mem (top T ht _ (sh ⟨localize em h ha, at'⟩) (h.2.1 _ ha)) hn)).elim
      have ht : w.Intermediate (Q ⊔ w.N) :=
        ⟨⟨le_sup_right, fun e => qn (le_sup_left.trans e)⟩, lt_top_iff_ne_top.mpr full⟩
      obtain ⟨A, hA⟩ := exists_best w.N
      have g := (bestG _ ht A).mpr hA
      have q : Best (Q ⊔ w.N) Q := ⟨le_sup_left, h.2.1, fun B sub el =>
        (g.2.2 B sub el).trans (eq A hA).ge⟩
      exact ((bestG _ ht Q).mp q).1
    obtain ⟨A, hA⟩ := exists_best w.N
    exact ⟨sub, h.2.1, fun B le el => (hA.2.2 _ le el).trans (eq A hA).ge⟩
  have inc : L w.N ≤ L w.M := fun _ hx => memL.mpr fun _ h => memL.mp hx _ (bestM h)
  have nw : w.W ≤ L w.N := fun _ hz => central_L (mem_B.mp hz).1
    (mem_B.mp hz).2.1 fun _ ha _ => mem_centralizer_iff.mp (mem_B.mp hz).2.2 _ ha
  apply descent w c.minimal core core (L w.N)
    (fun h => w.W_nontrivial c.full (eq_bot_iff.mpr (nw.trans h.le)))
  · rw [core_eq]
    exact (eq_of_le_of_card_ge inc (Lcard w.iso.some).le).symm
  · exact core_eq _
  · intro G hg
    rw [core_eq]
    ext a
    simp only [memL, bestG G hg]

end O6Plane

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §§3–4: exterior involutions on the plane. -/
theorem leaf_O6_plane_large (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.plane w ∧ 2 ≤ w.s) : False := by
  obtain ⟨full, cut, kd, span⟩ := O6Plane.plane_data c h
  have bd := span.trans (sup_le kd (centerRule.inside_le _))
  have sb := O6Plane.contains_S c hb indep h.2 full bd
  obtain ⟨em, en⟩ := O6Plane.elementary c hb kd span
  exact O6Plane.descend c hb em en
    (fun _ hg _ hx => O6Plane.top_involutions c hb indep sb span cut full hg hx)
    (O6Plane.some_shared c hb sb span cut)

namespace O6

open Subgroup

private theorem map_involutions {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (A : Subgroup G) :
    (closure {x : G | x ∈ A ∧ x ^ 2 = 1}).map f =
      closure {y : H | y ∈ A.map f ∧ y ^ 2 = 1} := by
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rw [← map_pow, h2, map_one]⟩
  · rintro ⟨⟨x, hx, rfl⟩, h2⟩
    exact ⟨x, ⟨hx, hf (by rw [map_pow, map_one]; exact h2)⟩, rfl⟩

private def topInvolutions : Rule where
  obj G _ _ := closure {x : G | x ∈ CD.topRule.obj G ∧ x ^ 2 = 1}
  transport := by
    intro G H _ _ _ _ e
    rw [map_involutions _ e.injective, CD.topRule.transport e]

private theorem topInvolutions_eq (X : Subgroup P) :
    topInvolutions.inside X = closure {x : P | x ∈ cdH X ∧ x ^ 2 = 1} :=
  map_involutions X.subtype X.subtype_injective (CD.topRule.obj X)

private theorem topInvolutions_le {X Y : Subgroup P}
    (h : ∀ x ∈ cdH X, x ^ 2 = 1 → x ∈ cdH Y) :
    topInvolutions.inside X ≤ topInvolutions.inside Y := by
  rw [topInvolutions_eq, topInvolutions_eq]
  exact closure_mono fun x hx => ⟨h x hx.1 hx.2, hx.2⟩

end O6

open Subgroup O6 in
/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §5: mixed or both odd, any s. -/
theorem leaf_O6_line_odd (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.line w ∧ O6.oddLift w) : False := by
  obtain ⟨⟨hm, _, hn⟩, G, hg, x, hx, out, odd⟩ := h
  have idx : w.HN.relIndex (cdH G) = 2 := by
    have hi : w.HN.relIndex (cdH G) ≤ 2 :=
      (w.le_lineMax (fun X => w.HN.relIndex (cdH X)) hg).trans hb.le
    have ne : w.HN.relIndex (cdH G) ≠ 1 := fun e => out (relIndex_eq_one.mp e hx)
    have nz := rel_ne_zero w.HN (cdH G)
    omega
  -- The odd coset has no involutions: multiplying by one would give an odd element of H_N.
  have sub : topInvolutions.inside G ≤ topInvolutions.inside w.N := by
    apply topInvolutions_le
    intro y hy hy2
    by_contra ny
    have z := MixedTwo.two_cosets idx hx out hy ny
    have sq : (x * y) ^ 2 ∈ w.M := by
      by_cases d : x * y ∈ w.D
      · exact w.M.pow_mem d.1 2
      rw [pow_two]
      exact (MixedTwo.two_cosets ((O4.projN w).trans hn) z d z d).1
    obtain ⟨f, _, ker⟩ := quotient_map w.M w.cyclic.some
    have e := (ker _).mpr sq
    rw [map_pow, map_mul, mul_pow, ← map_pow f y, hy2, map_one, mul_one, ← map_pow] at e
    exact odd ((ker _).mp e)
  have all (X : Subgroup P) (hX : w.Intermediate X) :
      topInvolutions.inside X = topInvolutions.inside w.N := by
    have incl : w.HN ≤ cdH X :=
      (Stationary.line_eq w c.toSafe c.rank.1.ge hX).2.1.ge.trans inf_le_right
    exact (eq_of_le_of_card_ge (topInvolutions_le fun _ hx _ => incl hx)
      ((topInvolutions.card_inside (w.overIso X G hX.1 hX.2 hg.1 hg.2).some).le.trans
        (card_le_of_le sub))).symm
  -- The optimal pair of M lies in the line through H_M, at full weight there.
  have lineM : w.Intermediate (w.HM ⊔ w.N) := by
    rcases w.imageM_cases c.moving with h | h
    · exact h
    rw [relIndex_sup_right, O4.idx4 h (CD.topRule.inside_le w.M)] at hm
    contradiction
  have incl : w.HM ≤ cdH (w.HM ⊔ w.N) := by
    have mass := (Stationary.line_eq w c.toSafe c.rank.1.ge lineM).1.trans (O4.mIso w).symm
    exact ((Stationary.pair le_sup_left ((Stationary.val_pair w.M).trans le_sup_left)
      (Stationary.kcomm w.M)).2 mass.le).1
  have eqM : topInvolutions.inside w.M = topInvolutions.inside w.N :=
    eq_of_le_of_card_ge ((topInvolutions_le fun _ hx _ => incl hx).trans (all _ lineM).le)
      (topInvolutions.card_inside w.iso.some).ge
  refine descent w c.minimal topInvolutions topInvolutions _ ?_ eqM rfl all
  have wn : w.W ≤ w.HN := (Stationary.centerK _).trans (Stationary.val_pair _)
  have le : w.W ≤ topInvolutions.inside w.N := by
    rw [topInvolutions_eq]
    exact fun x hx => subset_closure ⟨wn hx, (mem_B.mp hx).2.1⟩
  exact fun e => w.W_nontrivial c.full (bot_unique (le.trans e.le))

namespace O6.EvenLarge

open Subgroup

variable {w : Witness P}

-- Cutting the N-top down to D allows us to adjoin SD to its partner.
private theorem cost (j : w.imageN = 2) : (cdK w.N).relIndex w.SD ≤ 2 := by
  have p := (Stationary.pair (X := w.N) (A := w.HN ⊓ w.D) (B := cdK w.N ⊔ w.SD)
    (inf_le_left.trans (CD.topRule.inside_le _))
    (sup_le (CD.bottomRule.inside_le _) ((centerRule.inside_le w.D).trans inf_le_right))
    (sup_le ((Stationary.kcomm _).trans (centralizer_le inf_le_left))
      (fun _ hz => centralizer_le inf_le_right (mem_B.mp hz).2.2))).1
  unfold Stationary.val at p
  rw [← L15.size_inf w.HN w.D, O4.projN w, j, mul_assoc] at p
  have b := Nat.le_of_mul_le_mul_left p Nat.card_pos
  rw [mul_comm 2] at b
  exact Nat.le_of_mul_le_mul_left ((L15.size_le _ _).trans b) Nat.card_pos

private theorem exterior (c : w.Branch 1 1) (hb : w.b = 2)
    {G : Subgroup P} (hg : w.Intermediate G) : ¬ cdH G ≤ w.N := by
  intro sub
  have eq := (Stationary.line_eq w c.toSafe c.rank.1.ge hg).2.1
  rw [inf_eq_right.mpr sub] at eq
  have b : w.b ≤ 1 := by
    apply w.lineMax_le
    intro T ht
    have inc : w.HN ≤ cdH T :=
      (Stationary.line_eq w c.toSafe c.rank.1.ge ht).2.1.ge.trans inf_le_right
    have e := CD.topRule.card_inside (w.overIso T G ht.1 ht.2 hg.1 hg.2).some
    have same : w.HN = cdH T := eq_of_le_of_card_ge inc (by rw [← eq]; exact e.le)
    exact (relIndex_eq_one.mpr same.ge).le
  omega

private theorem span (c : w.Branch 1 1) (hb : w.b = 2) (ev : O6.bothEven w)
    {G : Subgroup P} (hg : w.Intermediate G) : w.M ⊓ G ≤ w.D ⊔ cdH G := by
  have j := (O4.projN w).trans ev.1.2.2
  obtain ⟨v,hv,vo⟩ := SetLike.not_le_iff_exists.mp (mt relIndex_eq_one.mpr
    (show w.D.relIndex w.HN ≠ 1 by omega))
  have vn := CD.topRule.inside_le w.N hv
  have vm : v ∉ w.M := fun h => vo ⟨h,vn⟩
  have vs : v ^ 2 ∈ w.M := by
    have k := O4.twoCoset j hv (w.HN.inv_mem hv) vo (mt inv_mem_iff.mp vo)
    rw [inv_inv, ← sq] at k
    exact k.1
  obtain ⟨y,hy,yo⟩ := SetLike.not_le_iff_exists.mp (exterior c hb hg)
  have ye : y ^ 2 ∈ w.M := by
    by_contra odd
    exact ev.2 ⟨G,hg,y,hy,fun h => yo (CD.topRule.inside_le _ h),odd⟩
  have inc : w.HN ≤ cdH G :=
    (Stationary.line_eq w c.toSafe c.rank.1.ge hg).2.1.ge.trans inf_le_right
  intro m hm
  by_cases mn : m ∈ w.N
  · exact mem_sup_left ⟨hm.1,mn⟩
  have n := O4.twoCoset (w.index_line hg).1 hm.2 (CD.topRule.inside_le G hy) mn yo
  have e : (m * y⁻¹) ^ 2 ∈ w.M := by
    obtain ⟨f,_,kf⟩ := quotient_map w.M w.cyclic.some
    apply (kf _).mp
    rw [map_pow, map_mul, (kf _).mpr hm.1, one_mul, map_inv, inv_pow, ← map_pow,
      (kf _).mpr ye, inv_one]
  have t : m * y⁻¹ ∈ w.D ⊔ cdH G := by
    rcases O4Two.even_split vn vm vs n e with h | h
    · exact mem_sup_left h
    · simpa using (w.D ⊔ cdH G).mul_mem (mem_sup_left h) (mem_sup_right (inc hv))
  simpa using (w.D ⊔ cdH G).mul_mem t (mem_sup_right hy)

omit [Finite P] in
private theorem cover {X A T : Subgroup P} (h : ∀ x ∈ X, x ∈ A ∨ x ∈ T) :
    X ≤ A ∨ X ≤ T := by
  by_cases ha : X ≤ A
  · exact Or.inl ha
  obtain ⟨a,xa,na⟩ := SetLike.not_le_iff_exists.mp ha
  refine Or.inr fun x hx => ?_
  by_cases xt : x ∈ T
  · exact xt
  rcases h _ (X.mul_mem xa hx) with p | p
  · exact (na ((A.mul_mem_cancel_right ((h x hx).resolve_right xt)).mp p)).elim
  · exact (T.mul_mem_cancel_left ((h a xa).resolve_left na)).mp p

-- Each line centralizes one of x and x*z⁻¹. Their centralizers cover M,
-- so one of the two elements is already in U.
private theorem cut (c : w.Branch 1 1) (hb : w.b = 2) (ev : O6.bothEven w) :
    cdK w.N ⊓ w.SD ≤ w.U ⊔ w.W := by
  have rank := (O4Two.zrank c).2.2.2
  obtain ⟨z,hz,zo⟩ := SetLike.not_le_iff_exists.mp (mt relIndex_eq_one.mpr
    (show w.R.relIndex w.W ≠ 1 by omega))
  have zs : z ∈ w.SD := mem_B.mpr ⟨c.safe hz,(mem_B.mp hz).2.1,
    centralizer_le inf_le_right (mem_B.mp hz).2.2⟩
  intro x hx
  have xs := w.SD.mul_mem hx.2 (w.SD.inv_mem zs)
  have both : w.M ≤ centralizer ({x} : Set P) ∨ w.M ≤ centralizer ({x*z⁻¹} : Set P) := by
    apply cover
    intro m hm
    obtain ⟨G,hg,mg⟩ := w.covered m
    have fix {a : P} (sa : a ∈ w.SD) (ka : a ∈ cdK G) :
        m ∈ centralizer ({a} : Set P) := by
      apply (show w.D ⊔ cdH G ≤ centralizer ({a} : Set P) from sup_le
        (fun _ hd => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (mem_B.mp sa).2.2 _ hd))
        (fun _ ht => mem_centralizer_singleton_iff.mpr
          (mem_centralizer_iff.mp (Stationary.kcomm _ ka) _ ht)))
      exact span c hb ev hg ⟨hm,mg⟩
    have rk : w.R ≤ cdK G := fun _ hr => Stationary.centerK G (mem_B.mpr
      ⟨hg.1.le (centerRule.inside_le _ ((O4Two.zrank c).2.2.1 hr)),
        (mem_B.mp hr).2.1,centralizer_le le_top (mem_B.mp hr).2.2⟩)
    have : w.W.Normal := centerRule.inside_normal _
    obtain ⟨b,bb,u,hu,eq⟩ := mem_sup_of_normal_right.mp
      ((Stationary.line_eq w c.toSafe c.rank.1.ge hg).2.2.2.ge hx.1)
    by_cases r : u ∈ w.R
    · exact Or.inl (fix hx.2 (eq ▸ (cdK G).mul_mem bb (rk r)))
    · apply Or.inr
      apply fix xs
      rw [← eq, mul_assoc]
      exact (cdK G).mul_mem bb (rk (O4.twoCoset rank hu hz r zo))
  have into {a : P} (sa : a ∈ w.SD) (ma : w.M ≤ centralizer ({a} : Set P)) :
      a ∈ w.U := mem_B.mpr ⟨(mem_B.mp sa).1.1,(mem_B.mp sa).2.1,
        mem_centralizer_iff.mpr fun _ hm => mem_centralizer_singleton_iff.mp (ma hm)⟩
  rcases both with h | h
  · exact mem_sup_left (into hx.2 h)
  · simpa using (w.U ⊔ w.W).mul_mem (mem_sup_left (into xs h)) (mem_sup_right hz)

end O6.EvenLarge

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §6: the both-even case forces s ≤ 2. -/
theorem leaf_O6_line_evenEven_large (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.bothEven w ∧ 3 ≤ w.s) : False := by
  have : w.U.Normal := centerRule.inside_normal _
  have rank := O4Two.zrank c
  have i : w.U.relIndex (w.U ⊔ w.W) ≤ 2 := by
    rw [Subgroup.relIndex_sup_left]
    exact (Subgroup.relIndex_le_of_le_left rank.1 (rel_ne_zero _ w.W)).trans rank.2.2.2.le
  let T := cdK w.N ⊓ w.SD
  have a : w.U.relIndex T ≤ 2 :=
    (Subgroup.relIndex_le_of_le_right (O6.EvenLarge.cut c hb h.1) (rel_ne_zero _ _)).trans i
  have b : T.relIndex w.SD ≤ 2 := by
    rw [show T = cdK w.N ⊓ w.SD from rfl, Subgroup.inf_relIndex_right]
    exact O6.EvenLarge.cost h.1.1.2.2
  have bound : w.U.relIndex w.SD ≤ 2 * 2 := by
    refine (Subgroup.relIndex_le_of_le_left
      (show w.U ⊓ T ≤ w.U from inf_le_left) (rel_ne_zero _ w.SD)).trans ?_
    rw [← Subgroup.relIndex_mul_relIndex _ T _ inf_le_right inf_le_right,
      Subgroup.inf_relIndex_right]
    exact Nat.mul_le_mul a b
  exact (by decide : ¬ 3 ≤ Nat.log 2 (2 * 2)) (h.2.trans (Nat.log_mono_right bound))

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §7: transport of special planes. -/
theorem leaf_O6_line_evenEven_s2 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.bothEven w ∧ w.s = 2) : False := by
  sorry

namespace O6Small

open Subgroup Stationary Escape
open scoped commutatorElement
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {w : Witness P} {G H X Y A Q : Subgroup P} {x y : P}

private abbrev gen (w : Witness P) := w.HM ⊔ w.N
private abbrev E (w : Witness P) := cdK w.D
private abbrev T (w : Witness P) := ⁅w.N, cdK w.N⁆

private structure Data (w : Witness P) : Prop where
  c : w.Branch 1 1
  independent : w.Independent
  even : ¬ O6.oddLift w
  small : w.HD.relIndex w.D = 2
  g : w.Intermediate (gen w)
  m : w.HM ≤ cdH (gen w)
  ls : ∀ G, w.Intermediate G → Line w G
  hdM : w.HD ≤ w.HM
  hdN : w.HD ≤ w.HN
  hm : w.HM ⊓ w.N ≤ w.HD
  hn : w.HN ⊓ w.M ≤ w.HD
  iM : w.HD.relIndex w.HM = 2
  iN : w.HD.relIndex w.HN = 2
  cm : cdK w.M ≤ E w
  bn : cdK w.N ≤ E w
  ic : (cdK w.M).relIndex (E w) = 2
  ib : (cdK w.N).relIndex (E w) = 2
  span : cdK w.M ⊔ w.W = E w

private theorem setup (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)
    (h : O6.bothEven w) (small : w.HD.relIndex w.D = 2) : Data w := by
  have hm := (L15.biggest w.M)
  have hn := (L15.biggest w.N)
  have hd := (L15.biggest w.D)
  have hr := c.rank.1.ge
  have im := h.1.1
  rw [relIndex_sup_right] at im
  have g : w.Intermediate (gen w) := by
    rcases w.imageM_cases c.moving with a|a
    · exact a
    · exact absurd ((O4.idx4 a hm.left).symm.trans im) (by decide)
  have m : w.HM ≤ cdH (gen w) := by
    have p := pair (show w.HM ≤ gen w from le_sup_left)
      ((val_pair _).trans (show w.HM ≤ gen w from le_sup_left)) (kcomm w.M)
    exact (p.2 ((line_eq w c.toSafe hr g).1.trans (O4.mIso w).symm).le).1
  have ls (G) (hg : w.Intermediate G) : Line w G := by
    obtain ⟨eq,he,kl,span⟩ := line_eq w c.toSafe hr hg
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
      intro l
      have eqg := le_antisymm (show cdH G ≤ w.HN from (le_inf l le_rfl).trans he.le)
        (he.ge.trans inf_le_right)
      have l' := (line_eq w c.toSafe hr g).2.1.ge.trans inf_le_right
      have e := CD.topRule.card_inside (w.overIso _ _ hg.1 hg.2 g.1 g.2).some
      change Nat.card (cdH G) = Nat.card (cdH (gen w)) at e
      rw [eqg] at e
      exact c.moving (le_inf hm.left (m.trans ((eq_of_le_of_card_ge l' e.ge).ge.trans hn.left)))
    exact ⟨hg, he, kl, span, bound, out, line_gen w hg (CD.topRule.inside_le G) out⟩
  have miss : ¬ w.W ≤ cdK w.M := fun l => O4.movedW c
    (show ¬ w.HM ≤ w.N from fun a => c.moving (le_inf hm.left a)) (l.trans hm.comm)
  have me : L15.mass w.M = L15.mass w.D := by
    have cut := O4.cdCut (O4.best w.M).toPair c.safe
      (show w.W ≤ centralizer (w.D : Set P) from fun _ hz =>
        centralizer_le (show w.D ≤ w.N from inf_le_right) (mem_B.mp hz).2.2)
    have step (A : Subgroup P) (le : A ≤ w.HM) (mv : ¬ w.W ≤ A) :
        Nat.card A ≤ Nat.card ((A ⊓ w.D) ⊔ w.W : Subgroup P) := by
      rw [← L10.card_cut w.D A, mul_comm]
      exact (Nat.mul_le_mul_right _ ((relIndex_le_of_le_right le
        (rel_ne_zero _ _)).trans im.le)).trans (O4.twice fun l => mv (l.trans inf_le_left))
    apply le_antisymm _ (L15.mass_mono inf_le_left)
    by_cases sub : cdK w.M ≤ w.D
    · have le := card_le_of_le (show w.HM ⊓ w.D ≤ (w.HM ⊓ w.D) ⊔ w.W from le_sup_left)
      have gain := O4.twice (show ¬ w.W ≤ cdK w.M ⊓ w.D from fun l => miss (l.trans inf_le_left))
      rw [inf_eq_left.mpr sub] at gain cut
      unfold L15.mass
      rw [← L10.card_cut w.D (cdH w.M), im, mul_assoc]
      exact (Nat.mul_le_mul le gain).trans (O4.bound _ cut)
    · have bad : ¬ w.W ≤ w.HM := fun l => O4.movedW c
        (show ¬ cdK w.M ≤ w.N from fun a => sub (le_inf hm.right a)) (l.trans hm.swap.comm)
      exact (Nat.mul_le_mul (step _ le_rfl bad) (step _ (val_pair _) miss)).trans (O4.bound _ cut)
  have ne := (L15.mass_iso w.iso.some).symm.trans me
  have dm := hd.extend (show w.D ≤ w.M from inf_le_left) me.symm
  have dn := hd.extend (show w.D ≤ w.N from inf_le_right) ne.symm
  have mi : w.HD.relIndex w.HM = 2 := h.1.2.1
  have ni : w.HD.relIndex w.HN = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.HD))
    rw [card_idx dn.top, ← mi, card_idx dm.top]
    exact (CD.topRule.card_inside w.iso.some).symm
  have eqm : w.HM ⊓ w.D ≤ w.HD := by
    refine (eq_of_le_of_card_ge (le_inf dm.top hd.left) ?_).ge
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [← im, L10.card_cut, im, ← mi, card_idx dm.top]
  have eqn : w.HN ⊓ w.D ≤ w.HD := by
    have i := (O4.projN w).trans h.1.2.2
    refine (eq_of_le_of_card_ge (le_inf dn.top hd.left) ?_).ge
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [← i, L10.card_cut, i, ← ni, card_idx dn.top]
  have ic : (cdK w.M).relIndex (E w) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := cdK w.M))
    rw [card_idx dm.swap.bottom, mul_comm]
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.HD))
    rw [← mul_assoc, ← mi, card_idx dm.top]
    exact me.symm
  have ib : (cdK w.N).relIndex (E w) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := cdK w.N))
    rw [card_idx dn.swap.bottom, ← CD.bottomRule.card_inside w.iso.some, ← ic, card_idx dm.swap.bottom]
  have we : w.W ≤ E w := (centerK _).trans dn.swap.bottom
  refine ⟨c,indep,h.2,small,g,m,ls,dm.top,dn.top,
    fun _ a => eqm ⟨a.1,hm.left a.1,a.2⟩, fun _ a => eqn ⟨a.1,a.2,hn.left a.1⟩,
    mi,ni,dm.swap.bottom,dn.swap.bottom,ic,ib,?_⟩
  exact eq_of_le_of_card_ge (sup_le dm.swap.bottom we) (by
    rw [← card_idx dm.swap.bottom, ic, mul_comm]
    exact O4.twice miss)

variable (d : Data w)
include d

private theorem elementary : El (E w) := by
  let S := squareOn CD.bottomRule
  have : w.W.Normal := centerRule.inside_normal _
  have cut {X Y : Subgroup P} (l : cdK X ≤ cdK Y ⊔ w.W) (a : cdK Y ≤ E w) :
      S.inside X ≤ S.inside Y := by
    apply (squareOn_le _).mpr
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp (l hz)
    have e : Commute x y := mem_centralizer_iff.mp (mem_B.mp hy).2.2 x
      (show x ∈ w.D from CD.bottomRule.inside_le _ (a hx)).2
    rw [e.mul_pow, (mem_B.mp hy).2.1, mul_one]
    exact (squareOn_le CD.bottomRule).mp le_rfl _ hx
  have zero : S.inside w.N = ⊥ := by
    apply common_zero w d.c.minimal S _ (Or.inr (cut (d.bn.trans d.span.ge) d.cm))
    intro G hg
    have l := d.ls G hg
    exact le_antisymm ((squareOn_le _).mpr fun _ h =>
      (squareOn_le CD.bottomRule).mp le_rfl _ (l.sub h)) (cut l.span.ge (l.sub.trans d.bn))
  have zm : S.inside w.M = ⊥ :=
    (eq_of_le_of_card_ge (cut (d.bn.trans d.span.ge) d.cm) (S.card_inside w.iso.some).le).symm.trans zero
  exact fun _ hz => mem_bot.mp ((squareOn_le CD.bottomRule).mp
    ((cut d.span.ge d.cm).trans zm.le) _ hz)

omit d in
private theorem replacement [A.Normal] (q : El Q) (a : El A) (ay : A ≤ Y)
    (cent : A ≤ centralizer (Y : Set P)) :
    El ((Q ⊓ Y) ⊔ A) ∧
    Nat.card ↥(Q ⊓ Y) * Nat.card A ≤
      Nat.card ↥((Q ⊓ Y) ⊔ A) * Nat.card ↥(Q ⊓ A) := by
  have ea : El ((Q ⊓ Y) ⊔ A) := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_right.mp hx
    have co : Commute u v := mem_centralizer_iff.mp (cent hv) u hu.2
    rw [co.mul_pow,q _ hu.1,a _ hv,one_mul]
  refine ⟨ea, ?_⟩
  simpa only [inf_assoc, inf_eq_right.mpr ay] using L10.card_join (Q ⊓ Y) A

omit d in
private theorem locate [X.Normal] (b : Best X Q) (a : El (cdK X)) : Q ≤ cdH X := by
  have : (cdK X).Normal := CD.bottomRule.inside_normal _
  have k := val_pair X
  have h := CD.topRule.inside_le X
  obtain ⟨ea, sz⟩ := replacement b.2.1 a k (kcomm X)
  have small := b.2.2 _ (sup_le (inf_le_left.trans b.1) (CD.bottomRule.inside_le _)) ea
  have p := pair (sup_le b.1 h) (inf_le_left.trans b.1)
    (show Q ⊓ cdK X ≤ centralizer ((Q ⊔ cdH X : Subgroup P) : Set P) from
      L12.cent_join (fun _ hx => mem_centralizer_iff.mpr fun _ hy => b.2.1.comm hy hx.1)
        (inf_le_right.trans (kcomm X)))
  refine le_sup_left.trans (p.2 ?_).1
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥(Q ⊓ cdH X)))
  unfold Stationary.val
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_right _ small))).trans ?_
  rw [← mul_assoc, mul_comm (Nat.card (cdH X)), ← mul_assoc, mul_comm (Nat.card ↥(Q ⊓ cdH X))]
  exact Nat.mul_le_mul_right _ (L10.card_join _ _)

private theorem bestLine (hg : w.Intermediate G) (b : Best w.N Q) : Best G Q := by
  have : w.W.Normal := centerRule.inside_normal _
  refine ⟨b.1.trans hg.1.le,b.2.1,?_⟩
  intro A ag ae
  by_cases n : A ≤ w.N
  · exact b.2.2 _ n ae
  have miss : ¬ w.W ≤ A := fun l => O4.movedW d.c n
    (fun _ h => mem_centralizer_iff.mpr fun _ k => ae.comm k (l h))
  have le := O4.twice (show ¬ w.W ≤ A ⊓ w.N from fun l => miss (l.trans inf_le_left))
  have cut := (replacement ae (show El w.W from fun _ hz => (mem_B.mp hz).2.1)
    (centerRule.inside_le _) (fun _ hz => (mem_B.mp hz).2.2)).1
  rw [← L10.card_cut w.N A, mul_comm]
  exact (Nat.mul_le_mul_right _ ((relIndex_le_of_le_right ag (rel_ne_zero _ _)).trans
    (w.index_line hg).1.le)).trans (le.trans
      (b.2.2 _ (sup_le inf_le_right (centerRule.inside_le _)) cut))

private theorem exterior (hg : w.Intermediate G) : ∃ Q, Best G Q ∧ ¬ Q ≤ w.N := by
  obtain ⟨Z,b⟩ := exists_best w.N
  have gl (H) (hh : w.Intermediate H) : L H ≤ L w.N :=
    fun _ hx => memL.mpr fun _ a => memL.mp hx _ (bestLine d hh a)
  by_contra! allN
  have eq : L G = L w.N := le_antisymm (gl G hg)
    (fun _ hx => memL.mpr fun A a => memL.mp hx A
      ⟨allN A a,a.2.1,fun _ s e => a.2.2 _ (s.trans hg.1.le) e⟩)
  have same (H) (hh : w.Intermediate H) : L H = L w.N :=
    eq_of_le_of_card_ge (gl H hh) (by
      rw [← eq]; exact (Lcard (w.overIso _ _ hg.1 hg.2 hh.1 hh.2).some).le)
  have inc : L w.N ≤ L w.M := by
    intro x hx
    apply memL.mpr
    intro A a
    have h := locate a (fun _ k => elementary d _ (d.cm k))
    rw [← same _ d.g] at hx
    exact memL.mp hx A ⟨h.trans le_sup_left,a.2.1,fun C l e =>
      (bestLine d d.g b).2.2 C l e |>.trans (best_iso w.iso.some a b).ge⟩
  have z := common_zero w d.c.minimal core
    (fun _ hh => by rw [core_eq, core_eq, same _ hh]) (Or.inr (by rw [core_eq,core_eq]; exact inc))
  rw [core_eq] at z
  apply w.W_nontrivial d.c.full
  refine eq_bot_iff.mpr (le_trans ?_ z.le)
  exact fun _ h => central_L (mem_B.mp h).1 (mem_B.mp h).2.1
    (fun _ k _ => mem_centralizer_iff.mp (mem_B.mp h).2.2 _ k)

private theorem topIdx (hg : w.Intermediate G) : w.HN.relIndex (cdH G) = 2 := by
  have l := d.ls G hg
  rw [← l.meet, inf_relIndex_right, ← relIndex_sup_right, l.gen, (w.index_line hg).1]

private theorem botIdx (hg : w.Intermediate G) : (cdK G).relIndex (cdK w.N) = 2 := by
  have l := d.ls G hg
  have nz := rel_ne_zero (cdK G) (cdK w.N)
  have ne : (cdK G).relIndex (cdK w.N) ≠ 1 := fun h => l.out
    (Stationary.fixed_only w d.c.toSafe d.c.rank.1.ge hg (CD.topRule.inside_le _)
      ((centerK w.N).trans ((relIndex_eq_one.mp h).trans (kcomm _))))
  have := l.index
  omega

private theorem botMiss (hg : w.Intermediate G) (hh : w.Intermediate H) (ne : G ≠ H) :
    ¬ cdK G ≤ cdK H := fun l => d.independent G H hg hh ne
      (eq_of_le_of_card_ge l (CD.bottomRule.card_inside (w.overIso _ _ hg.1 hg.2 hh.1 hh.2).some).ge)

private theorem detects (hg : w.Intermediate G) (hx : x ∈ cdH G) (out : x ∉ w.N)
    {A : Subgroup P} (a : A ≤ cdK w.N) (fix : x ∈ centralizer (A : Set P)) :
    A ≤ cdK G := by
  apply intoK ((a.trans (CD.bottomRule.inside_le _)).trans hg.1.le)
  apply le_centralizer_iff.mpr
  intro y hy
  by_cases n : y ∈ w.N
  · exact le_centralizer_iff.mp (a.trans (kcomm _)) ((d.ls _ hg).meet.le ⟨n,hy⟩)
  have e := O4.twoCoset (w.index_line hg).1 (CD.topRule.inside_le G hy)
    (CD.topRule.inside_le G hx) n out
  have k := (d.ls _ hg).meet.le ⟨e,(cdH G).mul_mem hy ((cdH G).inv_mem hx)⟩
  simpa using (centralizer (A : Set P)).mul_mem (le_centralizer_iff.mp (a.trans (kcomm _)) k) fix

private theorem missW : ∃ z ∈ w.W, ∀ G, w.Intermediate G → z ∉ cdK G := by
  have hr := d.c.rank.1
  obtain ⟨n,idx⟩ := O4.powIdx w w.R w.W
  rw [Witness.r,idx,Nat.log_pow (by decide : 1 < 2)] at hr
  rw [hr,pow_one] at idx
  obtain ⟨z,hz,nz⟩ := SetLike.not_le_iff_exists.mp
    (show ¬ w.W ≤ w.R from fun l => by have := relIndex_eq_one.mpr l; omega)
  refine ⟨z,hz,fun G hg k => ?_⟩
  have l := d.ls G hg
  apply l.out
  apply Stationary.fixed_only w d.c.toSafe d.c.rank.1.ge hg (CD.topRule.inside_le _)
  intro a ha
  have r : w.R ≤ centralizer (cdH G : Set P) :=
    fun _ e => centralizer_le le_top (mem_B.mp e).2.2
  by_cases H : a ∈ w.R
  · exact r H
  simpa using mul_mem (r (O4.twoCoset idx ha hz H nz)) (kcomm _ k)

-- Three distinct index-two kernels missing the same vector are independent.
private theorem separated (hg : w.Intermediate G) (hh : w.Intermediate H)
    (ng : G ≠ gen w) (nh : H ≠ gen w) (ne : G ≠ H) :
    ¬ cdK G ⊓ cdK H ≤ cdK (gen w) := by
  intro l
  obtain ⟨z,zw,out⟩ := missW d
  have zb := centerK _ zw
  have b {L J} (hl : w.Intermediate L) (hj : w.Intermediate J)
      (u : L ≠ J) (v : L ≠ gen w) (sub : cdK L ⊓ cdK J ≤ cdK (gen w)) :
      ∃ x ∈ cdK L, x ∉ cdK J ∧ x ∉ cdK (gen w) := by
    obtain ⟨a,ha,na⟩ := SetLike.not_le_iff_exists.mp (botMiss d hl hj u)
    refine ⟨a,ha,na,fun k => botMiss d hl d.g v ?_⟩
    intro t ht
    by_cases n : t ∈ cdK J
    · exact sub ⟨ht,n⟩
    have p := (d.ls _ hl).sub
    have e := sub ⟨(cdK L).mul_mem ht ((cdK L).inv_mem ha),
      O4.twoCoset (botIdx d hj) (p ht) (p ha) n na⟩
    simpa using mul_mem e k
  obtain ⟨x,hx,nx,ox⟩ := b hg hh ne ng l
  obtain ⟨y,hy,ny,oy⟩ := b hh hg ne.symm nh (by rwa [inf_comm])
  have xb := (d.ls _ hg).sub hx
  have yb := (d.ls _ hh).sub hy
  have u := O4.twoCoset (botIdx d hg) zb yb (out _ hg) ny
  have v := O4.twoCoset (botIdx d hh) zb xb (out _ hh) nx
  have e := (elementary d).comm ((E w).inv_mem (d.bn yb)) ((E w).inv_mem (d.bn xb))
  have p := l ⟨(cdK G).mul_mem u ((cdK G).inv_mem hx), by
    rw [mul_assoc,e,← mul_assoc]
    exact (cdK H).mul_mem v ((cdK H).inv_mem hy)⟩
  have r := O4.twoCoset (botIdx d d.g) zb yb (out _ d.g) oy
  exact ox (inv_mem_iff.mp (((cdK _).mul_mem_cancel_left r).mp p))

private theorem directions : ∃ G H, w.Intermediate G ∧ w.Intermediate H ∧
    G ≠ gen w ∧ H ≠ gen w ∧ G ≠ H := by
  obtain ⟨x,_,nx⟩ := SetLike.exists_of_lt d.g.2
  obtain ⟨y,hy,ny⟩ := SetLike.exists_of_lt d.g.1
  obtain ⟨G,hg,hx⟩ := w.covered x
  obtain ⟨H,hh,hxy⟩ := w.covered (x*y)
  have ng : G ≠ gen w := fun e => nx (e.le hx)
  refine ⟨G,H,hg,hh,ng,fun e => nx (((gen w).mul_mem_cancel_right hy).mp (e.le hxy)),?_⟩
  exact fun e => ny (N16.meet_lines w hg d.g ng ⟨(G.mul_mem_cancel_left hx).mp (e.ge hxy),hy⟩)

private theorem avoid (hg : w.Intermediate G) (ng : G ≠ gen w)
    (hx : x ∈ cdH G) (nx : x ∉ w.N) : x ∉ gen w :=
  fun k => nx (N16.meet_lines w hg d.g ng ⟨CD.topRule.inside_le _ hx,k⟩)

private theorem cross (hg : w.Intermediate G) (hh : w.Intermediate H)
    (ng : G ≠ gen w) (nh : H ≠ gen w) (ne : G ≠ H)
    (hx : x ∈ cdH G) (nx : x ∉ w.N) (hy : y ∈ cdH H) (ny : y ∉ w.N) :
    x * y⁻¹ ∈ gen w ∧ x * y⁻¹ ∉ w.HM := by
  have i : (gen w).relIndex ⊤ = 2 := by rw [relIndex_top_right, (w.index_line d.g).2]
  have xy := O4.twoCoset i (mem_top _) (mem_top _) (avoid d hg ng hx nx) (avoid d hh nh hy ny)
  refine ⟨xy,fun k => separated d hg hh ng nh ne ?_⟩
  have out : x*y⁻¹ ∉ w.N := by
    intro h
    have e := G.mul_mem (G.inv_mem (CD.topRule.inside_le G hx)) (hg.1.le h)
    have yG : y ∈ G := by simpa using e
    exact ny (N16.meet_lines w hg hh ne ⟨yG,CD.topRule.inside_le _ hy⟩)
  apply detects d d.g (d.m k) out (inf_le_left.trans (d.ls _ hg).sub)
  exact mul_mem (centralizer_le inf_le_left (le_centralizer_iff.mp (kcomm G) hx))
    (inv_mem (centralizer_le inf_le_right (le_centralizer_iff.mp (kcomm H) hy)))

private theorem norm (hg : w.Intermediate G) :
    ∃ x ∈ cdH G, x ∈ w.M ∧ x ∉ w.N := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp (d.ls _ hg).out
  by_cases m : x ∈ w.M
  · exact ⟨x,hx,m,nx⟩
  have ev : x ^ 2 ∈ w.M := by
    by_contra o
    exact d.even ⟨G,hg,x,hx,fun k => nx (CD.topRule.inside_le _ k),o⟩
  obtain ⟨e,he,ne⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.HN ≤ w.HD from fun l => by
    have := d.iN; have := relIndex_eq_one.mpr l; omega)
  have em : e ∉ w.M := fun h => ne (d.hn ⟨he,h⟩)
  have es : e^2 ∈ w.M := (CD.topRule.inside_le w.D (SF4.sq2 d.iN he)).1
  obtain ⟨a,_,ka⟩ := quotient_map w.M w.cyclic.some
  have join : x * e ∈ w.M := by
    have aux := (ka _).mpr ev
    have b := (ka _).mpr es
    rw [map_pow] at aux b
    apply (ka _).mp
    rw [map_mul]
    exact (by decide : ∀ p q : Four, p^2 = 1 → q^2 = 1 → p ≠ 1 → q ≠ 1 → p*q = 1)
      _ _ aux b (mt (ka _).mp m) (mt (ka _).mp em)
  exact ⟨x*e,mul_mem hx ((d.ls _ hg).meet.ge he).2,join,
    fun k => nx ((w.N.mul_mem_cancel_right (CD.topRule.inside_le w.N he)).mp k)⟩

private theorem evenCoset (xn : x ∈ w.N) (yn : y ∈ w.N) (xe : x^2 ∈ w.M) (ye : y^2 ∈ w.M)
    (xo : x ∉ w.HN) (yo : y ∉ w.HN) : x*y⁻¹ ∈ w.HN := by
  have idx : w.HN.relIndex (w.HN ⊔ w.D) = 2 := by
    have : w.HN.Normal := CD.topRule.inside_normal _
    have e : w.HN ⊓ w.D = w.HD := le_antisymm
      (fun _ h => d.hn ⟨h.1,h.2.1⟩) (le_inf d.hdN (CD.topRule.inside_le _))
    rw [relIndex_sup_left, ← inf_relIndex_right,e,d.small]
  have inc {z : P} (n : z ∈ w.N) (s : z^2 ∈ w.M) : z ∈ w.HN ⊔ w.D := by
    by_cases m : z ∈ w.M
    · exact mem_sup_right ⟨m,n⟩
    obtain ⟨e,he,ne⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.HN ≤ w.HD from fun l => by
      have := d.iN; have := relIndex_eq_one.mpr l; omega)
    have em : e ∉ w.M := fun h => ne (d.hn ⟨he,h⟩)
    have es : e^2 ∈ w.M := (CD.topRule.inside_le w.D (SF4.sq2 d.iN he)).1
    obtain ⟨a,_,ka⟩ := quotient_map w.M w.cyclic.some
    have join : z * e ∈ w.M := by
      have aux := (ka _).mpr s
      have b := (ka _).mpr es
      rw [map_pow] at aux b
      apply (ka _).mp
      rw [map_mul]
      exact (by decide : ∀ p q : Four, p^2 = 1 → q^2 = 1 → p ≠ 1 → q ≠ 1 → p*q = 1)
        _ _ aux b (mt (ka _).mp m) (mt (ka _).mp em)
    exact ((w.HN ⊔ w.D).mul_mem_cancel_right (mem_sup_left he)).mp
      (mem_sup_right ⟨join,mul_mem n (CD.topRule.inside_le _ he)⟩)
  exact O4.twoCoset idx (inc xn xe) (inc yn ye) xo yo

private theorem different (f : w.M ≃* w.N) (a b : w.M)
    (ao : (a : P) ∉ w.HM) (bo : (b : P) ∉ w.HM) (ne : (a : P)* (b : P)⁻¹ ∉ w.HM)
    (ha : (f a : P)^2 ∈ w.M) (hb : (f b : P)^2 ∈ w.M) : False := by
  have k := evenCoset d (f a).property (f b).property ha hb
    (mt (rule_mem CD.topRule f a).mp ao) (mt (rule_mem CD.topRule f b).mp bo)
  apply ne
  apply (rule_mem CD.topRule f (a*b⁻¹)).mp
  rw [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
  exact k

local instance tn (w : Witness P) : (T w).Normal := by
  have : (cdK w.N).Normal := CD.bottomRule.inside_normal _
  unfold T
  infer_instance

-- Detect the action on E modulo the common overgroup commutator.
private def good (w : Witness P) : Subgroup P :=
  let f := QuotientGroup.mk' (T w)
  (centralizer ((E w).map f : Set (P ⧸ T w))).comap f

omit d in
private theorem good_iff : x ∈ good w ↔ ∀ z ∈ E w, ⁅x,z⁆ ∈ T w := by
  let f := QuotientGroup.mk' (T w)
  change f x ∈ centralizer ((E w).map f : Set (P ⧸ T w)) ↔ _
  have iff (z : P) : ⁅x,z⁆ ∈ T w ↔ f z * f x = f x * f z := by
    rw [← QuotientGroup.eq_one_iff]
    change f ⁅x,z⁆ = 1 ↔ _
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, eq_comm]
  rw [mem_centralizer_iff]
  constructor
  · exact fun h z hz => (iff z).mpr (h _ ⟨z,hz,rfl⟩)
  · rintro h _ ⟨z,hz,rfl⟩
    exact (iff z).mp (h _ hz)

private theorem allB : ⁅(⊤ : Subgroup P), cdK w.N⁆ ≤ T w := by
  obtain ⟨G,H,g,h,ng,nh,ne⟩ := directions d
  obtain ⟨x,hx,xm,xn⟩ := norm d g
  obtain ⟨y,hy,ym,yn⟩ := norm d h
  obtain ⟨xy,no⟩ := cross d g h ng nh ne hx xn hy yn
  obtain ⟨u,hu,n,hn,eq⟩ := mem_sup_of_normal_right.mp xy
  have nm : n ∈ w.M := (w.M.mul_mem_cancel_left (CD.topRule.inside_le _ hu)).mp
    (eq.symm ▸ w.M.mul_mem xm (w.M.inv_mem ym))
  have out : n ∉ w.HN := fun k => no (eq ▸ w.HM.mul_mem hu (d.hdM (d.hn ⟨k,nm⟩)))
  have : w.W.Normal := centerRule.inside_normal _
  have le := comm_join (line_action (d.ls _ d.g))
    (comm_join (line_action (d.ls _ g)) (line_action (d.ls _ h)))
  have nn : n ∈ cdH (gen w) ⊔ (cdH G ⊔ cdH H) := by
    have a : u*n ∈ cdH (gen w) ⊔ (cdH G ⊔ cdH H) := by
      rw [eq]
      exact mem_sup_right (mul_mem (mem_sup_left hx) (mem_sup_right (inv_mem hy)))
    exact ((cdH (gen w) ⊔ (cdH G ⊔ cdH H)).mul_mem_cancel_left (mem_sup_left (d.m hu))).mp a
  have incl : (delta w n).range ≤ ⁅(⊤ : Subgroup P),w.W⁆ := by
    rintro _ ⟨b,rfl⟩
    exact le (bracket nn b.property)
  have k := Stationary.transport w d.ls hn out incl
  rw [← d.c.full]
  exact comm_join k le_rfl

private theorem goodM : w.HM ≤ good w := by
  intro x hx
  apply good_iff.mpr
  have t : ⁅w.HM, cdK w.M⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff.mp (kcomm _))
  have k : ⁅w.HM, E w⁆ ≤ T w := by
    rw [← d.span]
    exact comm_join' (t.le.trans bot_le) ((commutator_mono le_top (centerK _)).trans (allB d))
  exact fun z hz => k (bracket hx hz)

private theorem goodN : w.HN ≤ good w := by
  obtain ⟨G,H,g,h,ng,nh,ne⟩ := directions d
  obtain ⟨x,hx,xm,xn⟩ := norm d g
  obtain ⟨y,hy,ym,yn⟩ := norm d h
  let f := w.iso.some
  have odd : ∃ t ∈ w.N, t^2 ∈ w.HN ∧ t^2 ∉ w.M := by
    have sq {J : Subgroup P} (hj : w.Intermediate J) {z : P} (hz : z ∈ cdH J)
        (zm : z ∈ w.M) : (f ⟨z,zm⟩ : P)^2 ∈ w.HN := by
      rw [← Subgroup.coe_pow, ← map_pow]
      exact (rule_mem CD.topRule f _).mpr
        (d.hdM (d.hn ⟨SF4.sq2 (topIdx d hj) hz,w.M.pow_mem zm _⟩))
    by_contra! e
    exact different d f ⟨x,xm⟩ ⟨y,ym⟩
      (fun k => avoid d g ng hx xn (mem_sup_left k))
      (fun k => avoid d h nh hy yn (mem_sup_left k))
      (cross d g h ng nh ne hx xn hy yn).2
      (e _ (f _).property (sq g hx xm)) (e _ (f _).property (sq h hy ym))
  obtain ⟨t,tn,th,tm⟩ := odd
  have gs : t^2 ∈ good w := by
    apply good_iff.mpr
    intro z hz
    have eb := CD.bottomRule.inside_normal w.D
    have bn := CD.bottomRule.inside_normal w.N
    have k : ⁅t,z⁆ ∈ cdK w.N := by
      by_cases b : z ∈ cdK w.N
      · exact norm_bracket _ b _
      have p : t*z*t⁻¹ ∉ cdK w.N := fun h => b (by
        simpa [mul_assoc] using bn.conj_mem _ h t⁻¹)
      exact O4.twoCoset d.ib (eb.conj_mem _ hz t) hz p b
    have s := elementary d _ (d.bn k)
    have r : ⁅t^2,z⁆ = ⁅t,⁅t,z⁆⁆ * ⁅t,z⁆^2 := by
      simp only [commutatorElement_def,pow_two]
      group
    rw [r,s,mul_one]
    exact bracket tn k
  intro z hz
  by_cases a : z ∈ w.HD
  · exact goodM d (d.hdM a)
  have l := O4.twoCoset d.iN hz th a (fun a => tm (CD.topRule.inside_le w.D a).1)
  simpa using mul_mem (goodM d (d.hdM l)) gs

private theorem noGood : ¬ w.M ≤ good w := by
  intro h
  have k : ⁅w.M,cdK w.M⁆ ≤ T w :=
    commutator_le.mpr fun _ a _ b => good_iff.mp (h a) _ (d.cm b)
  have bot := common_zero w d.c.minimal commRule
    (fun _ g => by rw [commRule_eq,commRule_eq,line_comm (d.ls _ g)])
    (Or.inl (by rw [commRule_eq,commRule_eq]; exact k))
  rw [commRule_eq] at bot
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp (show ¬ w.D ≤ w.HD from fun l => by
    have := d.small; have := relIndex_eq_one.mpr l; omega)
  have hn : w.N ≤ w.HN := fun _ a => strict le_rfl
    (by rw [relIndex_eq_one.mpr le_rfl]; decide) a (commutator_eq_bot_iff_le_centralizer.mp bot a)
  exact nx (d.hn ⟨hn hx.2,hx.1⟩)

private theorem goodD (xn : x ∈ w.N) (xe : x^2 ∈ w.M) (xo : x ∉ w.HN)
    (xg : x ∈ good w) : w.D ≤ good w := by
  intro y hy
  by_cases k : y ∈ w.HN
  · exact goodN d k
  have a := evenCoset d hy.2 xn (w.M.pow_mem hy.1 _) xe k xo
  simpa using mul_mem (goodN d a) xg

private theorem goodGen (gd : w.D ≤ good w) (xm : x ∈ w.M) (xg : x ∈ gen w) : x ∈ good w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp xg
  exact mul_mem (goodM d ha) (gd ⟨(w.M.mul_mem_cancel_left (CD.topRule.inside_le _ ha)).mp xm,hb⟩)

private theorem moveLine (hg : w.Intermediate G) (hx : x ∈ cdH G) (nx : x ∉ w.N)
    (gx : x ∈ good w) : cdH G ≤ good w := by
  intro y hy
  by_cases yn : y ∈ w.N
  · exact goodN d ((d.ls _ hg).meet.le ⟨yn,hy⟩)
  have e := O4.twoCoset (w.index_line hg).1 (CD.topRule.inside_le G hy)
    (CD.topRule.inside_le G hx) yn nx
  have k := (d.ls _ hg).meet.le ⟨e,(cdH G).mul_mem hy ((cdH G).inv_mem hx)⟩
  simpa using mul_mem (goodN d k) gx

private theorem badOne (hg : w.Intermediate G) (hh : w.Intermediate H)
    (ng : G ≠ gen w) (nh : H ≠ gen w) (ne : G ≠ H) :
    ¬ cdH G ≤ good w ∨ ¬ cdH H ≤ good w := by
  by_contra! le
  obtain ⟨x,hx,xm,xn⟩ := norm d hg
  obtain ⟨y,hy,ym,yn⟩ := norm d hh
  obtain ⟨xy,out⟩ := cross d hg hh ng nh ne hx xn hy yn
  obtain ⟨a,ha,b,hb,eq⟩ := mem_sup_of_normal_right.mp xy
  have bm : b ∈ w.M := (w.M.mul_mem_cancel_left (CD.topRule.inside_le _ ha)).mp
    (by rw [eq]; exact mul_mem xm (inv_mem ym))
  have bg : b ∈ good w := ((good w).mul_mem_cancel_left (goodM d ha)).mp
    (by rw [eq]; exact mul_mem (le.1 hx) (inv_mem (le.2 hy)))
  have gd := goodD d hb (w.M.pow_mem bm _) (fun k => out
    (by rw [← eq]; exact mul_mem ha (d.hdM (d.hn ⟨k,bm⟩)))) bg
  apply noGood d
  intro z hz
  rcases split2 d.g (avoid d hg ng hx xn) z with h|h
  · exact goodGen d gd hz h
  exact ((good w).mul_mem_cancel_right (le.1 hx)).mp (goodGen d gd (mul_mem hz xm) h)

private theorem badOther (hg : w.Intermediate G) (hh : w.Intermediate H)
    (ng : G ≠ gen w) (nh : H ≠ gen w) (gd : w.D ≤ good w)
    (bad : ¬ cdH G ≤ good w) : ¬ cdH H ≤ good w := by
  intro l
  obtain ⟨x,hx,xm,xn⟩ := norm d hg
  obtain ⟨y,hy,ym,yn⟩ := norm d hh
  have a := (split2 d.g (avoid d hh nh hy yn) x).resolve_left (avoid d hg ng hx xn)
  exact bad (moveLine d hg hx xn (((good w).mul_mem_cancel_right (l hy)).mp
    (goodGen d gd (mul_mem xm ym) a)))

private theorem containsK (hg : w.Intermediate G) (b : Best G Q) (l : Q ≤ cdH G) :
    cdK G ≤ Q := by
  intro z hz
  by_contra out
  have el := elementary d z (d.bn ((d.ls _ hg).sub hz))
  obtain ⟨A,ea,sz,mem⟩ := Escape.extend b.2.1 el
    (fun _ a => mem_centralizer_iff.mp (kcomm _ hz) _ (l a)) out
  have ag : A ≤ G := fun y h => ((mem y).mp h).elim (fun p => b.1 p)
    (fun p => (G.mul_mem_cancel_right (CD.bottomRule.inside_le G hz)).mp (b.1 p))
  have := b.2.2 _ ag ea
  have : 0 < Nat.card Q := Nat.card_pos
  omega

omit d in
private theorem strip {z : P} (co : Commute z x) : ⁅x,y*z⁆ = ⁅x,y⁆ := by
  calc
    _ = x*y*(z*x⁻¹)*z⁻¹*y⁻¹ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [co.inv_right.eq]; simp only [commutatorElement_def]; group

private theorem cuts (hg : w.Intermediate G) (bad : ¬ cdH G ≤ good w)
    (b : Best G Q) (l : Q ≤ cdH G) (n : ¬ Q ≤ w.N) : Q ⊓ E w ≤ cdK G := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp n
  have sub : Q ⊓ E w ≤ cdK w.N := by
    intro z hz
    by_contra nz
    apply bad
    apply moveLine d hg (l hx) nx
    apply good_iff.mpr
    intro y hy
    by_cases k : y ∈ cdK w.N
    · exact allB d (bracket (mem_top _) k)
    have e := O4.twoCoset d.ib hy hz.2 k nz
    have same : ⁅x,y*z⁻¹⁆ = ⁅x,y⁆ := strip (Commute.inv_left (b.2.1.comm hz.1 hx))
    rw [← same]
    exact allB d (bracket (mem_top _) e)
  exact detects d hg (l hx) nx sub
    (mem_centralizer_iff.mpr fun _ h => b.2.1.comm h.1 hx)

-- A bad line cannot be supported on just one exterior coset of H_D.
private theorem full (hg : w.Intermediate G) (bad : ¬ cdH G ≤ good w)
    (b : Best G Q) (l : Q ≤ cdH G) (n : ¬ Q ≤ w.N) :
    Best G ((Q ⊓ w.HD) ⊔ E w) ∧ ∃ x ∈ Q, x ∉ w.N ∧ x ∈ w.M := by
  have : (E w).Normal := CD.bottomRule.inside_normal _
  obtain ⟨el,sz⟩ := replacement b.2.1 (elementary d) (val_pair _) (kcomm w.D)
  have hd : w.HD ≤ G := (CD.topRule.inside_le w.D).trans (inf_le_right.trans hg.1.le)
  have le := sup_le (show Q ⊓ w.HD ≤ G from inf_le_left.trans b.1) ((val_pair _).trans hd)
  have idx : (cdK G).relIndex (E w) = 4 := by
    rw [← relIndex_mul_relIndex _ _ _ (d.ls _ hg).sub d.bn, botIdx d hg,d.ib]
  have card : Nat.card (E w) = Nat.card (cdK G) * 4 := by
    rw [← idx,card_idx ((d.ls _ hg).sub.trans d.bn)]
  have lo : Nat.card ↥(Q ⊓ w.HD) * 4 ≤ Nat.card ↥((Q ⊓ w.HD) ⊔ E w) := by
    rw [card,mul_comm (Nat.card (cdK G)),← mul_assoc] at sz
    exact Nat.le_of_mul_le_mul_right (sz.trans (Nat.mul_le_mul_left _
      (card_le_of_le (cuts d hg bad b l n)))) Nat.card_pos
  have hi : w.HD.relIndex Q ≤ 4 := by
    apply (relIndex_le_of_le_right l (rel_ne_zero _ _)).trans
    rw [← relIndex_mul_relIndex _ _ _ d.hdN ((d.ls _ hg).meet.ge.trans inf_le_right),
      d.iN, topIdx d hg]
  have low : Nat.card ↥(Q ⊓ w.HD) * 4 ≤ Nat.card Q := lo.trans (b.2.2 _ le el)
  refine ⟨⟨le,el,fun A h a => (b.2.2 A h a).trans (by
    rw [← L10.card_cut w.HD Q]; exact (Nat.mul_le_mul_left _ hi).trans lo)⟩,?_⟩
  have ext : ¬ (Q ⊓ w.HN) ≤ w.HD := by
    intro a
    have e : Q ⊓ w.HN = Q ⊓ w.HD := le_antisymm (le_inf inf_le_left a)
      (inf_le_inf_left _ d.hdN)
    have hi' := relIndex_le_of_le_right l (rel_ne_zero w.HN _)
    rw [topIdx d hg] at hi'
    rw [← L10.card_cut w.HN Q, e] at low
    have := Nat.le_of_mul_le_mul_left low Nat.card_pos
    omega
  obtain ⟨e,he,ne⟩ := SetLike.not_le_iff_exists.mp ext
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp n
  by_cases xm : x ∈ w.M
  · exact ⟨x,hx,nx,xm⟩
  have en := CD.topRule.inside_le w.N he.2
  exact ⟨x*e,mul_mem hx he.1,fun p => nx ((w.N.mul_mem_cancel_right en).mp p),
    product_D w xm (fun h => ne (d.hn ⟨he.2,h⟩)) (b.2.1 _ hx) (b.2.1 _ he.1)⟩

private theorem supplement (hg : w.Intermediate G) (ng : G ≠ gen w)
    (b : Best G Q) (l : Q ≤ cdH G) :
    E w ≤ cdK w.M ⊔ (Q ⊓ w.HD) := by
  have ke : cdK G ≤ E w := (d.ls _ hg).sub.trans d.bn
  have out : ¬ cdK G ≤ cdK w.M := by
    intro a
    obtain ⟨u,hu,nu⟩ := SetLike.not_le_iff_exists.mp
      (show ¬ w.HM ≤ w.N from fun k => d.c.moving (le_inf (CD.topRule.inside_le _) k))
    exact botMiss d hg d.g ng (detects d d.g (d.m hu) nu (d.ls _ hg).sub
      (le_centralizer_iff.mp (a.trans (kcomm _)) hu))
  have eq := eq_of_le_of_card_ge (sup_le d.cm ke) (by
    rw [← card_idx d.cm, d.ic, mul_comm]
    exact O4.twice out)
  exact eq.ge.trans (sup_le_sup_left (le_inf (containsK d hg b l)
    (ke.trans (val_pair _))) _)

omit d in
private theorem inv_image {A B : Subgroup P} (f : A ≃* B) (x : A) (h : (x : P)^2 = 1) :
    (f x : P)^2 = 1 := sq_sub.mp (by rw [← map_pow,sq_sub.mpr h,map_one])

-- The even quotient of N has just one nonidentity H_N-coset. An exterior
-- involution in M uses it up, so no involution of D can be outside H_D.
private theorem image_out (f : w.M ≃* w.N) (u : w.M) (out : (u : P) ∉ gen w)
    (sq : (u : P)^2 = 1) : (f u : P) ∉ w.M := by
  intro k
  have v : (f u : P) ∉ w.HN := fun h => out (mem_sup_left ((rule_mem CD.topRule f u).mp h))
  have s := inv_image f u sq
  exact different d f u ⟨f u,k⟩ (fun h => out (mem_sup_left h))
    (fun h => v (d.hdN (d.hm ⟨h,(f u).property⟩)))
    (fun h => out (by
      have a := (gen w).mul_mem (mem_sup_left h) (mem_sup_right (f u).property)
      simpa using a))
    (by rw [s]; exact one_mem _) (by rw [inv_image f _ s]; exact one_mem _)

private theorem pull (hg : w.Intermediate G) (ng : G ≠ gen w)
    (b : Best G Q) (l : Q ≤ cdH G)
    (r : Best G ((Q ⊓ w.HD) ⊔ E w)) (f : w.M ≃* w.N)
    (a : w.M) (aq : (a : P) ∈ Q) (an : (a : P) ∉ w.N) :
    (f a : P) ∈ good w := by
  have ao := avoid d hg ng (l aq) an
  have im (u : w.M) (uq : (u : P) ∈ Q ⊓ w.HD) : (f u : P) ∈ w.HD := by
    have un := (CD.topRule.inside_le w.D uq.2).2
    have q : (a*u : w.M).val ∈ Q := Q.mul_mem aq uq.1
    have on : (a*u : w.M).val ∉ w.N := fun k => an ((w.N.mul_mem_cancel_right un).mp k)
    have o := image_out d f (a*u) (avoid d hg ng (l q) on) (b.2.1 _ q)
    rw [map_mul,Subgroup.coe_mul] at o
    apply d.hn
    refine ⟨(rule_mem CD.topRule f _).mpr (d.hdM uq.2),?_⟩
    by_contra m
    exact o (product_D w (image_out d f a ao (b.2.1 _ aq)) m
      (inv_image f _ (b.2.1 _ aq)) (inv_image f _ (b.2.1 _ uq.1)))
  apply good_iff.mpr
  intro z hz
  have za := val_pair w.D hz
  obtain ⟨v,hv⟩ := f.surjective ⟨z,(CD.topRule.inside_le w.D za).2⟩
  have vz : (f v : P) = z := congrArg Subtype.val hv
  have vm : (v : P) ∈ w.HM := (rule_mem CD.topRule f _).mp (by rw [vz]; exact d.hdN za)
  have vs : (v : P)^2 = 1 := by
    apply sq_sub.mp
    apply f.injective
    rw [map_pow,map_one]
    exact sq_sub.mpr (by rw [vz]; exact elementary d _ hz)
  have vc : (v : P) ∈ centralizer ((Q ⊓ w.HD : Subgroup P) : Set P) := by
    apply mem_centralizer_iff.mpr
    intro u hu
    let t : w.M := ⟨u,(CD.topRule.inside_le w.D hu.2).1⟩
    have e : t*v = v*t := by
      apply f.injective
      rw [map_mul,map_mul]
      apply Subtype.ext
      rw [Subgroup.coe_mul,Subgroup.coe_mul,vz]
      exact mem_centralizer_iff.mp (kcomm _ hz) _ (im t hu)
    exact congrArg Subtype.val e
  have va : (v : P) ∈ w.HD := by
    apply d.hm
    refine ⟨vm,?_⟩
    by_contra vn
    have vg := d.m vm
    exact botMiss d hg d.g ng (detects d d.g vg vn (d.ls _ hg).sub
      (centralizer_le (le_inf (containsK d hg b l)
        (((d.ls _ hg).sub.trans d.bn).trans (val_pair _))) vc))
  have vv : (v : P) ∈ (Q ⊓ w.HD) ⊔ E w := by
    by_contra out
    have cent : (v : P) ∈ centralizer (((Q ⊓ w.HD) ⊔ E w : Subgroup P) : Set P) := by
      have : (E w).Normal := CD.bottomRule.inside_normal _
      apply mem_centralizer_iff.mpr
      intro u hu
      obtain ⟨t,ht,k,hk,rfl⟩ := mem_sup_of_normal_right.mp hu
      rw [mul_assoc, (mem_centralizer_iff.mp (kcomm _ hk) _ va).symm,
        ← mul_assoc, mem_centralizer_iff.mp vc _ ht, mul_assoc]
    obtain ⟨U,ue,sz,mem⟩ := Escape.extend r.2.1 vs
      (fun _ p => mem_centralizer_iff.mp cent _ p) out
    have vg := hg.1.le (CD.topRule.inside_le w.D va).2
    have ug : U ≤ G := fun y h => ((mem y).mp h).elim (fun p => r.1 p)
      (fun p => (G.mul_mem_cancel_right vg).mp (r.1 p))
    have := r.2.2 _ ug ue
    have : 0 < Nat.card ↥((Q ⊓ w.HD) ⊔ E w) := Nat.card_pos
    omega
  have vv' : (v : P) ∈ cdK w.M ⊔ (Q ⊓ w.HD) :=
    (sup_le le_sup_right (supplement d hg ng b l)) vv
  have : (cdK w.M).Normal := CD.bottomRule.inside_normal _
  obtain ⟨k,hk,u,hu,e⟩ := mem_sup_of_normal_left.mp vv'
  have act : ⁅(a : P),(v : P)⁆ ∈ ⁅w.M,cdK w.M⁆ := by
    rw [← e,strip (show Commute u (a : P) from b.2.1.comm hu.1 aq)]
    exact bracket a.property hk
  have p := (rule_mem commRule f ⁅a,v⁆).mpr (by
    rw [commRule_eq]
    exact act)
  rw [commRule_eq,map_commutatorElement] at p
  rw [← vz]
  exact p

private theorem forced (hg : w.Intermediate G) (ng : G ≠ gen w) (bad : ¬ cdH G ≤ good w) :
    w.D ≤ good w ∧ ∃ x ∈ cdH G, x ∈ w.M ∧ x ∉ w.N ∧ x^2 = 1 := by
  obtain ⟨Q,b,n⟩ := exterior d hg
  have : G.Normal := normal_of_index_eq_two (w.index_line hg).2
  have l := locate b (fun _ k => elementary d _ (d.bn ((d.ls _ hg).sub k)))
  obtain ⟨r,x,hx,xn,xm⟩ := full d hg bad b l n
  let f := w.iso.some
  let a : w.M := ⟨x,xm⟩
  have p := pull d hg ng b l r f a hx xn
  refine ⟨goodD d (f a).property ?_ ?_ p,x,l hx,xm,xn,b.2.1 _ hx⟩
  · rw [inv_image f a (b.2.1 _ hx)]
    exact one_mem _
  · exact fun k => avoid d hg ng (l hx) xn (mem_sup_left ((rule_mem CD.topRule f a).mp k))

private theorem finish (hg : w.Intermediate G) (hh : w.Intermediate H)
    (ng : G ≠ gen w) (nh : H ≠ gen w) (ne : G ≠ H) (bad : ¬ cdH G ≤ good w) : False := by
  obtain ⟨gd,x,hx,xm,xn,xs⟩ := forced d hg ng bad
  obtain ⟨_,y,hy,ym,yn,ys⟩ := forced d hh nh (badOther d hg hh ng nh gd bad)
  let f := w.iso.some
  exact different d f ⟨x,xm⟩ ⟨y,ym⟩
    (fun k => avoid d hg ng hx xn (mem_sup_left k))
    (fun k => avoid d hh nh hy yn (mem_sup_left k))
    (cross d hg hh ng nh ne hx xn hy yn).2
    (by rw [inv_image f ⟨x,xm⟩ xs]; exact one_mem _)
    (by rw [inv_image f ⟨y,ym⟩ ys]; exact one_mem _)

end O6Small

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §6: the small case. -/
theorem leaf_O6_line_evenEven_s1_small (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.bothEven w ∧ w.s = 1 ∧ w.HD.relIndex w.D = 2) :
    False := by
  have d := O6Small.setup c hb indep h.1 h.2.2
  obtain ⟨G,H,g,k,ng,nh,ne⟩ := O6Small.directions d
  rcases O6Small.badOne d g k ng nh ne with bad | bad
  · exact O6Small.finish d g k ng nh ne bad
  · exact O6Small.finish d k g nh ng ne.symm bad

namespace O6.Shared

open Subgroup Escape

variable {w : Witness P} {X Y A G : Subgroup P}

-- Replacing A by (A ∩ H)K cannot increase its order. Consequently
-- (A ⊔ H, A ∩ K) is an optimal commuting pair, so A lies in H.
private theorem localize [X.Normal] (el : El (cdK X)) (ha : Best X A) :
    A ≤ cdH X := by
  have : (cdK X).Normal := CD.bottomRule.inside_normal _
  have he : El ((A ⊓ cdH X) ⊔ cdK X) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hz
    have comm : Commute x y := mem_centralizer_iff.mp (Stationary.kcomm X hy) x hx.2
    rw [comm.mul_pow, ha.2.1 _ hx.1, el _ hy, one_mul]
  have size := ha.2.2 _ (sup_le (inf_le_left.trans ha.1) (CD.bottomRule.inside_le X)) he
  have gain := L10.card_join (A ⊓ cdH X) (cdK X)
  rw [inf_assoc, inf_eq_right.mpr (Stationary.val_pair X)] at gain
  have co : A ⊓ cdK X ≤ centralizer (↑(A ⊔ cdH X : Subgroup P) : Set P) := by
    apply le_centralizer_iff.mpr
    refine sup_le ?_ (le_centralizer_iff.mp (inf_le_right.trans (Stationary.kcomm X)))
    exact fun _ hx => mem_centralizer_iff.mpr fun _ hy => ha.2.1.comm hy.1 hx
  refine le_sup_left.trans ((Stationary.pair (sup_le ha.1 (CD.topRule.inside_le _))
    (inf_le_left.trans ha.1) co).2 ?_).1
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := A))
  unfold Stationary.val
  calc
    _ = Nat.card A * Nat.card (cdH X) * Nat.card (cdK X) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (L10.card_join A (cdH X))
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (gain.trans (Nat.mul_le_mul_right _ size))
    _ = _ := by ac_rfl

private def insideEquiv (r : Rule) (e : X ≃* Y) : r.inside X ≃* r.inside Y :=
  ((r.obj X).equivMapOfInjective X.subtype X.subtype_injective).symm.trans
    ((e.subgroupMap (r.obj X)).trans ((MulEquiv.subgroupCongr (r.transport e)).trans
      ((r.obj Y).equivMapOfInjective Y.subtype Y.subtype_injective)))

-- The odd line has no exterior top involutions. The tops are isomorphic
-- and have the same intersection with N, so neither does any other line.
private theorem noExterior (c : w.Branch 1 1) (mid : w.imageN = 2) (odd : oddLift w)
    (hg : w.Intermediate G) {x : P} (hx : x ∈ cdH G) (sqx : x ^ 2 = 1) : x ∈ w.N := by
  obtain ⟨T, ht, t, tt, out, oddt⟩ := odd
  have hr : 1 ≤ w.r := c.rank.1.ge
  have cut := (Stationary.line_eq w c.toSafe hr ht).2.1
  have tn : t ∉ w.N := fun h => out (cut.le ⟨h,tt⟩)
  have even {y : P} (hy : y ∈ w.HN) : y ^ 2 ∈ w.M := by
    by_cases d : y ∈ w.D
    · exact w.M.pow_mem d.1 _
    have h := O4.twoCoset ((O4.projN w).trans mid) hy (w.HN.inv_mem hy) d
      (fun h => d (inv_mem_iff.mp h))
    rw [inv_inv, ← pow_two] at h
    exact h.1
  have only {y : P} (hy : y ∈ cdH T) (sy : y ^ 2 = 1) : y ∈ w.N := by
    by_contra yn
    have n := O4.twoCoset (w.index_line ht).1 (CD.topRule.inside_le _ tt)
      (CD.topRule.inside_le _ hy) tn yn
    have ev := even (cut.le ⟨n, (cdH T).mul_mem tt ((cdH T).inv_mem hy)⟩)
    obtain ⟨f, _, ker⟩ := quotient_map w.M w.cyclic.some
    have e := (ker _).mpr ev
    rw [map_pow, map_mul, map_inv, mul_pow, inv_pow, ← map_pow f y, sy, map_one,
      inv_one, mul_one] at e
    exact oddt ((ker _).mp (by rw [map_pow, e]))
  by_cases h : x ∈ cdH T
  · exact only h sqx
  obtain ⟨y, hy, ny, sy⟩ := transfer_power
    (insideEquiv CD.topRule (w.overIso G T hg.1 hg.2 ht.1 ht.2).some) hx h sqx
  have inc : w.HN ≤ cdH G :=
    (Stationary.line_eq w c.toSafe hr hg).2.1.ge.trans inf_le_right
  exact (ny (inc (cut.le ⟨only hy sy, hy⟩))).elim

-- The equal measures put both bottoms in K_D. Thus [K_N : I] ≤ 4,
-- and a proper line bottom containing I has index at most two over I.
private theorem shared (c : w.Branch 1 1) (hb : w.b = 2)
    (eq : O4.equalWeight w) (q : w.q = 4) (hg : w.Intermediate G)
    (ig : O4.I w ≤ cdK G) : w.HM ⊓ G ≤ cdH G := by
  have md : O4.mass w.M = O4.mass w.D := by
    rw [O4.equalWeight, O4.meas, O4.meas] at eq
    exact le_antisymm ((O4.mono le_top).trans eq.le) (O4.mono inf_le_left)
  have mn := O4.mIso w
  have m := (O4.best w.D).enlarge (show w.D ≤ w.M from inf_le_left)
  have n := (O4.best w.D).enlarge (show w.D ≤ w.N from inf_le_right)
  rw [← md] at m
  rw [← md, mn] at n
  have km := O4.lower m.flip
  have kn := O4.lower n.flip
  have idx : (cdK w.M).relIndex (cdK w.D) = 4 := by
    have e := m.eq.trans (O4.best w.M).eq.symm
    rw [← Stationary.card_idx km, ← Stationary.card_idx (O4.upper m),
      mul_assoc, mul_comm ((cdH w.D).relIndex (cdH w.M))] at e
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos e)).trans q
  have bound : (O4.I w).relIndex (cdK w.N) ≤ 4 := by
    rw [O4.I, inf_relIndex_right]
    exact (relIndex_le_of_le_right kn (rel_ne_zero _ _)).trans_eq idx
  have small : (O4.I w).relIndex (cdK G) ≤ 2 := by
    obtain ⟨line, index⟩ := O6.lineInfo c hb hg
    rw [← relIndex_mul_relIndex _ _ _ ig line.sub, index] at bound
    omega
  intro x hx
  exact Stationary.strict ig small hx.2 (centralizer_le
    (show O4.I w ≤ cdK w.M from inf_le_left) (N16.comm w.M hx.1))

private theorem lineBest (c : w.Branch 1 1) (el : El (cdK w.M)) (mid : w.imageN = 2)
    (odd : oddLift w) (hg : w.Intermediate G) (ha : Best G A) : Best w.N A := by
  have : G.Normal := normal_of_index_eq_two (w.index_line hg).2
  have e := insideEquiv CD.bottomRule w.iso.some
  have en : El (cdK w.N) := by
    intro y hy
    obtain ⟨x, he⟩ := e.surjective ⟨y,hy⟩
    have h : (⟨y,hy⟩ : cdK w.N) ^ 2 = 1 := by
      rw [← he, ← map_pow, sq_sub.mpr (el _ x.property), map_one]
    exact sq_sub.mp h
  have k := (Stationary.line_eq w c.toSafe c.rank.1.ge hg).2.2.1
  have l := localize (X := G) (fun _ hy => en _ (k hy)) ha
  exact ⟨fun x hx => noExterior c mid odd hg (l hx) (ha.2.1 _ hx), ha.2.1,
    fun T le => ha.2.2 T (le.trans hg.1.le)⟩

private theorem close (c : w.Branch 1 1) (el : El (cdK w.M)) (mid : w.imageN = 2)
    (odd : oddLift w) (hg : w.Intermediate G) (sharedTop : w.HM ⊓ G ≤ cdH G) : False := by
  have lines {T A : Subgroup P} (ht : w.Intermediate T) : Best T A ↔ Best w.N A := by
    refine ⟨lineBest c el mid odd ht, fun ha => ?_⟩
    obtain ⟨J,hj⟩ := exists_best T
    have hn := lineBest c el mid odd ht hj
    exact ⟨ha.1.trans ht.1.le, ha.2.1, fun K l e =>
      (hj.2.2 K l e).trans (ha.2.2 J hn.1 hn.2.1)⟩
  have kernels {A : Subgroup P} (ha : Best w.M A) : Best w.N A := by
    have best (l : A ≤ w.N) : Best w.N A := by
      obtain ⟨J,hj⟩ := exists_best w.N
      exact ⟨l, ha.2.1, fun K le e => (hj.2.2 K le e).trans_eq (best_iso w.iso.some ha hj).symm⟩
    by_cases sub : A ≤ w.N
    · exact best sub
    by_cases full : A ⊔ w.N = ⊤
    · obtain ⟨x, hx, nx⟩ := SetLike.exists_of_lt hg.1
      obtain ⟨a, ha', n, hn, rfl⟩ := mem_sup_of_normal_right.mp
        (show x ∈ A ⊔ w.N by rw [full]; exact mem_top _)
      have ag := (G.mul_mem_cancel_right (hg.1.le hn)).mp hx
      have an := noExterior c mid odd hg (sharedTop ⟨localize el ha ha', ag⟩) (ha.2.1 _ ha')
      exact (nx (w.N.mul_mem an hn)).elim
    have ht : w.Intermediate (A ⊔ w.N) :=
      ⟨⟨le_sup_right, fun le => sub (le_sup_left.trans le)⟩, lt_top_iff_ne_top.mpr full⟩
    obtain ⟨J,hj⟩ := exists_best (A ⊔ w.N)
    have eq := best_iso w.iso.some ha ((lines ht).mp hj)
    exact (lines ht).mp ⟨le_sup_left, ha.2.1, fun K le e => (hj.2.2 K le e).trans_eq eq.symm⟩
  have inc : L w.N ≤ L w.M :=
    fun _ hx => memL.mpr fun _ ha => memL.mp hx _ (kernels ha)
  have nz : L w.N ≠ ⊥ := by
    have l : w.W ≤ L w.N := by
      intro x hx
      obtain ⟨hn, h2, hc⟩ := mem_B.mp hx
      exact central_L hn h2 (fun y hy _ => mem_centralizer_iff.mp hc y hy)
    exact fun e => w.W_nontrivial c.full (bot_unique (l.trans e.le))
  refine descent w c.minimal core core (L w.N) nz ?_ (core_eq _) ?_
  · exact (core_eq _).trans (eq_of_le_of_card_ge inc (Lcard w.iso.some).le).symm
  · intro T ht
    rw [core_eq]
    ext x
    simp only [memL, lines ht]

end O6.Shared

/-- [CLOSED-VERIFIED] L3/leaf_O6_draft.md §8: an odd direction and a shared direction. -/
theorem leaf_O6_plane_s1_shared (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.planeEqual w ∧ O6.sharedDirection w) : False := by
  obtain ⟨⟨_, _, eq, _⟩, q, el, mid, odd, G, hg, ig⟩ := h
  exact O6.Shared.close c el mid odd hg (O6.Shared.shared c hb eq q hg ig)

/-- [OPEN] L3/leaf_O6_review.md §4: remaining equal-weight plane. -/
theorem leaf_O6_plane_s1_eq (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.planeEqual w ∧ ¬ O6.sharedDirection w) : False := by
  sorry

/-- [OPEN] L3/leaf_O6_review.md §4: fourfold-weight plane. -/
theorem leaf_O6_plane_s1_strict (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.planeStrict w) : False := by
  sorry

/-- [OPEN] L3/leaf_O6_review.md §4: both-even line with [D:H_D] ≥ 4. -/
theorem leaf_O6_line_evenEven_s1_big (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) (h : O6.bothEven w ∧ w.s = 1 ∧ 4 ≤ w.HD.relIndex w.D) :
    False := by
  sorry

theorem leaf_O6 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (indep : w.Independent) : False := by
  rcases split_O6 w c hb indep with h | h | h | h | h | h | h | h | h
  · exact leaf_O6_plane_large w c hb indep h
  · exact leaf_O6_line_odd w c hb indep h
  · exact leaf_O6_line_evenEven_large w c hb indep h
  · exact leaf_O6_line_evenEven_s2 w c hb indep h
  · exact leaf_O6_line_evenEven_s1_small w c hb indep h
  · exact leaf_O6_plane_s1_shared w c hb indep h
  · exact leaf_O6_plane_s1_eq w c hb indep h
  · exact leaf_O6_plane_s1_strict w c hb indep h
  · exact leaf_O6_line_evenEven_s1_big w c hb indep h

theorem split_N17 (w : Witness P) (c : w.Branch 1 1) : w.s = 1 ∨ 2 ≤ w.s :=
  split_N14 w c

/-- [OPEN] CASETREE O7, implicit gap after c4/test1/report.md H2.7: common, s = 1. -/
theorem leaf_O7 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : w.s = 1) : False := by
  sorry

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

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.5, H_M ∩ D = H_D and H_M ≰ D. -/
theorem split_N18 (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s) :
    w.q = 2 ∨ w.q = 4 := by
  have incl : w.N ⊓ w.HM ≤ w.HD := by
    apply le_trans _ (N18.meet_le w c hs)
    exact le_inf inf_le_right (le_inf (inf_le_right.trans (CD.topRule.inside_le w.M))
      inf_le_left)
  have bound := Subgroup.relIndex_le_of_le_left incl (rel_ne_zero _ w.HM)
  rw [rel_inf_of_le le_rfl] at bound
  have upper : w.q ≤ 4 := by
    have hi := Subgroup.relIndex_le_of_le_right (show w.HM ≤ ⊤ from le_top)
      (rel_ne_zero w.N _)
    rw [Subgroup.relIndex_top_right, w.indexN] at hi
    exact bound.trans hi
  have ne : w.q ≠ 1 := fun he =>
    c.moving ((Subgroup.relIndex_eq_one.mp he).trans (CD.topRule.inside_le w.D))
  obtain ⟨k, hk⟩ := (w.two.to_subgroup w.HM).index (w.HD.subgroupOf w.HM)
  change w.q = 2 ^ k at hk
  have small : k ≤ 2 := by
    have h := Nat.log_mono_right (b := 2) (hk.ge.trans upper)
    rw [Nat.log_pow (by decide : 1 < 2)] at h
    exact h
  interval_cases k <;> simp_all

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

/-- If the greatest CD subgroup lies in an isomorphic subgroup, both coordinates
of every optimal commuting pair transfer there, so the two extremes agree. -/
private theorem cdH_eq_of_le_iso {X Y : Subgroup P} (e : Y ≃* X) (h : cdH X ≤ Y) :
    cdH X = cdH Y := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (CD.topRule.card_inside e).le
  let lift (A : Subgroup X) := (A.map X.subtype).subgroupOf Y
  have lift_map (A : Subgroup X) (hA : CD.MaximalWeight A) :
      (lift A).map Y.subtype = A.map X.subtype := by
    have le : A ≤ CD.greatest X := le_iSup_of_le A (le_iSup_of_le hA le_rfl)
    have sub : A.map X.subtype ≤ Y := (Subgroup.map_mono le).trans h
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      exact ⟨⟨x, sub hx⟩, hx, rfl⟩
  have lift_card (A : Subgroup X) (hA : CD.MaximalWeight A) :
      Nat.card (lift A) = Nat.card A := by
    have hc := congrArg (fun S : Subgroup P => Nat.card S) (lift_map A hA)
    simpa only [Subgroup.card_map_of_injective Y.subtype_injective,
      Subgroup.card_map_of_injective X.subtype_injective] using hc
  change (CD.greatest X).map X.subtype ≤ (CD.greatest Y).map Y.subtype
  unfold CD.greatest
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro A
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro hA
  let C := Subgroup.centralizer (A : Set X)
  have hC : CD.MaximalWeight C := by
    intro Z
    apply (hA Z).trans
    have le : A ≤ Subgroup.centralizer (C : Set X) := by
      intro a ha
      exact Subgroup.mem_centralizer_iff.mpr fun c hc =>
        (Subgroup.mem_centralizer_iff.mp hc a ha).symm
    unfold CD.weight
    rw [mul_comm (Nat.card C)]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le le)
  have comm : lift C ≤ Subgroup.centralizer (lift A : Set Y) := by
    intro c hc
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    change Y.subtype a ∈ A.map X.subtype at ha
    change Y.subtype c ∈ C.map X.subtype at hc
    obtain ⟨x, hx, ex⟩ := Subgroup.mem_map.mp ha
    obtain ⟨z, hz, ez⟩ := Subgroup.mem_map.mp hc
    apply Y.subtype_injective
    rw [map_mul, map_mul, ← ex, ← ez, ← map_mul, ← map_mul,
      Subgroup.mem_centralizer_iff.mp hz x hx]
  have maximal : CD.MaximalWeight (lift A) := by
    intro Z
    rw [← CD.weight_map e Z]
    apply (hA _).trans
    unfold CD.weight
    rw [lift_card A hA]
    exact Nat.mul_le_mul_left _ ((lift_card C hC).ge.trans (Subgroup.card_le_of_le comm))
  rw [← lift_map A hA]
  exact Subgroup.map_mono (le_iSup_of_le (lift A) (le_iSup_of_le maximal le_rfl))

/-- [CLOSED-VERIFIED] c3/test1/report.md H5.5; c4/test1/report.md H2.3 interval lemma. -/
theorem leaf_L17 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (trivial : w.HN ≤ w.D) : False := by
  have eq : w.HN = w.HM := cdH_eq_of_le_iso w.iso.some (trivial.trans inf_le_left)
  exact c.moving (eq.ge.trans trivial)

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
  have hn : cdH w.N = w.N := by
    rw [h_eq]
    exact inf_eq_left.mpr (commutator_eq_bot_iff_le_centralizer.mp dz)
  have hm : w.HM = w.M := eq_of_le_of_card_ge (hle _)
    ((Nat.card_congr w.iso.some.toEquiv).trans (congrArg (fun X : Subgroup P => Nat.card X) hn).symm |>.trans iso.symm).le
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
    rw [nd, mass, show cdH w.D = w.D from hd, kd'] at b
    exact (eq_of_le_of_card_ge le (Nat.le_of_mul_le_mul_left b Nat.card_pos)).symm
  exact ⟨hd,hm,hn,hg,kd',km',kn',kg,md,fun G g => (lines g).1.trans nd,uw,ww,idx,rw',cp⟩

open L10

private theorem bd (X : Subgroup P) : Bound X (mass X) :=
  fun _ _ h => (pair h.left h.right (le_centralizer_iff.mp h.cent)).1

private theorem opt (X : Subgroup P) : Opt X (mass X) (cdH X) (cdK X) :=
  ⟨⟨hle _, kle _, le_centralizer_iff.mp (hc _)⟩, rfl⟩

private theorem Data.mopt (d : Data w) : Opt w.M (mass w.D) w.M w.U := by
  have p := opt w.M
  rwa [show cdH w.M = w.M from d.hm, d.km, d.md] at p

private theorem Data.nopt (d : Data w) : Opt w.N (mass w.D) w.N w.W := by
  have p := opt w.N
  rwa [show cdH w.N = w.N from d.hn, d.kn, (mass_iso w.iso.some).symm.trans d.md] at p

private theorem Data.dopt (d : Data w) : Opt w.D (mass w.D) w.D w.SD := by
  have p := opt w.D
  rwa [show cdH w.D = w.D from d.hd, d.kd] at p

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
      _ = (g * ⁅g,u⁆ * g⁻¹) * ⁅g,u⁆ := by
        simp only [commutatorElement_def,pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      _ = 1 := by rw [fixed, ← pow_two, h]
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

-- The even subgroup of N has precisely UW as its dual.
private theorem cyclic_pair (d : Data w) (c : w.Branch 1 1) :
    ∃ E, w.D < E ∧ E < w.N ∧ Opt w.N (mass w.D) E (w.U ⊔ w.W) := by
  obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨t, ht, ht2⟩ := w.square_outside c.full
  have odd : f t ^ 2 ≠ 1 := by rw [← map_pow]; exact mt (ker _).mp ht2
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
          rwa [inf_assoc A w.D, inf_assoc Y w.D, inf_eq_right.mpr d.dopt.right]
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

variable {A B' H J T V L F : Subgroup P} {m : ℕ}

private theorem prod_card (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V) :
    Nat.card ↥(A ⊔ H) * Nat.card ↥(A ⊓ H) = Nat.card A * Nat.card H := by
  refine le_antisymm ?_ (card_join A H)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.card_pos (α := T))
    (Nat.card_pos (α := V)))
  refine (Nat.mul_le_mul_left _ (card_join T V)).trans ?_
  rw [mul_mul_mul_comm (Nat.card A), p.eq, q.eq]
  conv_rhs => lhs; rw [← (p.join q b).eq]
  conv_rhs => rhs; rw [← (p.flip.join q.flip b).eq]
  exact le_of_eq (by ac_rfl)

private theorem prod_idx (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V) :
    H.relIndex (A ⊔ H) = H.relIndex A := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(A ⊓ H)))
  rw [card_rel le_sup_right, prod_card b p q, mul_assoc, mul_comm (H.relIndex A),
    card_cut, mul_comm]

private theorem product_mem (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    {z : P} (hz : z ∈ A ⊔ H) : ∃ a ∈ A, ∃ h ∈ H, a * h = z := by
  let W := A ⊔ H
  let e := inclusion (show A ≤ W from le_sup_left)
  let g : A ⧸ (H.subgroupOf A) → W ⧸ (H.subgroupOf W) :=
    Quotient.lift (fun a : A => (e a : W ⧸ (H.subgroupOf W)))
      (by
        intro a a' h
        have t := QuotientGroup.eq.mp (show (a : A ⧸ (H.subgroupOf A)) = a' from Quotient.sound h)
        exact QuotientGroup.eq.mpr t)
  have inj : Function.Injective g := by
    rintro ⟨a⟩ ⟨a'⟩ h
    have t := QuotientGroup.eq.mp (show (e a : W ⧸ (H.subgroupOf W)) = e a' from h)
    exact QuotientGroup.eq.mpr t
  have sz : Nat.card (W ⧸ (H.subgroupOf W)) = Nat.card (A ⧸ (H.subgroupOf A)) := by
    rw [← index_eq_card, ← index_eq_card]
    exact prod_idx b p q
  letI := Fintype.ofFinite (W ⧸ (H.subgroupOf W))
  letI := Fintype.ofFinite (A ⧸ (H.subgroupOf A))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at sz
  let k := Fintype.equivOfCardEq sz
  obtain ⟨⟨a⟩,h⟩ := Finite.surjective_of_injective (k.injective.comp inj)
    (k ((⟨z,hz⟩ : W) : W ⧸ (H.subgroupOf W)))
  have ha := k.injective h
  have t := QuotientGroup.eq.mp (show (e a : W ⧸ (H.subgroupOf W)) = (⟨z,hz⟩ : W) from ha)
  exact ⟨a, a.property, (a : P)⁻¹ * z, t, mul_inv_cancel_left _ _⟩

private theorem transpose_label (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V) :
    ⁅A,T ⊔ V⁆ = ⁅A ⊔ H,V⁆ := by
  have a : ⁅A ⊔ H,V⁆ = ⁅A,V⁆ := by
    apply same_comm le_sup_left
    intro z hz
    obtain ⟨i,hi,j,hj,rfl⟩ := product_mem b p q hz
    exact ⟨_, hi, _, q.flip.cent hj, rfl⟩
  rw [a, commutator_comm, commutator_comm A, sup_comm T V]
  apply same_comm le_sup_left
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := product_mem b q.flip p.flip hz
  exact ⟨_, hi, _, p.cent hj, rfl⟩

-- L3 §1. A path adds an arbitrary weight of the actual commutator
-- subgroup on each cover. Transposition makes this independent of the path.
private def Cover (X : Subgroup P) (m : ℕ) (A H : Subgroup P) :=
  A < H ∧ ∀ ⦃J F⦄, Opt X m J F → A < J → J ≤ H → J = H

private theorem cross (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (e : Cover X m H (A ⊔ H)) : Cover X m (A ⊓ H) A := by
  refine ⟨⟨inf_le_left, fun l => e.1.not_ge (sup_le (l.trans inf_le_right) le_rfl)⟩,
    fun J F r i j => ?_⟩
  have u := e.2 (r.join q b) ⟨le_sup_right, fun h => i.not_ge
    (le_inf j (le_sup_left.trans h))⟩ (sup_le_sup_right j H)
  have k := prod_card b r q
  rw [u, show J ⊓ H = A ⊓ H from
    le_antisymm (inf_le_inf_right _ j) (le_inf i.le inf_le_right)] at k
  exact eq_of_le_of_card_ge j (Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((prod_card b p q).symm.trans k)).le

private theorem below (p : Opt X m A T) (q : Opt X m H V) (l : A < H) :
    ∃ J F, Opt X m J F ∧ A ≤ J ∧ Cover X m J H := by
  let S := {J : Subgroup P // A ≤ J ∧ J < H ∧ ∃ F, Opt X m J F}
  have : Nonempty S := ⟨⟨A,le_rfl,l,T,p⟩⟩
  obtain ⟨⟨J,j,k,F,r⟩,u⟩ := Finite.exists_max (fun Y : S => Nat.card Y.val)
  refine ⟨J,F,r,j,k,fun Y Z s i a => ?_⟩
  exact a.eq_or_lt.resolve_right fun hy => (card_strict i).not_ge (u ⟨Y,j.trans i.le,hy,Z,s⟩)

private inductive Path (X : Subgroup P) (m : ℕ) (A : Subgroup P)
    (f : Subgroup P → ℕ) : Subgroup P → ℕ → Prop where
  | nil : Path X m A f A 0
  | step {J F H V n} (u : Path X m A f J n) (p : Opt X m J F)
      (q : Opt X m H V) (i : Cover X m J H) :
      Path X m A f H (n + f ⁅H,F⁆)

variable {f : Subgroup P → ℕ} {i j : ℕ}

private theorem path_ex {H V : Subgroup P} (p : Opt X m A T) (q : Opt X m H V) (l : A ≤ H)
    (f : Subgroup P → ℕ) : ∃ i, Path X m A f H i := by
  rcases l.eq_or_lt with h | h
  · subst H; exact ⟨0,.nil⟩
  obtain ⟨J,F,r,j,k⟩ := below p q h
  obtain ⟨n,t⟩ := path_ex p r j f
  exact ⟨_,.step t r q k⟩
termination_by Nat.card H
decreasing_by exact card_strict k.1

private theorem Path.le (p : Path X m A f H i) : A ≤ H := by
  induction p with
  | nil => exact le_rfl
  | step _ _ _ e h => exact h.trans e.1.le

private theorem path_unique {H : Subgroup P} {i j : ℕ} (b : Bound X m) (p : Opt X m A T)
    (u : Path X m A f H i) (v : Path X m A f H j) : i = j := by
  induction H using WellFoundedLT.induction generalizing i j with
  | ind H ih =>
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | step r _ _ e => exact (e.1.not_ge r.le).elim
  | @step J F _ _ n r s t h =>
    cases v with
    | nil => exact (h.1.not_ge r.le).elim
    | @step L Z _ _ k l y z g =>
      by_cases e : J = L
      · subst L
        have eq := le_antisymm (O4.Small.reverse y s b le_rfl) (O4.Small.reverse s y b le_rfl)
        rw [eq, ih J h.1 r l]
      have sup : J ⊔ L = H := h.2 (s.join y b)
        ⟨le_sup_left, fun le => h.1.ne (g.2 s (lt_of_le_of_ne
          (le_sup_right.trans le) (Ne.symm e)) h.1.le)⟩ (sup_le h.1.le g.1.le)
      have hi : Cover X m (J ⊓ L) J := cross b s y (by rw [sup]; exact g)
      have gi : Cover X m (J ⊓ L) L := by
        rw [inf_comm]
        exact cross b y s (by rw [sup_comm,sup]; exact h)
      have q := (s.flip.join y.flip b).flip
      obtain ⟨a,w⟩ := path_ex p q (le_inf r.le l.le) f
      have h1 := ih J h.1 r (w.step q s hi)
      have h2 := ih L g.1 l (w.step q y gi)
      have j1 := transpose_label b s y
      have j2 := transpose_label b y s
      rw [sup] at j1
      rw [sup_comm L J, sup, sup_comm Z F] at j2
      rw [h1,h2,j1,j2]; omega

private theorem Path.append (v : Path X m H f J j) (u : Path X m A f H i) :
    Path X m A f J (i+j) := by
  induction v with
  | nil => exact u
  | step _ p q h ih => rw [← Nat.add_assoc]; exact ih.step p q h

private theorem uniq (b : Bound X m) (p : Opt X m A T) (q : Opt X m A V) :
    T = V :=
  le_antisymm (O4.Small.reverse q p b le_rfl) (O4.Small.reverse p q b le_rfl)

private theorem rev_lt (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (i : A < H) : V < T :=
  ⟨O4.Small.reverse p q b i.le, fun k => i.not_ge (O4.Small.reverse p.flip q.flip b k)⟩

private theorem Cover.dual (h : Cover X m A H) (b : Bound X m) (p : Opt X m A T)
    (q : Opt X m H V) : Cover X m V T := by
  refine ⟨rev_lt b p q h.1, fun J F r i l => uniq b r.flip ?_⟩
  obtain e | e := (O4.Small.reverse r p.flip b l).eq_or_lt
  · rwa [← e]
  have lt := rev_lt b q.flip r i
  exact (lt.ne (h.2 r.flip e lt.le)).elim

private theorem Path.dual (u : Path X m A f H i) (b : Bound X m)
    (p : Opt X m A T) (q : Opt X m H V) : Path X m V f T i := by
  induction u generalizing V with
  | nil => rw [uniq b p q]; exact .nil
  | @step J F H Z n _ r s e ih =>
    rw [uniq b q s, commutator_comm H, add_comm]
    have v := Path.nil.step s.flip r.flip (e.dual b r s) (f := f)
    rw [zero_add] at v
    exact (ih r).append v

private theorem Cover.up (h : Cover Y m A H) (b : Bound X m) (sub : Y ≤ X)
    (p : Opt Y m A T) (q : Opt Y m H V) : Cover X m A H := by
  refine ⟨h.1, fun J F r i l => h.2 (O4.Small.rest r (l.trans q.left)
    ((O4.Small.reverse (p.enlarge sub) r b i.le).trans p.right)) i l⟩

private theorem Path.up (u : Path Y m A f H i) (b : Bound X m) (sub : Y ≤ X) :
    Path X m A f H i := by
  induction u with
  | nil => exact .nil
  | step _ p q h ih => exact ih.step (p.enlarge sub) (q.enlarge sub) (h.up b sub p q)

private theorem Cover.two (l : A ≤ H) (e : Nat.card A * 2 = Nat.card H) :
    Cover X m A H := by
  have : 0 < Nat.card A := Nat.card_pos
  refine ⟨lt_of_le_of_ne l (fun he => ?_), fun J F _ i j => eq_of_le_of_card_ge j ?_⟩
  · rw [he] at this e
    omega
  · rw [← e,mul_comm]; exact twice i

private def count (X : Subgroup P) (m : ℕ) (f : Subgroup P → ℕ) (A H : Subgroup P) : ℕ :=
  by classical exact if h : ∃ n, Path X m A f H n then h.choose else 0

private theorem Path.count_eq (u : Path X m A f H i) (b : Bound X m) (p : Opt X m A T) :
    count X m f A H = i := by
  rw [count, dif_pos (show ∃ n, Path X m A f H n from ⟨i,u⟩)]
  exact path_unique b p (Exists.choose_spec _) u

private theorem counted (b : Bound X m) (p : Opt X m A T)
    (q : Opt X m H V) (l : A ≤ H) (f : Subgroup P → ℕ) :
    Path X m A f H (count X m f A H) := by
  obtain ⟨n,u⟩ := path_ex p q l f
  rwa [u.count_eq b p]

private theorem extend (b : Bound X m) (p : Opt X m X V)
    (q : Opt Y m Y L) (sub : Y ≤ X) (u : Path X m Y f X i) (c : Bound Y m) :
    count X m f V X = count Y m f L Y + 2*i := by
  have k := counted c q.flip q q.right f
  have v := u.dual b (q.enlarge sub) p
  rw [((u.append ((k.up b sub).append v))).count_eq b p.flip]
  omega

private theorem send_iff (e : X ≃* Y) (a : X) :
    (e a : P) ∈ send e A ↔ (a : P) ∈ A := by
  refine ⟨?_,fun h => ⟨a,h,rfl⟩⟩
  rintro ⟨x,hx,he⟩
  have h : x = a := e.injective (Subtype.ext he)
  exact h ▸ (show (x : P) ∈ A from hx)

private theorem send_inv (e : X ≃* Y) (l : A ≤ X) : send e.symm (send e A) = A := by
  ext x
  refine ⟨?_, fun h => ⟨e ⟨_,l h⟩,⟨⟨_,l h⟩, h, rfl⟩,
    congrArg Subtype.val (e.symm_apply_apply _)⟩⟩
  rintro ⟨y,hy,rfl⟩
  exact (send_iff e (e.symm y)).mp (by rw [e.apply_symm_apply]; exact hy)

private theorem send_le (e : X ≃* Y) (l : A ≤ H) :
    send e A ≤ send e H := map_mono (subgroupOf_mono _ l)

private theorem send_lt (e : X ≃* Y) (l : A < H) (a : H ≤ X) :
    send e A < send e H := by
  refine ⟨send_le e l.le, fun h => l.not_ge ?_⟩
  have u := send_le e.symm h
  rwa [send_inv e a,send_inv e (l.le.trans a)] at u

private theorem Cover.send (e : X ≃* Y) (p : Opt X m A T)
    (q : Opt X m H V) (h : Cover X m A H) :
    Cover Y m (L10.send e A) (L10.send e H) := by
  refine ⟨send_lt e h.1 q.left, fun J F r i l => ?_⟩
  have a := send_lt e.symm i r.left
  have d := send_le e.symm l
  rw [send_inv e p.left] at a
  rw [send_inv e q.left] at d
  rw [← h.2 (r.send e.symm) a d]
  exact (send_inv e.symm r.left).symm

private theorem self_le (X : Subgroup P) : ⁅X,X⁆ ≤ X := by
  apply commutator_le.mpr
  intro x hx y hy
  rw [commutatorElement_def]
  exact X.mul_mem (X.mul_mem (X.mul_mem hx hy) (X.inv_mem hx)) (X.inv_mem hy)

private theorem send_comm (e : X ≃* Y) (a : A ≤ X) (t : T ≤ X) :
    send e ⁅A,T⁆ = ⁅send e A,send e T⁆ := by
  unfold send
  rw [← map_commutator]
  have k : ⁅A,T⁆ ≤ X := (commutator_mono a t).trans (self_le _)
  congr 1
  apply map_injective X.subtype_injective
  rw [map_subgroupOf_eq_of_le k,map_commutator,map_subgroupOf_eq_of_le a,map_subgroupOf_eq_of_le t]

private theorem Path.send (e : X ≃* Y) {g : Subgroup P → ℕ}
    (h : ∀ L, L ≤ X → g (L10.send e L) = f L) (u : Path X m A f H i) :
    Path Y m (L10.send e A) g (L10.send e H) i := by
  induction u with
  | nil => exact .nil
  | @step J F H V n _ r s i ih =>
    have a := ih.step (r.send e) (s.send e) (i.send e r s)
    rwa [← send_comm e s.left r.right, h _ ((commutator_mono s.left r.right).trans
      (self_le _))] at a

-- Count every nonidentity element of the label. This avoids having to
-- exclude large covers before comparing the two outer increments.
private def hit (a : P) (H : Subgroup P) : ℕ := by
  classical exact if a ∈ H ∧ a ≠ 1 then 1 else 0

private def mult (X : Subgroup P) (a : P) := count X (mass X) (hit a) (cdK X) (cdH X)

private theorem mult_iso (e : X ≃* Y) (a : X) :
    mult X a = mult Y (e a) := by
  classical
  have t := counted (bd X) (opt X).flip (opt X) (kh X) (hit a.val)
  have h (L : Subgroup P) (_ : L ≤ X) : hit (e a : P) (send e L) = hit a.val L := by
    have u : (e a : P) = 1 ↔ a.val = 1 := by
      exact ⟨fun ha => congrArg Subtype.val (e.map_eq_one_iff.mp (Subtype.ext ha)),
        fun ha => congrArg Subtype.val (e.map_eq_one_iff.mpr (Subtype.ext ha))⟩
    unfold hit
    exact if_congr (and_congr (send_iff e a) (not_congr u)) rfl rfl
  have s := t.send e h
  have im (r : Rule) : send e (r.inside X) = r.inside Y := by
    rw [send, Rule.inside_subgroupOf, ← Subgroup.map_map, r.transport e]; rfl
  unfold cdK cdH at s
  rw [im,im] at s
  have sy : Path Y (mass Y) (cdK Y) (hit (e a : P)) (cdH Y) (mult X a) :=
    (mass_iso e) ▸ (show Path Y (mass X) (cdK Y) (hit (e a : P)) (cdH Y) (mult X a) from s)
  exact (sy.count_eq (bd Y) (opt Y).flip).symm

private theorem half (a : A < H) (h : H < X) (k : Nat.card A * 4 = Nat.card X) :
    Nat.card A * 2 = Nat.card H ∧ Nat.card H * 2 = Nat.card X := by
  have := twice a
  have := twice h
  omega

private theorem dual_idx (p : Opt X m A T) (q : Opt X m H V)
    (e : Nat.card A * 2 = Nat.card H) : Nat.card V * 2 = Nat.card T := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
  rw [← mul_assoc, mul_right_comm, e,q.eq,p.eq]

private theorem inv_pair (p : Opt X m A T) (q : Opt X m H V)
    (e : Nat.card A * 2 = Nat.card H) (b : Bound X m) (a : A ≤ H) :
    A.relIndex H = 2 ∧ V.relIndex T = 2 := by
  exact ⟨Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_rel a).trans e.symm),
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_rel (O4.Small.reverse p q b a)).trans
      (dual_idx p q e).symm)⟩

private theorem drop_factor {x y t : P} (h : x⁻¹*y ∈ centralizer ({t} : Set P)) :
    ⁅y,t⁆ = ⁅x,t⁆ := by
  have a : Commute (x⁻¹*y) t := mem_centralizer_singleton_iff.mp h
  calc
    _ = x * ((x⁻¹*y) * t) * (x⁻¹*y)⁻¹ * x⁻¹ * t⁻¹ := by rw [commutatorElement_def]; group
    _ = ⁅x,t⁆ := by rw [a.eq,commutatorElement_def]; group

private theorem outer (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (a : A ≤ H) (e : Nat.card A * 2 = Nat.card H) (sub : T ≤ w.SD)
    {y x : P} (hy : y ∈ H) (yn : y ∉ A) (hx : x ∈ T) (xn : x ∉ V) :
    ⁅y,x⁆ ≠ 1 ∧ (∀ z, z ∈ ⁅H,T⁆ ↔ z = 1 ∨ z = ⁅y,x⁆) := by
  obtain ⟨k,j⟩ := inv_pair p q e b a
  have sq : ⁅y,x⁆ ^ 2 = 1 := (mem_B.mp (w.SD.mul_mem
    ((centerRule.inside_normal w.D).conj_mem _ (sub hx) y) (w.SD.inv_mem (sub hx)))).2.1
  let L : Subgroup P :=
    { carrier := {z | z = 1 ∨ z = ⁅y,x⁆}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [← pow_two,sq]
      inv_mem' := by
        rintro _ (rfl|rfl)
        · exact Or.inl inv_one
        exact Or.inr (inv_eq_of_mul_eq_one_right (by rwa [← pow_two])) }
  have le : ⁅H,T⁆ ≤ L := by
    apply commutator_le.mpr
    intro g hg t ht
    by_cases ga : g ∈ A
    · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (p.cent ht) _ ga))
    by_cases tv : t ∈ V
    · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (q.cent tv) _ hg))
    have dg : y⁻¹*g ∈ A := by
      simpa using O4.twoCoset k (H.inv_mem hy) (H.inv_mem hg)
        (mt inv_mem_iff.mp yn) (mt inv_mem_iff.mp ga)
    have dt : x⁻¹*t ∈ V := by
      simpa using O4.twoCoset j (T.inv_mem hx) (T.inv_mem ht)
        (mt inv_mem_iff.mp xn) (mt inv_mem_iff.mp tv)
    refine Or.inr ((drop_factor (x := y) (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (p.cent ht) _ dg))).trans ?_)
    have h := drop_factor (x := x) (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (q.cent dt) _ hy).symm)
    simpa only [commutatorElement_inv] using congrArg Inv.inv h
  refine ⟨fun bad => ?_, fun z => ⟨fun hz => le hz, ?_⟩⟩
  · have ce : H ≤ C T := by
      apply commutator_eq_bot_iff_le_centralizer.mp
      exact le_bot_iff.mp (le.trans (fun z hz => mem_bot.mpr
        (hz.elim id fun e => e.trans bad)))
    have k := b (show Pair X H T from ⟨q.left,p.right,le_centralizer_iff.mp ce⟩)
    rw [← p.eq] at k
    exact yn (eq_of_le_of_card_ge a (Nat.le_of_mul_le_mul_right k Nat.card_pos) ▸ hy)
  · rintro (rfl|rfl)
    · exact one_mem _
    exact commutator_mem_commutator hy hx

open scoped Classical

private theorem singleton_hit {a : P} (h : a ≠ 1)
    (e : ∀ z, z ∈ H ↔ z = 1 ∨ z = a) (z : P) :
    hit z H = if z = a then 1 else 0 := by
  classical
  by_cases eq : z = a
  · subst z; simp [hit,e,h]
  simp [hit,e,eq]

private theorem Data.dm (d : Data w) : Nat.card w.D * 4 = Nat.card w.M := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := w.U))
  rw [mul_assoc, mul_comm 4, ← d.idx, card_rel d.uw, d.dopt.eq,d.mopt.eq]

private theorem Data.dn (d : Data w) : Nat.card w.D * 4 = Nat.card w.N :=
  d.dm.trans (Nat.card_congr w.iso.some.toEquiv)

private theorem up2 (b : Bound X m) (p : Opt X m X V) (q : Opt Y m Y L)
    (h : Opt X m H T) (i : Y < H) (j : H < X) (k : Nat.card Y * 4 = Nat.card X)
    (x : X = cdH X) (v : V = cdK X) (y : Y = cdH Y) (l : L = cdK Y) (z : P) :
    mult X z = mult Y z + 2 * (hit z ⁅H,L⁆ + hit z ⁅X,T⁆) := by
  obtain ⟨r,s⟩ := half i j k
  have u := Path.nil.step (q.enlarge (i.le.trans j.le)) h (Cover.two i.le r) (f := hit z)
  have f := u.step h p (Cover.two j.le s)
  have mx : mass X = m := by rw [mass, ← x, ← v,p.eq]
  have my : mass Y = m := by rw [mass, ← y, ← l,q.eq]
  unfold mult
  rw [mx,my,← x,← v,← y,← l]
  rw [zero_add] at f
  exact extend b p q (i.le.trans j.le) f (my ▸ bd Y)

private theorem n_inc (d : Data w) (c : w.Branch 1 1) :
    ∃ a : P, a ≠ 1 ∧ (∀ z : P, mult w.N z = mult w.D z + if z = a then 4 else 0) ∧
      ∃ x ∈ w.SD, ∃ t ∈ w.N, ⁅t,x⁆ ∈ w.SD ∧ ⁅t,⁅t,x⁆⁆ = a := by
  classical
  obtain ⟨H,i,j,p⟩ := cyclic_pair d c
  obtain ⟨r,s⟩ := half i j d.dn
  let V := w.U ⊔ w.W
  have sub : V ≤ w.SD := sup_le d.uw d.ww
  have q := d.dopt.enlarge (show w.D ≤ w.N from inf_le_right)
  obtain ⟨k,l⟩ := inv_pair q p r d.nb i.le
  obtain ⟨t,ht,out⟩ := w.square_outside c.full
  have tn : t ∉ H := by
    intro h
    by_cases u : t ∈ w.D
    · exact out (w.M.pow_mem u.1 _)
    have g := O4.twoCoset k h (H.inv_mem h) u (mt inv_mem_iff.mp u)
    rw [inv_inv, ← pow_two] at g
    exact out g.1
  have t2 : t^2 ∈ H := by
    simpa [pow_two] using O4.twoCoset (inv_pair p d.nopt s d.nb j.le).1
      ht (w.N.inv_mem ht) tn (mt inv_mem_iff.mp tn)
  obtain ⟨x,hx,xn⟩ := SetLike.exists_of_lt (rev_lt d.nb q p i)
  obtain ⟨non,eq⟩ := outer d.nb q p i.le r (show w.SD ≤ w.SD from le_rfl)
    t2 (fun h => out h.1) hx xn
  have cy : ⁅t,x⁆ ∈ V := by
    have sn : w.SD.Normal := centerRule.inside_normal _
    have h : V.Normal := by
      have : w.U.Normal := centerRule.inside_normal _
      have : w.W.Normal := centerRule.inside_normal _
      exact inferInstanceAs (w.U ⊔ w.W : Subgroup P).Normal
    have y : t*x*t⁻¹ ∉ V := by
      intro u
      exact xn (by simpa [mul_assoc] using h.conj_mem _ u t⁻¹)
    exact O4.twoCoset l (sn.conj_mem _ hx t) hx y xn
  have eq' : ⁅t,⁅t,x⁆⁆ = ⁅t^2,x⁆ := by
    have sy : ⁅t,x⁆⁻¹ = ⁅t,x⁆ := inv_eq_of_mul_eq_one_right
      (by rw [← pow_two]; exact (mem_B.mp (sub cy)).2.1)
    calc
      _ = t * ⁅t,x⁆ * t⁻¹ * ⁅t,x⁆ := by rw [commutatorElement_def t ⁅t,x⁆,sy]
      _ = _ := by
        simp only [commutatorElement_def,pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have yw : ⁅t,x⁆ ∉ w.W := by
    intro y
    exact non (eq'.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (d.nopt.cent y) _ ht)))
  obtain ⟨non',eq2⟩ := outer d.nb p d.nopt j.le s sub ht tn cy yw
  rw [eq'] at non' eq2
  refine ⟨_,non,fun z => ?_,x,hx,t,ht,sub cy,eq'⟩
  rw [up2 d.nb d.nopt d.dopt p i j d.dn d.hn.symm d.kn.symm d.hd.symm d.kd.symm,
    singleton_hit non eq z,singleton_hit non' eq2 z]
  split <;> omega

private theorem Data.gopt (d : Data w) (g : w.Intermediate H) :
    Opt H (mass w.D) H w.R := by
  have q := opt H
  rwa [d.hg H g, d.kg H g, d.mg H g] at q

private theorem g_inc (d : Data w) {G : Subgroup P} (g : w.Intermediate G)
    {y x : P} (hy : y ∈ G) (yn : y ∉ w.N) (hx : x ∈ w.W) (xn : x ∉ w.R) :
    ⁅y,x⁆ ≠ 1 ∧ ∀ z : P, mult G z = mult w.N z + if z = ⁅y,x⁆ then 2 else 0 := by
  have b : Bound G (mass w.D) := d.mg _ g ▸ bd G
  have m := d.gopt g
  have n := d.nopt.enlarge g.1.le
  have e : Nat.card w.N * 2 = Nat.card G := by rw [← (w.index_line g).1]; exact card_rel g.1.le
  obtain ⟨a,t⟩ := outer b n m g.1.le e d.ww hy yn hx xn
  refine ⟨a,fun z => ?_⟩
  have u := extend b m d.nopt g.1.le
    (Path.nil.step n m (Cover.two g.1.le e) (f := hit z)) d.nb
  unfold mult
  rw [d.hg _ g,d.kg _ g,d.mg _ g,show cdH w.N = w.N from d.hn,d.kn,(mass_iso w.iso.some).symm.trans d.md,
    u,singleton_hit a t z]
  split <;> omega

private theorem m_inc (d : Data w) (c : w.Branch 1 1) :
    ∃ y ∈ w.M, y ∉ w.N ∧ ∃ x ∈ w.W, x ∉ w.R ∧ ∃ a : P,
      a ≠ 1 ∧ ∀ z : P, mult w.M z = mult w.D z + (if z = ⁅y,x⁆ then 2 else 0)
        + if z = a then 2 else 0 := by
  obtain ⟨H,T,i,j,p⟩ := rank_one d c
  have q := d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)
  obtain ⟨r,s⟩ := half i j d.dm
  obtain ⟨y,hy,yc⟩ := SetLike.exists_of_lt i
  obtain ⟨x,hx,xc⟩ := SetLike.exists_of_lt (show w.R < w.W from
    ⟨d.rwle,fun l => by have u := d.rw'; rw [relIndex_eq_one.mpr l] at u; contradiction⟩)
  have yn : y ∉ w.N := fun h => yc ⟨p.left hy,h⟩
  obtain ⟨G,g,yg⟩ := w.covered y
  have xt : x ∉ T := fun h => (g_inc d g yg yn hx xc).1
    (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (p.cent h) _ hy))
  obtain ⟨u,t⟩ := outer d.mb q p i.le r le_rfl hy yc (d.ww hx) xt
  obtain ⟨v,hv,vc⟩ := SetLike.exists_of_lt j
  obtain ⟨a,ha,ac⟩ := SetLike.exists_of_lt (rev_lt d.mb p d.mopt j)
  obtain ⟨u',t'⟩ := outer d.mb p d.mopt j.le s (O4.Small.reverse q p d.mb i.le)
    hv vc ha ac
  refine ⟨y,p.left hy,yn,x,hx,xc,_,u',fun z => ?_⟩
  rw [up2 d.mb d.mopt d.dopt p i j d.dm d.hm.symm d.km.symm d.hd.symm d.kd.symm,
    singleton_hit u t z,singleton_hit u' t' z]
  split_ifs <;> omega

private theorem Path.zero {a : P} (u : Path X m A (hit a) H i) (h : a ∉ X) :
    i = 0 := by
  induction u with
  | nil => rfl
  | @step J F H V n _ p q l ih =>
    have t : a ∉ ⁅H,F⁆ := fun k => h ((commutator_mono q.left p.right).trans (self_le X) k)
    simp [hit,t,ih]

private theorem outside {a : P} (h : a ∉ X) : mult X a = 0 :=
  (counted (bd X) (opt X).flip (opt X) (kh X) (hit a)).zero h

private theorem hist_iso [Fintype P] (e : X ≃* Y) (g : ℕ → ℕ) (g0 : g 0 = 0) :
    ∑ z : P, g (mult X z) = ∑ z : P, g (mult Y z) := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have sum (H : Subgroup P) [Fintype H] :
      ∑ z : P, g (mult H z) = ∑ z : H, g (mult H z.val) := by
    let s := Finset.univ.image (fun a : H => a.val)
    have sub : s ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset sub (f := fun z => g (mult H z)) (by
      intro z _ zn
      have o : z ∉ H := fun hz => zn (Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_univ _,rfl⟩)
      rw [outside o,g0])]
    exact Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
  rw [sum X,sum Y]
  exact Fintype.sum_equiv e.toEquiv _ _ fun a => congrArg g (mult_iso e a)

private theorem sum_delta [Fintype P] (f : P → ℕ) (x : P) (n : ℕ) :
    ∑ z : P, (f z + if z = x then n else 0)^2 =
      (∑ z : P, (f z)^2) + (2*n*f x+n^2) := by
  calc
    _ = ∑ z : P, ((f z)^2 + if z = x then (2*n*f x+n^2) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z = x
      · subst z; simp; ring
      simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem g_uniform (d : Data w) {x y z : P}
    (hx : x ∈ w.W) (xn : x ∉ w.R) (yn : y ∉ w.N) (zn : z ∉ w.N) :
    mult w.N ⁅y,x⁆ = mult w.N ⁅z,x⁆ := by
  letI := Fintype.ofFinite P
  obtain ⟨G,g,gy⟩ := w.covered y
  obtain ⟨H,h,hz⟩ := w.covered z
  have eq := hist_iso (w.overIso _ _ g.1 g.2 h.1 h.2).some (fun n => n^2) (by decide)
  simp only [(g_inc d g gy yn hx xn).2,(g_inc d h hz zn hx xn).2] at eq
  rw [sum_delta,sum_delta] at eq
  omega

private theorem sum_change [Fintype P] (f : P → ℕ) (g : ℕ → ℕ) (x : P) (n : ℕ) :
    (∑ z : P, g (f z + if z = x then n else 0)) + g (f x) =
      (∑ z : P, g (f z)) + g (f x+n) := by
  have h : ∀ z : P, g (f z + if z = x then n else 0) + (if z = x then g (f x) else 0) =
      g (f z) + (if z = x then g (f x+n) else 0) := by
    intro z
    by_cases e : z = x
    · subst z; simp [add_comm]
    simp [e]
  simpa [Finset.sum_add_distrib] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => h z)

private theorem two_line_absurd [Fintype P] (w : Witness P) (z a e : P) (ne : z ≠ a)
    (hm : ∀ x, mult w.M x = mult w.D x + (if x = z then 2 else 0)
      + if x = a then 2 else 0)
    (hn : ∀ x, mult w.N x = mult w.D x + if x = e then 4 else 0)
    (eq : mult w.N z = mult w.N a) : False := by
  let g := fun n : ℕ => n % 4
  have t := hist_iso w.iso.some g rfl
  simp only [hm,hn] at t eq
  have h := sum_change (fun x => mult w.D x + if x = z then 2 else 0) g a 2
  simp only [if_neg ne.symm, add_zero] at h
  have i := sum_change (mult w.D) g z 2
  have j := sum_change (mult w.D) g e 4
  dsimp only [g] at t h i j
  split_ifs at eq <;> omega

private def colourSpan (X : Subgroup P) (f : ℕ → Prop) :=
  closure {z : P | z ∈ X ∧ f (mult X z)}

private theorem span_le (X : Subgroup P) (f : ℕ → Prop) : colourSpan X f ≤ X := by
  rw [colourSpan, closure_le]
  exact fun _ h => h.1

private theorem span_map (e : X ≃* Y) (f : ℕ → Prop) :
    send e (colourSpan X f) ≤ colourSpan Y f := by
  have equ : colourSpan X f = (closure {x : X | f (mult X x.val)}).map X.subtype := by
    unfold colourSpan
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩, by rintro ⟨a,h,rfl⟩; exact ⟨a.property,h⟩⟩
  have back (H : Subgroup X) : (H.map X.subtype).subgroupOf X = H := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      exact X.subtype_injective e ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  rw [send,equ,back,MonoidHom.map_closure]
  rw [colourSpan, closure_le]
  rintro _ ⟨x,h,rfl⟩
  apply Subgroup.subset_closure
  exact ⟨(e x).property, (mult_iso e x) ▸ (show f (mult X x.val) from h)⟩

private theorem span_descent (c : w.Branch 1 1) (f : ℕ → Prop)
    (hm : colourSpan w.M f = colourSpan w.N f)
    (hg : ∀ G, w.Intermediate G → colourSpan G f = colourSpan w.N f) :
    colourSpan w.N f = ⊥ := by
  by_contra hne
  let J := colourSpan w.N f
  have jn := span_le w.N f
  have jm := hm.ge.trans (span_le w.M f)
  have : J.Normal := by
    constructor
    intro y hy g
    let e : w.N ≃* w.N := MulAut.conjNormal g
    exact span_map e f ⟨⟨y,jn hy⟩,hy,MulAut.conjNormal_apply g _⟩
  let π := QuotientGroup.mk' J
  have liftIso {X Y : Subgroup P} (e : X ≃* Y)
      (x : colourSpan X f = J) (y : colourSpan Y f = J) :
      Nonempty (X.map π ≃* Y.map π) := by
    have eq : (J.subgroupOf X).map e.toMonoidHom = J.subgroupOf Y := by
      have t := span_map e f
      have r := span_map e.symm f
      rw [x,y] at t r
      refine le_antisymm ?_ ?_
      · rintro _ ⟨a,h,rfl⟩
        exact t ⟨a,h,rfl⟩
      intro a h
      exact ⟨e.symm a,r ⟨a,h,rfl⟩,e.apply_symm_apply a⟩
    exact ⟨(Rule.quotientImage J X).symm.trans
      ((QuotientGroup.congr _ _ e eq).trans (Rule.quotientImage J Y))⟩
  have hf := QuotientGroup.mk'_surjective J
  have lift (G : Subgroup (P ⧸ J)) (a : w.N.map π < G) (b : G < ⊤) :
      w.Intermediate (G.comap π) := by
    have lo := (comap_lt_comap_of_surjective hf).mpr a
    have hi := (comap_lt_comap_of_surjective hf).mpr b
    rw [comap_map_eq_self (show π.ker ≤ w.N by rw [QuotientGroup.ker_mk']; exact jn)] at lo
    rw [comap_top] at hi
    exact ⟨lo,hi⟩
  have hlt : Nat.card (P ⧸ J) < Nat.card P := by
    rw [← index_eq_card, ← J.card_mul_index]
    exact lt_mul_of_one_lt_left (by rw [index_eq_card]; exact Nat.card_pos)
      ((J.one_lt_card_iff_ne_bot).mpr hne)
  refine c.minimal (P ⧸ J) hlt
    { M := w.M.map π
      N := w.N.map π
      normalM := w.normalM.map π hf
      normalN := w.normalN.map π hf
      two := w.two.to_quotient J
      iso := liftIso w.iso.some hm rfl
      cyclic := ⟨(QuotientGroup.quotientQuotientEquivQuotient J w.M jm).trans w.cyclic.some⟩
      klein := ⟨(QuotientGroup.quotientQuotientEquivQuotient J w.N jn).trans w.klein.some⟩
      overIso := ?_ }
  intro G H a b d e
  have g := lift G a b
  have h := lift H d e
  have i := liftIso (w.overIso _ _ g.1 g.2 h.1 h.2).some (hg _ g) (hg _ h)
  rwa [map_comap_eq_self_of_surjective hf,map_comap_eq_self_of_surjective hf] at i

private theorem span_eq {g : ℕ → Prop} (g0 : ¬ g 0)
    (eq : ∀ z, g (mult X z) ↔ g (mult Y z)) :
    colourSpan X g = colourSpan Y g := by
  unfold colourSpan
  congr 1
  ext z
  have l : g (mult X z) → z ∈ X := fun h => by
    by_contra a; exact g0 (outside a ▸ h)
  have r : g (mult Y z) → z ∈ Y := fun h => by
    by_contra a; exact g0 (outside a ▸ h)
  exact ⟨fun h => ⟨r ((eq z).mp h.2),(eq z).mp h.2⟩,
    fun h => ⟨l ((eq z).mpr h.2),(eq z).mpr h.2⟩⟩

private theorem one_mult (X : Subgroup P) : mult X 1 = 0 := by
  have t := counted (bd X) (opt X).flip (opt X) (kh X) (hit 1)
  suffices ∀ {A H i}, Path X (mass X) A (hit (1 : P)) H i → i = 0 from this t
  intro A H i u
  induction u with
  | nil => rfl
  | step _ _ _ _ ih => simp [hit,ih]

private theorem desc_test (c : w.Branch 1 1) {g : ℕ → Prop} (g0 : ¬ g 0)
    (hm : ∀ z, g (mult w.M z) ↔ g (mult w.N z))
    (hg : ∀ G, w.Intermediate G → ∀ z, g (mult G z) ↔ g (mult w.N z)) :
    ∀ z, ¬ g (mult w.N z) := by
  have h := span_descent c g (span_eq g0 hm) (fun G i => span_eq g0 (hg G i))
  intro z hz
  have zn : z ∈ w.N := by
    by_contra n
    rw [outside n] at hz
    exact g0 hz
  have k : z ∈ colourSpan w.N g := subset_closure ⟨zn,hz⟩
  rw [h, mem_bot] at k
  rw [k, one_mult] at hz
  exact g0 hz

private theorem even_mult (d : Data w) (c : w.Branch 1 1) (z : P) :
    mult w.N z % 2 = 0 := by
  obtain ⟨y,_,yn,x,hx,xn,a,_,hm⟩ := m_inc d c
  obtain ⟨e,_,hn,_⟩ := n_inc d c
  by_contra h
  refine desc_test (g := fun k => k % 2 ≠ 0) c (by decide) ?_ ?_ z h
  · intro t
    rw [hm,hn]
    split_ifs <;> omega
  · intro G g t
    obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt g.1
    rw [(g_inc d g hu un hx xn).2]
    split <;> omega

private theorem no_support (d : Data w) (c : w.Branch 1 1)
    {y x : P} (yn : y ∉ w.N) (hx : x ∈ w.W) (xn : x ∉ w.R)
    (hz : 0 < mult w.N ⁅y,x⁆)
    (hm : ∀ z, 0 < mult w.M z ↔ 0 < mult w.N z) : False := by
  refine desc_test c (g := fun k => 0 < k) (by decide) hm ?_ _ hz
  intro G g t
  obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt g.1
  rw [(g_inc d g hu un hx xn).2]
  split
  · next e =>
    rw [e, ← g_uniform d hx xn yn un]
    omega
  simp

private theorem patterns (d : Data w) (c : w.Branch 1 1) {x y a e : P}
    (yn : y ∉ w.N) (hx : x ∈ w.W) (xn : x ∉ w.R)
    (hm : ∀ z, mult w.M z = mult w.D z + (if z = ⁅y,x⁆ then 2 else 0)
      + if z = a then 2 else 0)
    (hn : ∀ z, mult w.N z = mult w.D z + if z = e then 4 else 0) :
    mult w.D e = 0 ∧ e ≠ ⁅y,x⁆ ∧ e ≠ a ∧
      ((a = ⁅y,x⁆ ∧ mult w.D a = 0) ∨
       (a ≠ ⁅y,x⁆ ∧ mult w.D ⁅y,x⁆ = 0 ∧ mult w.D a = 2) ∨
       (a ≠ ⁅y,x⁆ ∧ mult w.D ⁅y,x⁆ = 2 ∧ mult w.D a = 0)) := by
  letI := Fintype.ofFinite P
  let z := ⁅y,x⁆
  let D := mult w.D
  change ∀ u, mult w.M u = D u + (if u = z then 2 else 0) + if u = a then 2 else 0 at hm
  change ∀ u, mult w.N u = D u + if u = e then 4 else 0 at hn
  have p := hist_iso w.iso.some (fun k => k^2) (by decide)
  simp only [hm,hn] at p
  rw [sum_delta (fun u => D u + if u = z then 2 else 0),sum_delta,sum_delta] at p
  let g := fun k : ℕ => if k = 0 then 0 else 1
  have q := hist_iso w.iso.some g rfl
  simp only [hm,hn] at q
  have i := sum_change D g z 2
  have j := sum_change (fun u => D u + if u = z then 2 else 0) g a 2
  have k := sum_change D g e 4
  have pos (r : ℕ) : g (r+2) = 1 := by simp [g]
  rw [pos] at i j
  rw [show g (D e + 4) = 1 by simp [g]] at k
  have de : D e = 0 := by
    by_contra ne
    rw [show g (D e) = 1 from if_neg ne] at k
    have m : D z ≠ 0 := by
      by_contra eq
      rw [eq, show g 0 = 0 by rfl] at i
      have : g (D a + if a = z then 2 else 0) ≤ 1 := by unfold g; split_ifs <;> decide
      omega
    have n : D a ≠ 0 := by
      by_cases az : a = z
      · rwa [az]
      by_contra eq
      rw [show g (D z) = 1 from if_neg m] at i
      rw [if_neg az,eq,add_zero,show g 0 = 0 by rfl] at j
      omega
    apply no_support d c yn hx xn
    · change 0 < mult w.N z; rw [hn]; omega
    intro t
    rw [hm,hn]
    split_ifs <;> subst_vars <;> omega
  have ev (u : P) : D u % 2 = 0 := by
    have h := even_mult d c u
    rw [hn] at h
    split_ifs at h <;> omega
  have az := ev a
  have zz := ev z
  have vals : (a = z ∧ D a = 0) ∨ (a ≠ z ∧ D z = 0 ∧ D a = 2) ∨
      (a ≠ z ∧ D z = 2 ∧ D a = 0) := by
    by_cases h : a = z
    · rw [if_pos h,h] at p
      exact Or.inl ⟨h,by rw [h]; omega⟩
    rw [if_neg h] at p
    by_cases v : D z = 0
    · exact .inr (.inl ⟨h,v,by omega⟩)
    exact .inr (.inr ⟨h,by omega,by omega⟩)
  have ep : e ≠ z ∧ e ≠ a := by
    have aux (ce : e = z ∨ e = a) : False := by
      apply no_support d c yn hx xn
      · change 0 < mult w.N z
        rw [hn]
        rcases ce with rfl | rfl
        · simp
        rcases vals with ⟨r,_⟩|⟨_,_,e'⟩|⟨_,e',_⟩
        · rw [r,if_pos rfl]; omega
        · omega
        · omega
      intro t
      rw [hm,hn]
      rcases ce with rfl | rfl <;>
        rcases vals with ⟨rfl,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
        split_ifs <;> subst_vars <;> first | omega | contradiction
    exact ⟨fun h => aux (.inl h), fun h => aux (.inr h)⟩
  exact ⟨de,ep.1,ep.2,vals⟩

private theorem span_eq_of_le (e : X ≃* Y) (g : ℕ → Prop)
    (l : colourSpan X g ≤ colourSpan Y g) : colourSpan X g = colourSpan Y g := by
  refine eq_of_le_of_card_ge l ?_
  rw [← send_card e.symm (span_le Y g)]
  exact card_le_of_le (span_map e.symm g)

private theorem span_mem {g : ℕ → Prop} (g0 : ¬ g 0) {z : P}
    (h : g (mult X z)) : z ∈ colourSpan X g := by
  have u : z ∈ X := by
    by_contra n
    exact g0 (outside n ▸ h)
  exact Subgroup.subset_closure ⟨u,h⟩

private theorem w_bracket (d : Data w) {x : P} (hx : x ∈ w.W) (xn : x ∉ w.R)
    (u : P) : ⁅u,x⁆ ∈ w.R := by
  have c : u*x*u⁻¹ ∉ w.R := by
    intro h
    exact xn (by simpa [mul_assoc] using (centerRule.inside_normal (⊤ : Subgroup P)).conj_mem _ h u⁻¹)
  exact O4.twoCoset d.rw' ((centerRule.inside_normal w.N).conj_mem _ hx u) hx c xn

private theorem redundant (d : Data w) (c : w.Branch 1 1) {x y a e : P}
    (yn : y ∉ w.N) (hx : x ∈ w.W) (xn : x ∉ w.R) (an : a ≠ ⁅y,x⁆)
    (hm : ∀ z, mult w.M z = mult w.D z + (if z = ⁅y,x⁆ then 2 else 0)
      + if z = a then 2 else 0)
    (hn : ∀ z, mult w.N z = mult w.D z + if z = e then 4 else 0)
    (ep : e ≠ ⁅y,x⁆) (hz : mult w.D ⁅y,x⁆ = 2) (ha : mult w.D a = 0) : False := by
  have h : mult w.N ⁅y,x⁆ = 2 := by rw [hn,if_neg ep.symm,hz]
  let g := fun k : ℕ => k = 2
  have nz : ¬ g 0 := by decide
  have old (t : P) (i : mult w.N t = 2) (n : t ≠ ⁅y,x⁆) : t ∈ colourSpan w.M g := by
    apply span_mem nz
    rw [hn] at i
    unfold g
    rw [hm,if_neg n]
    split_ifs at * <;> subst_vars <;> omega
  have z : ⁅y,x⁆ ∈ colourSpan w.M g := by
    obtain ⟨G,i,gy⟩ := w.covered y
    obtain ⟨u,_,ug⟩ := SetLike.exists_of_lt i.2
    let v := y*u⁻¹
    have vn : v ∉ w.N := fun n => ug (G.inv_mem_iff.mp
      ((G.mul_mem_cancel_left gy).mp (i.1.le n)))
    have un : u ∉ w.N := fun n => ug (i.1.le n)
    have vu : v*u = y := inv_mul_cancel_right _ _
    have eq : ⁅y,x⁆ = ⁅u,x⁆ * ⁅v,x⁆ := by
      conv_lhs => rw [← vu,commutatorElement_def]
      have ce := mem_centralizer_iff.mp (mem_B.mp (w_bracket d hx xn u)).2.2 v (mem_top _)
      calc
        _ = v * ⁅u,x⁆ * v⁻¹ * ⁅v,x⁆ := by simp only [commutatorElement_def]; group
        _ = _ := by rw [ce,mul_inv_cancel_right]
    obtain ⟨A,j,au⟩ := w.covered u
    obtain ⟨B,k,bv⟩ := w.covered v
    have nu := (g_inc d j au un hx xn).1
    have nv := (g_inc d k bv vn hx xn).1
    refine eq.symm ▸ (colourSpan w.M g).mul_mem
      (old _ ((g_uniform d hx xn un yn).trans h) ?_)
      (old _ ((g_uniform d hx xn vn yn).trans h) ?_)
    · intro l
      exact nv (mul_left_cancel (show ⁅u,x⁆ * ⁅v,x⁆ = ⁅u,x⁆ * 1 by rw [← eq,mul_one,l]))
    · intro l
      exact nu (mul_right_cancel (show ⁅u,x⁆ * ⁅v,x⁆ = 1 * ⁅v,x⁆ by rw [← eq,one_mul,l]))
  have ge : colourSpan w.N g ≤ colourSpan w.M g := by
    rw [colourSpan,closure_le]
    intro t ht
    exact (eq_or_ne t ⁅y,x⁆).elim (fun r => r.symm ▸ z) (old t ht.2)
  have eq := span_eq_of_le w.iso.some.symm g ge
  let f := fun k : ℕ => 0 < k
  have aN : a ∈ colourSpan w.N f := by
    have sub : colourSpan w.N g ≤ colourSpan w.N f := by
      rw [colourSpan,closure_le]
      intro t ht
      exact span_mem (by decide : ¬ f 0) (show 0 < mult w.N t from ht.2.symm ▸ Nat.zero_lt_succ _)
    apply sub
    rw [eq]
    exact span_mem nz (by unfold g; rw [hm,if_neg an,ha,if_pos rfl])
  have mn : colourSpan w.M f ≤ colourSpan w.N f := by
    rw [colourSpan,closure_le]
    intro t ht
    by_cases n : t = a
    · exact n.symm ▸ aN
    by_cases r : t = ⁅y,x⁆
    · subst t; exact span_mem (by decide : ¬ f 0) (by unfold f; omega)
    have p : 0 < mult w.M t := ht.2
    rw [hm,if_neg r,if_neg n] at p
    exact span_mem (by decide : ¬ f 0) (by unfold f; rw [hn]; omega)
  have z0 := span_descent c f (span_eq_of_le w.iso.some f mn) (by
    intro H i
    obtain ⟨b,hb,bn⟩ := SetLike.exists_of_lt i.1
    apply span_eq (by decide)
    intro t
    unfold f
    rw [(g_inc d i hb bn hx xn).2]
    split
    · next a => rw [a,← g_uniform d hx xn yn bn,h]; decide
    simp)
  have k : ⁅y,x⁆ ∈ colourSpan w.N f :=
    span_mem (by decide : ¬ f 0) (by unfold f; rw [h]; decide)
  rw [z0,mem_bot] at k
  rw [k,one_mult] at h
  contradiction

private theorem trans_cover (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (h : Cover X m (A ⊓ H) A) : Cover X m H (A ⊔ H) := by
  have d := h.dual b (p.flip.join q.flip b).flip p
  rw [sup_comm] at d
  have t := cross b q.flip p.flip d
  rw [inf_comm] at t
  exact t.dual b (p.join q b).flip q.flip

private theorem cut_determines (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (r : Opt X m J F) (i : A ≤ H) (lo : A ⊓ J = H ⊓ J) (hi : A ⊔ J = H ⊔ J) :
    A = H := by
  have h := prod_card b p r
  rw [lo,hi,prod_card b q r] at h
  exact eq_of_le_of_card_ge i (Nat.eq_of_mul_eq_mul_right Nat.card_pos h).le

private theorem project (b : Bound X m) (p : Opt X m A T) (q : Opt X m H V)
    (r : Opt X m J F) (u : Path X m (A ⊓ H) f J i) (l : J ≤ A) :
    Path X m H f (J ⊔ H) i := by
  induction u generalizing F with
  | nil =>
    rw [sup_eq_right.mpr (show A ⊓ H ≤ H from inf_le_right)]
    exact .nil
  | @step K L Y Z n t k y c ih =>
    have a : Y ⊓ (K ⊔ H) = K := by
      have d : K ≤ Y ⊓ (K ⊔ H) := le_inf c.1.le le_sup_left
      symm
      refine cut_determines b k (y.flip.join (k.join q b).flip b).flip q d
        (le_antisymm (inf_le_inf_right _ d) ?_) (le_antisymm (sup_le_sup_right d _) ?_)
      · exact le_inf ((inf_le_inf_right _ (inf_le_left.trans l)).trans t.le) inf_le_right
      · exact sup_le inf_le_right le_sup_right
    have h := trans_cover b y (k.join q b) (by rw [a]; exact c)
    have e := transpose_label b y (k.join q b)
    have z : Y ⊔ (K ⊔ H) = Y ⊔ H := by rw [← sup_assoc,sup_eq_left.mpr c.1.le]
    rw [z] at h e
    have u := (y.flip.join (k.join q b).flip b).flip
    rw [a] at u
    rw [uniq b u k] at e
    rw [e]
    exact (ih k (c.1.le.trans l)).step (k.join q b) (y.join q b) h

private def val (X : Subgroup P) (a : P) (A : Subgroup P) :=
  count X (mass X) (hit a) (cdK X) A

private theorem all_opt (p : Opt X (mass X) A T) : A ≤ cdH X :=
  (pair p.left p.right p.flip.cent).2 p.eq.ge

private theorem bottom_opt (p : Opt X (mass X) A T) : cdK X ≤ A :=
  O4.Small.reverse p.flip (opt X) (bd X) (all_opt p.flip)

private theorem path_val (p : Opt X (mass X) A T) (a : P) :
    Path X (mass X) (cdK X) (hit a) A (val X a A) :=
  counted (bd X) (opt X).flip p (bottom_opt p) _

private theorem val_add {a : P} (p : Opt X (mass X) A T)
    (r : Path X (mass X) A (hit a) H i) :
    val X a H = val X a A + i :=
  (r.append (path_val p a)).count_eq (bd X) (opt X).flip

private theorem val_mono (p : Opt X (mass X) A T) (q : Opt X (mass X) H V)
    (h : A ≤ H) (a : P) : val X a A ≤ val X a H := by
  rw [val_add p (counted (bd X) p q h (hit a))]
  omega

private theorem val_dual (p : Opt X (mass X) A T) (a : P) :
    val X a T + val X a A = mult X a :=
  ((path_val p a).dual (bd X) (opt X).flip p |>.append (path_val p.flip a)
    |>.count_eq (bd X) (opt X).flip).symm

private theorem val_sup (p : Opt X (mass X) A T) (q : Opt X (mass X) H V) (a : P) :
    val X a (A ⊔ H) + val X a (A ⊓ H) = val X a A + val X a H := by
  have r := (p.flip.join q.flip (bd X)).flip
  have u := counted (bd X) r p inf_le_left (hit a)
  have v := project (bd X) p q p u le_rfl
  rw [val_add q v,val_add r u]
  omega

private theorem path_gap {a : P} (u : Path X m A (hit a) H i) :
    Nat.card A * 2^i ≤ Nat.card H := by
  induction u with
  | nil => simp
  | @step J F H V n _ p q c ih =>
    have h : 2^(hit a ⁅H,F⁆) ≤ 2 := by unfold hit; split <;> decide
    rw [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul ih h).trans (by rw [mul_comm]; exact twice c.1)

private theorem val_det {a : P} (p : Opt X (mass X) A T) (q : Opt X (mass X) H V)
    (r : Opt X (mass X) J F) (i : A ≤ H) (s : Nat.card A * 4 = Nat.card H)
    (v : val X a A + 2 = val X a H)
    (same : val X a (A ⊔ J) = val X a (H ⊔ J)) : A ⊔ J = H ⊔ J := by
  have t := val_sup p r a
  have u := val_sup q r a
  have e := (p.flip.join r.flip (bd X)).flip
  have l := (q.flip.join r.flip (bd X)).flip
  have k := counted (bd X) e l (inf_le_inf_right _ i) (hit a)
  have w := val_add e k
  have h : count X (mass X) (hit a) (A ⊓ J) (H ⊓ J) = 2 := by omega
  have b := path_gap k
  rw [h] at b
  apply eq_of_le_of_card_ge (sup_le_sup_right i _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := ↥(H ⊓ J)))
  rw [prod_card (bd X) q r,← s, mul_right_comm, ← prod_card (bd X) p r,mul_assoc]
  exact Nat.mul_le_mul_left _ b

private def Elem (E : Subgroup P) := ∀ x ∈ E, x ^ 2 = 1

private theorem Elem.comm (e : Elem A) {x y : P} (h : x ∈ A) (k : y ∈ A) : Commute x y := by
  have inv (z : P) (i : z ∈ A) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_two,e z i])
  exact (show x*y = y*x by
    conv_lhs => rw [← inv _ (A.mul_mem h k),mul_inv_rev,inv _ h,inv _ k])

-- For cyclic transport (§4) retain only what is used: the dual elementary
-- interval and an iterated commutator witnessing its two steps.
private structure Cyc (X : Subgroup P) (a : P) : Prop where
  ne : a ≠ 1
  test : ∃ E A F B : Subgroup P,
    Opt X (mass X) E A ∧ Opt X (mass X) F B ∧ F ≤ E ∧ Elem E ∧
    Nat.card F * 4 = Nat.card E ∧ val X a F + 2 = val X a E ∧
    ∃ p ∈ E, ∃ y ∈ B, ⁅y,p⁆ ∈ E ∧ ⁅y,⁅y,p⁆⁆ = a

private theorem val_send (e : X ≃* Y) (a : X) (p : Opt X (mass X) A T) :
    val Y (e a) (send e A) = val X a A := by
  have h (L : Subgroup P) (_ : L ≤ X) : hit (e a : P) (send e L) = hit a.val L := by
    have u : (e a : P) = 1 ↔ a.val = 1 :=
      ⟨fun ha => congrArg Subtype.val (e.map_eq_one_iff.mp (Subtype.ext ha)),
        fun ha => congrArg Subtype.val (e.map_eq_one_iff.mpr (Subtype.ext ha))⟩
    unfold hit
    exact if_congr (and_congr (send_iff e a) (not_congr u)) rfl rfl
  have k := (path_val p a).send e h
  have im : send e (cdK X) = cdK Y := by
    rw [cdK,send, Rule.inside_subgroupOf, ← Subgroup.map_map, CD.bottomRule.transport e]; rfl
  rw [im, mass_iso e] at k
  exact k.count_eq (bd Y) (opt Y).flip

private theorem Cyc.send (e : X ≃* Y) (a : X) (c : Cyc X a) : Cyc Y (e a) := by
  obtain ⟨E,A,F,B,p,q,i,h,s,v,t,ht,y,hy,l,k⟩ := c.test
  have r := p.send e
  have u := q.send e
  rw [mass_iso e] at r u
  refine ⟨fun bad => c.ne (congrArg Subtype.val (e.map_eq_one_iff.mp (Subtype.ext bad))),
    _,_,_,_,r,u,send_le e i,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have sq : x^2 = 1 := Subtype.ext (h x hx)
    rw [← map_pow,sq,map_one]
  · rw [send_card e q.left,send_card e p.left,s]
  · rw [val_send e a q,val_send e a p,v]
  · let g := Y.subtype.comp e.toMonoidHom
    let x : X := ⟨t,p.left ht⟩
    let b : X := ⟨y,q.right hy⟩
    refine ⟨g x,⟨x,ht,rfl⟩,g b,⟨b,hy,rfl⟩,?_,?_⟩
    · rw [← map_commutatorElement]
      exact ⟨⁅b,x⁆,l,rfl⟩
    rw [← map_commutatorElement,← map_commutatorElement]
    exact congrArg g (show ⁅b,⁅b,x⁆⁆ = a from Subtype.ext k)

private theorem val_at_bottom (X : Subgroup P) (a : P) : val X a (cdK X) = 0 :=
  Path.count_eq .nil (bd X) (opt X).flip

private theorem val_up {a : P} (inc : Y ≤ X) (eq : mass X = mass Y)
    (p : Opt Y (mass Y) A T) : val X a A = val X a (cdK Y) + val Y a A := by
  have q := (opt Y).flip.enlarge inc
  have r : Path X (mass Y) (cdK Y) (hit a) A (val Y a A) :=
    (path_val p a).up (eq ▸ bd X) inc
  rw [← eq] at q r
  exact val_add q r

private theorem val_ext {a : P} (inc : Y ≤ X) (eq : mass X = mass Y)
    (h : mult X a = mult Y a) : val X a (cdK Y) = 0 ∧ val X a (cdH Y) = mult X a := by
  have p := (opt Y).enlarge inc
  rw [← eq] at p
  have r := val_up (a := a) inc eq (opt Y)
  change val X a (cdH Y) = val X a (cdK Y) + mult Y a at r
  have l := val_dual p a
  omega

private theorem val_clip {a : P} (d : Data w) (h : mult w.M a = mult w.D a)
    (p : Opt w.M (mass w.M) A T) :
    val w.M a (A ⊔ w.D) = mult w.M a ∧
    val w.M a (A ⊓ w.D) = val w.M a A ∧
    val w.M a (A ⊔ w.SD) = val w.M a A := by
  have q := d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)
  rw [← d.md] at q
  obtain ⟨u,v⟩ := val_ext inf_le_left d.md h
  rw [d.kd] at u
  rw [show cdH w.D = w.D from d.hd] at v
  have n := val_mono q (p.join q (bd w.M)) le_sup_right a
  have r := val_dual (p.join q (bd w.M)) a
  have s := val_sup p q a
  have t := val_sup p q.flip a
  have f := val_mono p (p.join q.flip (bd w.M)) le_sup_left a
  omega

private theorem Cyc.up {a : P} (u : Cyc Y a) (inc : Y ≤ X) (eq : mass X = mass Y) :
    Cyc X a := by
  obtain ⟨E,A,F,B,p,q,i,h,s,v,k⟩ := u.test
  have r := p.enlarge inc
  have t := q.enlarge inc
  rw [← eq] at r t
  refine ⟨u.ne,_,_,_,_,r,t,i,h,s,?_,k⟩
  rw [val_up inc eq q,val_up inc eq p,add_assoc,v]

private theorem Cyc.down {a : P} (d : Data w) (h : mult w.M a = mult w.D a)
    (u : Cyc w.M a) : Cyc w.D a := by
  obtain ⟨E,A,F,B,p,q,i,el,s,v,t,ht,y,hy,l,k⟩ := u.test
  have b := bd w.M
  have m := d.dopt.enlarge (show w.D ≤ w.M from inf_le_left)
  rw [← d.md] at m
  have j := O4.Small.reverse q p b i
  have ca : Nat.card A * 4 = Nat.card B := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F))
    rw [← mul_assoc,mul_right_comm,s,p.eq,q.eq]
  have va : val w.M a A + 2 = val w.M a B := by
    have r := val_dual p a
    have z := val_dual q a
    omega
  have fe := val_det q p m i s v ((val_clip d h q).1.trans (val_clip d h p).1.symm)
  have ab := val_det p.flip q.flip m j ca va
    ((val_clip d h p.flip).1.trans (val_clip d h q.flip).1.symm)
  have fs : F ⊓ w.SD = E ⊓ w.SD := by
    have g := p.flip.join m b
    rw [ab] at g
    exact (uniq b g (q.flip.join m b)).symm
  let cut := fun E : Subgroup P => (E ⊓ w.D) ⊔ w.SD
  have cut_o {J T : Subgroup P} (r : Opt w.M (mass w.M) J T) :
      Opt w.D (mass w.D) (cut J) ((T ⊔ w.SD) ⊓ w.D) ∧
        val w.D a (cut J) = val w.M a J := by
    have a1 := (r.flip.join m.flip b).flip
    have a2 := a1.join m.flip b
    have a3 := O4.Small.rest a2 (sup_le (show J ⊓ w.D ≤ w.D from inf_le_right)
      d.dopt.right) inf_le_right
    rw [d.md] at a3
    have r1 := val_up (a := a) inf_le_left d.md a3
    rw [(val_ext inf_le_left d.md h).1,zero_add,(val_clip d h a1).2.2,
      (val_clip d h r).2.1] at r1
    exact ⟨a3,r1.symm⟩
  obtain ⟨p',e'⟩ := cut_o p
  obtain ⟨q',f'⟩ := cut_o q
  have dec {H J : Subgroup P} (g : H ⊔ w.D = J ⊔ w.D) {t : P} (ht : t ∈ J)
      (l : H ≤ J) : ∃ x ∈ J ⊓ w.D, ∃ y ∈ H, x*y = t := by
    obtain ⟨z,hz,r,hr,eq⟩ := mem_sup_of_normal_left.mp
      (show t ∈ w.D ⊔ H by rw [sup_comm,g]; exact mem_sup_left ht)
    exact ⟨z,⟨(J.mul_mem_cancel_right (l hr)).mp (eq.symm ▸ ht),hz⟩,r,hr,eq⟩
  refine ⟨u.ne,_,_,_,_,p',q',sup_le_sup_right (inf_le_inf_right _ i) _,?_,?_,?_,?_⟩
  · have : w.SD.Normal := centerRule.inside_normal _
    intro x hx
    obtain ⟨z,hz,r,hr,rfl⟩ := mem_sup_of_normal_right.mp hx
    have co : Commute z r := mem_centralizer_iff.mp (d.dopt.cent hr) _ hz.2
    rw [co.mul_pow,el _ hz.1,(mem_B.mp hr).2.1,one_mul]
  · have ee := prod_card b p m
    rw [← fe] at ee
    have ff := prod_card b q m
    have eq : Nat.card ↥(F ⊓ w.D) * 4 = Nat.card ↥(E ⊓ w.D) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(F ⊔ w.D)))
      rw [← mul_assoc,ff,ee,mul_right_comm,s]
    have e1 := prod_card b (p.flip.join m.flip b).flip m.flip
    have f1 := prod_card b (q.flip.join m.flip b).flip m.flip
    rw [inf_assoc E w.D,inf_eq_right.mpr d.dopt.right] at e1
    rw [inf_assoc F w.D,inf_eq_right.mpr d.dopt.right,fs] at f1
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(E ⊓ w.SD)))
    unfold cut
    rw [mul_right_comm,f1,e1,← eq,mul_right_comm]
  · rw [e',f',v]
  · obtain ⟨x,hx,r,hr,rfl⟩ := dec fe ht i
    obtain ⟨z,hz,s,hs,rfl⟩ := dec ab hy j
    have act {u : P} (hu : u ∈ E) : ⁅z*s,u⁆ = ⁅z,u⁆ := by
      apply drop_factor
      rw [inv_mul_cancel_left]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (p.cent hs) _ hu).symm
    have first : ⁅z*s,x*r⁆ = ⁅z,x⁆ := by
      rw [act ht]
      have e := drop_factor (x := x) (y := x*r) (t := z)
        (by
          rw [inv_mul_cancel_left]
          exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (q.flip.cent hr) _ hz.1).symm)
      simpa only [commutatorElement_inv] using congrArg Inv.inv e
    rw [first] at l k
    rw [act l] at k
    refine ⟨x,mem_sup_left hx,z,⟨mem_sup_left hz.1,hz.2⟩,
      mem_sup_left ⟨l,(self_le _) (commutator_mem_commutator hz.2 hx.2)⟩,k⟩

private theorem Cyc.nside {a : P} (d : Data w) (ne : a ≠ 1) (u : mult w.D a = 0)
    (n : mult w.N a = 4)
    (k : ∃ x ∈ w.SD, ∃ t ∈ w.N, ⁅t,x⁆ ∈ w.SD ∧ ⁅t,⁅t,x⁆⁆ = a) : Cyc w.N a := by
  have e := (mass_iso w.iso.some).symm.trans d.md
  have p := d.dopt.enlarge (show w.D ≤ w.N from inf_le_right)
  have q := d.nopt
  rw [← e] at p q
  refine ⟨ne,_,_,_,_,p.flip,q.flip,d.ww,fun _ h => (mem_B.mp h).2.1,?_,?_,k⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := w.D))
    rw [← mul_assoc,mul_right_comm,d.dn,q.eq,p.eq]
  have v := val_up (a := a) inf_le_right e (opt w.D)
  change val w.N a (cdH w.D) = val w.N a (cdK w.D) + mult w.D a at v
  rw [show cdH w.D = w.D from d.hd,d.kd] at v
  have z := val_at_bottom w.N a
  rw [d.kn] at z
  have l := val_dual p a
  omega

private def candidate (X : Subgroup P) (z : P) : Prop := mult X z = 4 ∧ Cyc X z

private theorem cyctransfer (d : Data w) {a e : P} (ma : mult w.M a = 4)
    (na : mult w.N a ≠ 4) (ce : candidate w.N e) (me : mult w.M e ≠ 4)
    (cut : ∀ z, mult w.M z = 4 → z ≠ a → mult w.M z = mult w.D z ∧ mult w.N z = 4) :
    Cyc w.M a := by
  by_contra neg
  let F := w.iso.some.symm
  let S := {z : P // candidate w.N z}
  have inc (z : S) : z.val ∈ w.N := by
    by_contra h
    exact (show (0:ℕ) ≠ 4 by decide) ((outside h).symm.trans z.property.1)
  let g := fun z : S => F ⟨z,inc z⟩
  have k (z : S) : candidate w.M (g z) :=
    ⟨(mult_iso F ⟨z,inc z⟩).symm.trans z.property.1,
      Cyc.send F ⟨z,inc z⟩ z.property.2⟩
  have n (z : S) : candidate w.N (g z) := by
    have u : (g z : P) ≠ a := fun h => neg (h ▸ (k z).2)
    obtain ⟨eq,h⟩ := cut _ (k z).1 u
    exact ⟨h,((k z).2.down d eq).up inf_le_right ((mass_iso w.iso.some).symm.trans d.md)⟩
  let h : S → S := fun z => ⟨g z,n z⟩
  have inj : Function.Injective h := by
    intro x y q
    have r : g x = g y := Subtype.ext (congrArg (fun z : S => z.val) q)
    exact Subtype.ext (congrArg (fun z : w.N => z.val) (F.injective r))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨e,ce⟩
  have he : (g z : P) = e := congrArg Subtype.val hz
  exact me (he ▸ (k z).1)

private structure Reduced (w : Witness P) (x y a e : P) : Prop where
  ym : y ∈ w.M
  yn : y ∉ w.N
  hx : x ∈ w.W
  xn : x ∉ w.R
  ae : e ≠ a
  ze : e ≠ ⁅y,x⁆
  de : mult w.D e = 0
  dz : mult w.D ⁅y,x⁆ = 0
  ca : a = ⁅y,x⁆ ∨ (a ≠ ⁅y,x⁆ ∧ mult w.D a = 2)
  hm : ∀ z, mult w.M z = mult w.D z + (if z = ⁅y,x⁆ then 2 else 0)
      + if z = a then 2 else 0
  hn : ∀ z, mult w.N z = mult w.D z + if z = e then 4 else 0
  ma : mult w.M a = 4
  cyc : Cyc w.M a

private theorem reduce (d : Data w) (c : w.Branch 1 1) :
    ∃ x y a e, Reduced w x y a e := by
  obtain ⟨y,ym,yn,x,hx,xn,a,an,hm⟩ := m_inc d c
  obtain ⟨e,en,hn,k⟩ := n_inc d c
  obtain ⟨u,v,r,pat⟩ := patterns d c yn hx xn hm hn
  have rem : mult w.D ⁅y,x⁆ = 0 ∧ (a = ⁅y,x⁆ ∨ (a ≠ ⁅y,x⁆ ∧ mult w.D a = 2)) := by
    rcases pat with ⟨s,t⟩|⟨s,t,l⟩|⟨s,t,l⟩
    · exact ⟨s ▸ t,Or.inl s⟩
    · exact ⟨t,Or.inr ⟨s,l⟩⟩
    exact (redundant d c yn hx xn s hm hn v t l).elim
  obtain ⟨dz,ca⟩ := rem
  have ma : mult w.M a = 4 := by
    rw [hm,if_pos rfl]
    rcases ca with rfl|⟨ne,eq⟩
    · rw [dz,if_pos rfl]
    rw [eq,if_neg ne]
  have na : mult w.N a ≠ 4 := by
    rw [hn,if_neg r.symm]
    rcases ca with h|⟨_,h⟩
    · rw [h,dz]; decide
    rw [h]; decide
  have ne : mult w.N e = 4 := by rw [hn,u,if_pos rfl]
  have me : mult w.M e ≠ 4 := by rw [hm,u,if_neg v,if_neg r]; decide
  refine ⟨x,y,a,e,ym,yn,hx,xn,r,v,u,dz,ca,hm,hn,ma,cyctransfer d ma na
    ⟨ne,Cyc.nside d en u ne k⟩ me ?_⟩
  intro z h nz
  have zv : z ≠ ⁅y,x⁆ := by
    intro t
    rw [hm,if_neg nz,t,dz,if_pos rfl] at h
    contradiction
  have ez : z ≠ e := fun t => me (t ▸ h)
  rw [hm,if_neg nz,if_neg zv,add_zero,add_zero] at h
  rw [hm,hn,if_neg nz,if_neg zv,if_neg ez,h]
  exact ⟨rfl,rfl⟩

private theorem absent {t : P} (ht : t ∈ X) (p : Opt X (mass X) A T)
    (q : Opt X (mass X) H V) (i : A ≤ H) (a : t ∈ C A)
    (h : ∀ y ∈ H, ⁅y,t⁆ ≠ 1 → val X ⁅y,t⁆ H = val X ⁅y,t⁆ A) :
    t ∈ C H := by
  have s := counted (bd X) p q i (hit (1 : P))
  clear q i
  generalize count X (mass X) (hit (1 : P)) A H = n at s
  induction s with
  | nil => exact a
  | @step J F H V _ r s q e ih =>
    have g : t ∈ C J := by
      apply ih
      intro y hy n
      exact le_antisymm ((val_mono s q e.1.le _).trans_eq (h y (e.1.le hy) n))
        (val_mono p s r.le _)
    have c : t ∈ F := by
      have eq : F = X ⊓ C J := by
        have l := le_inf s.right s.cent
        have k := bd X (show Pair X J (X ⊓ C J) from ⟨s.left,inf_le_left,inf_le_right⟩)
        rw [← s.eq] at k
        exact eq_of_le_of_card_ge l (Nat.le_of_mul_le_mul_left k Nat.card_pos)
      exact eq.ge ⟨ht,g⟩
    apply mem_centralizer_iff.mpr
    intro y hy
    apply commutatorElement_eq_one_iff_mul_comm.mp
    by_contra n
    have w := val_add s (Path.nil.step s q e (f := hit ⁅y,t⁆))
    have hit' : hit ⁅y,t⁆ ⁅H,F⁆ = 1 :=
      if_pos ⟨commutator_mem_commutator hy c,n⟩
    rw [hit', h y hy n] at w
    have b := val_mono p s r.le ⁅y,t⁆
    omega

private abbrev Good (X A : Subgroup P) := ∃ T, Opt X (mass X) A T

private theorem Good.join (p : Good X A) (q : Good X H) : Good X (A ⊔ H) :=
  ⟨_,p.choose_spec.join q.choose_spec (bd X)⟩

private theorem Good.meet (p : Good X A) (q : Good X H) : Good X (A ⊓ H) :=
  ⟨_,(p.choose_spec.flip.join q.choose_spec.flip (bd X)).flip⟩

private theorem Good.sub (p : Good X A) : A ≤ X := p.choose_spec.left

private theorem Good.mono (p : Good X A) (q : Good X H) (i : A ≤ H) (a : P) :
    val X a A ≤ val X a H := val_mono p.choose_spec q.choose_spec i a

private theorem Good.v (p : Good X A) (q : Good X H) (a : P) :
    val X a (A ⊔ H) + val X a (A ⊓ H) = val X a A + val X a H :=
  val_sup p.choose_spec q.choose_spec a

private theorem Good.lim (p : Good X A) (a : P) : val X a A ≤ mult X a :=
  (Nat.le_add_left _ _).trans_eq (val_dual p.choose_spec a)

private theorem Good.sup_eq {a : P} (p : Good X A) (q : Good X H) (r : Good X J)
    (i : A ≤ H) (e : val X a A = val X a H) :
    val X a (A ⊔ J) = val X a (H ⊔ J) := by
  have := p.v r a
  have := q.v r a
  have := (p.join r).mono (q.join r) (sup_le_sup_right i _) a
  have := (p.meet r).mono (q.meet r) (inf_le_inf_right _ i) a
  omega

private theorem fullcen (p : Opt X (mass X) A T) {z : P} (hz : z ∈ X) (h : z ∈ C A) :
    z ∈ T := by
  have k := bd X (show Pair X A (X ⊓ C A) from ⟨p.left,inf_le_left,inf_le_right⟩)
  rw [← p.eq] at k
  have e := eq_of_le_of_card_ge (le_inf p.right p.cent)
    (Nat.le_of_mul_le_mul_left k Nat.card_pos)
  exact e.ge ⟨hz,h⟩

private theorem Good.up (p : Good Y A) (inc : Y ≤ X) (eq : mass X = mass Y) :
    Good X A := by
  obtain ⟨T,p⟩ := p
  exact ⟨T, by rw [eq]; exact p.enlarge inc⟩

private theorem Good.tr (p : Good X A) (f : X ≃* Y) : Good Y (send f A) := by
  obtain ⟨T,p⟩ := p
  exact ⟨send f T, by rw [← mass_iso f]; exact p.send f⟩

private theorem Elem.tr (p : Elem A) (f : X ≃* Y) : Elem (send f A) := by
  rintro _ ⟨x,hx,rfl⟩
  have sq : x^2 = 1 := Subtype.ext (p _ hx)
  rw [← map_pow,sq,map_one]

private theorem Elem.abel (el : Elem A) (p : Opt X (mass X) A T) : A ≤ T :=
  fun _ h => fullcen p (p.left h) (mem_centralizer_iff.mpr fun _ k => (el.comm k h).eq)

private theorem Elem.half (el : Elem A) (p : Good X A) (a : P) :
    2 * val X a A ≤ mult X a := by
  have t := val_mono p.choose_spec p.choose_spec.flip (el.abel p.choose_spec) a
  have := val_dual p.choose_spec a
  omega

private theorem largest (f : Subgroup P → Prop) (start : f A) (p : Good X A)
    (h : ∀ H J, Good X H → Good X J → f H → f J → f (H ⊔ J)) :
    ∃ K, Good X K ∧ f K ∧ ∀ J, Good X J → f J → J ≤ K := by
  let S := {L : Subgroup P // Good X L ∧ f L}
  have : Nonempty S := ⟨⟨A,p,start⟩⟩
  obtain ⟨⟨K,q,k⟩,hi⟩ := Finite.exists_max (fun Y : S => Nat.card Y.val)
  refine ⟨K,q,k,fun J j u => ?_⟩
  have i := hi ⟨_,q.join j,h _ _ q j k u⟩
  exact le_sup_right.trans (eq_of_le_of_card_ge (show K ≤ K ⊔ J from le_sup_left) i).ge

private def Hall (X A : Subgroup P) :=
  ∀ H, (∀ J, Good X J → Elem J → J ≤ H) → A ≤ H

private theorem hall_ex (k : Elem (cdK X)) :
    ∃ K, Good X K ∧ Hall X K ∧ ∀ A, Good X A → Elem A → A ≤ K := by
  obtain ⟨K,p,u,v⟩ := largest (Hall X) (fun _ h => h _ ⟨_,(opt X).flip⟩ k)
    (show Good X (cdK X) from ⟨_,(opt X).flip⟩)
    (fun _ _ _ _ r s _ i => sup_le (r _ i) (s _ i))
  exact ⟨K,p,u,fun A h e => v _ h (fun _ i => i _ h e)⟩

private def Jval (X : Subgroup P) (a : P) (n : ℕ) :=
  ∃ K, Good X K ∧ Hall X K ∧ n ≤ val X a K

private theorem Jval.tr {a : X} {n : ℕ} (u : Jval X a n) (e : X ≃* Y) :
    Jval Y (e a) n := by
  obtain ⟨K,p,h,v⟩ := u
  refine ⟨_,p.tr e,?_, by rwa [val_send e a p.choose_spec]⟩
  intro T k
  have l : K ≤ send e.symm T := h _ fun A q r => by
    have t := send_le e.symm (k _ (q.tr e) (r.tr e))
    rwa [send_inv e q.sub] at t
  exact (send_le e l).trans (by
    rintro _ ⟨x,⟨y,hy,hx⟩,rfl⟩
    have he : e.symm y = x := Subtype.ext hx
    simpa [← he] using (show (y : P) ∈ T from hy))

private theorem Jval.up {a : P} {n : ℕ} (u : Jval Y a n)
    (inc : Y ≤ X) (eq : mass X = mass Y) : Jval X a n := by
  obtain ⟨K,p,h,v⟩ := u
  refine ⟨_,p.up inc eq,fun T k => h T fun A r => k A (r.up inc eq),?_⟩
  rw [val_up inc eq p.choose_spec]
  omega

private theorem clamp (p : Good X A) (el : Elem A) (inc : Y ≤ X)
    (eq : mass X = mass Y) (hy : cdH Y = Y) (k : Elem (cdK Y)) :
    Good Y ((A ⊓ Y) ⊔ cdK Y) ∧ Elem ((A ⊓ Y) ⊔ cdK Y) := by
  obtain ⟨T,p⟩ := p
  have r := opt Y
  rw [hy] at r
  have t := r.enlarge inc
  rw [← eq] at t
  have i := (p.flip.join t.flip (bd X)).flip
  have j := i.join t.flip (bd X)
  have q := O4.Small.rest j (sup_le inf_le_right r.right) inf_le_right
  rw [eq] at q
  refine ⟨⟨_,q⟩,fun z hz => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := product_mem (bd X) i t.flip hz
  have co : Commute x y := mem_centralizer_iff.mp (r.cent hy) _ hx.2
  rw [co.mul_pow,el _ hx.1,k _ hy,one_mul]

private theorem Jval.down {a : P} {n : ℕ} (u : Jval X a n)
    (inc : Y ≤ X) (eq : mass X = mass Y) (hy : cdH Y = Y) (k : Elem (cdK Y))
    (same : mult X a = mult Y a) : Jval Y a n := by
  obtain ⟨K,p,h,v⟩ := u
  obtain ⟨L,q,g,l⟩ := hall_ex k
  have t := q.up inc eq
  have y : Good X Y := by
    have i := (show Good Y (cdH Y) from ⟨_,opt _⟩).up inc eq
    rwa [hy] at i
  have m := (val_ext inc eq same).2
  rw [hy] at m
  have all (A) (r : Good X A) (e : Elem A) : val X a (L ⊔ A) = val X a L := by
    obtain ⟨b,c⟩ := clamp r e inc eq hy k
    have j : A ⊓ Y ≤ L := le_sup_left.trans (l _ b c)
    have := (r.meet y).mono (t.meet r) (le_inf j inf_le_left) a
    have := r.v y a
    have := (r.join y).lim a
    have := t.v r a
    have := t.mono (t.join r) le_sup_left a
    omega
  obtain ⟨B,s,b,d⟩ := largest (X := X) (fun B => val X a (L ⊔ B) = val X a L)
    (A := L) (by rw [sup_idem]) t (by
      intro B C i j r u
      have z := t.sup_eq (t.join i) j le_sup_left r.symm
      rw [sup_assoc, u] at z
      exact z.symm)
  have i := p.mono (t.join s) ((h B fun A r e => d A r (all A r e)).trans le_sup_right) a
  rw [b,val_up inc eq q.choose_spec,(val_ext inc eq same).1] at i
  exact ⟨L,q,g,by omega⟩

private theorem compare (f : X ≃* Y) {R : Subgroup P → P → Prop} {x y : P}
    (r : ∀ a : X, R X a → R Y (f a))
    (ix : ∀ t, R X t → t ∈ X) (rx : R X x) (ny : ¬ R Y x)
    (cut : ∀ z, R Y z → z ≠ y → R X z) : R Y y := by
  by_contra n
  let S := {z : P // R X z}
  let g := fun z : S => f ⟨z,ix _ z.property⟩
  have k (z : S) : R Y (g z) := r ⟨z,ix _ z.property⟩ z.property
  let h : S → S := fun z => ⟨g z,cut _ (k z) (fun e => n (e ▸ k z))⟩
  have inj : Function.Injective h := by
    intro a b q
    have r : g a = g b := Subtype.ext (congrArg (fun z : S => z.val) q)
    exact Subtype.ext (congrArg (fun z : X => z.val) (f.injective r))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨x,rx⟩
  have he : (g z : P) = x := congrArg Subtype.val hz
  exact ny (he ▸ k z)

private theorem Data.nd (d : Data w) : mass w.N = mass w.D :=
  (mass_iso w.iso.some).symm.trans d.md

private theorem Data.sd (d : Data w) : Elem (cdK w.D) := by
  rw [d.kd]
  exact fun _ h => (mem_B.mp h).2.1

private theorem Data.wn (d : Data w) : Elem (cdK w.N) := by
  rw [d.kn]
  exact fun _ h => (mem_B.mp h).2.1

private theorem Data.dmopt (d : Data w) : Opt w.M (mass w.M) w.D w.SD :=
  d.md.symm ▸ d.dopt.enlarge inf_le_left

private theorem Data.dnopt (d : Data w) : Opt w.N (mass w.N) w.D w.SD :=
  d.nd.symm ▸ d.dopt.enlarge inf_le_right

variable {x y a e : P}

private theorem Reduced.z0 (r : Reduced w x y a e) : mult w.N ⁅y,x⁆ = 0 := by
  rw [r.hn,if_neg r.ze.symm,r.dz]

private theorem Reduced.zg (r : Reduced w x y a e) (d : Data w) {t : P} (n : t ∉ w.N) :
    mult w.N ⁅t,x⁆ = 0 := (g_uniform d r.hx r.xn n r.yn).trans r.z0

private theorem Reduced.jmove (r : Reduced w x y a e) (d : Data w)
    (ne : a ≠ ⁅y,x⁆) (h : Jval w.D a 2) : Jval w.M ⁅y,x⁆ 2 := by
  have aa := (r.ca.resolve_left ne).2
  have na : mult w.N a = 2 := by rw [r.hn,if_neg r.ae.symm,aa]
  have u := compare (R := fun X z => mult X z = 2 ∧ Jval X z 2)
    (x := a) (y := ⁅y,x⁆) w.iso.some.symm
    (fun t i => ⟨(mult_iso _ _).symm.trans i.1,i.2.tr _⟩)
    (fun z hz => by by_contra k; have := (outside k).symm.trans hz.1; contradiction)
    ⟨na,h.up inf_le_right d.nd⟩ (by simp [r.ma]) (by
      intro t ht n
      have m := ht.1
      have ta : t ≠ a := by rintro rfl; have := r.ma; omega
      have te : t ≠ e := by
        rintro rfl
        rw [r.hm,if_neg n,if_neg ta,r.de] at m
        omega
      have k : mult w.M t = mult w.D t := by rw [r.hm,if_neg n,if_neg ta]; simp
      exact ⟨by rw [r.hn,if_neg te,← k,m],(ht.2.down inf_le_left d.md d.hd d.sd k).up
        inf_le_right d.nd⟩)
  exact u.2

private theorem Reduced.jbound (r : Reduced w x y a e) (d : Data w)
    (c : w.Branch 1 1) : ¬ Jval w.M a 4 := by
  intro h
  have u := compare (R := fun X z => mult X z = 4 ∧ Jval X z 4)
    (x := a) (y := e) w.iso.some
    (fun t i => ⟨(mult_iso _ _).symm.trans i.1,i.2.tr _⟩)
    (fun z hz => by by_contra k; have := (outside k).symm.trans hz.1; contradiction)
    ⟨r.ma,h⟩ (by
      rw [r.hn,if_neg r.ae.symm]
      rcases r.ca with i|⟨_,i⟩
      · rw [i,r.dz]; simp
      rw [i]; simp) (by
      intro t ht n
      have m := ht.1
      have ta : t ≠ a := by
        intro l
        rw [l,r.hn,if_neg r.ae.symm] at m
        rcases r.ca with i|⟨_,i⟩
        · rw [i,r.dz] at m; omega
        omega
      have tz : t ≠ ⁅y,x⁆ := by intro l; rw [l,r.z0] at m; contradiction
      have k : mult w.N t = mult w.D t := by rw [r.hn,if_neg n,add_zero]
      exact ⟨by rw [r.hm,if_neg tz,if_neg ta,← k,m],(ht.2.down inf_le_right d.nd d.hd d.sd k).up
        inf_le_left d.md⟩)
  obtain ⟨H,i,j,p⟩ := cyclic_pair d c
  rw [← d.nd] at p
  obtain ⟨K,g,l,v⟩ := u.2
  have sub : K ≤ H := by
    apply l
    intro J q el t ht
    by_contra n
    obtain ⟨b,bn,bo⟩ := w.square_outside c.full
    obtain ⟨k,s⟩ := half i j d.dn
    have idx := (inv_pair d.dnopt p k (bd w.N) i.le).1
    have idx' := (inv_pair p (show Opt w.N (mass w.N) w.N w.W by
      rw [d.nd]; exact d.nopt) s (bd w.N) j.le).1
    have out : b ∉ H := by
      intro hb
      have nb : b ∉ w.D := fun h => bo (w.M.pow_mem h.1 _)
      have a := O4.twoCoset idx hb (H.inv_mem hb) nb (mt inv_mem_iff.mp nb)
      rw [inv_inv,← pow_two] at a
      exact bo a.1
    have m := O4.twoCoset idx' bn (q.sub ht) out n
    have sq : (b*t⁻¹)^2 ∈ w.D := by
      by_cases k : b*t⁻¹ ∈ w.D
      · exact w.D.pow_mem k _
      simpa [pow_two] using O4.twoCoset idx m (H.inv_mem m) k (mt inv_mem_iff.mp k)
    obtain ⟨f,_,ker⟩ := quotient_map w.M w.cyclic.some
    have t1 := (ker _).mpr sq.1
    rw [map_pow,map_mul,map_inv,mul_pow,inv_pow,← map_pow (f := f) t,el _ ht,
      map_one,inv_one,mul_one,← map_pow] at t1
    exact bo ((ker _).mp t1)
  have t := g.mono (show Good w.N H from ⟨_,p⟩) sub e
  have q := val_dual p e
  have i' := val_up (a := e) inf_le_right d.nd (opt w.D)
  change val w.N e (cdH w.D) = val w.N e (cdK w.D) + mult w.D e at i'
  rw [show cdH w.D = w.D from d.hd,d.kd,r.de] at i'
  have l' := val_dual d.dnopt e
  have m' := u.1
  have al := val_mono d.dnopt p i.le e
  have size := (half i j d.dn).1
  have s := counted (bd w.N) d.dnopt p i.le (hit e)
  have gap := path_gap s
  have f := val_add d.dnopt s
  have step : 2 ≤ count w.N (mass w.N) (hit e) w.D H := by omega
  have t' := Nat.mul_le_mul_left (Nat.card w.D) (Nat.pow_le_pow_right
    (by decide : 0 < 2) step)
  have : 0 < Nat.card w.D := Nat.card_pos
  omega

private theorem Data.mm (d : Data w) : Opt w.M (mass w.M) w.M w.U := by
  rw [d.md]; exact d.mopt

private theorem Data.nn (d : Data w) : Opt w.N (mass w.N) w.N w.W := by
  rw [d.nd]; exact d.nopt

private theorem Data.sv (d : Data w) (z : P) :
    val w.M z w.SD + mult w.D z = val w.M z w.D := by
  have h := val_up (a := z) inf_le_left d.md (opt w.D)
  change val w.M z (cdH w.D) = val w.M z (cdK w.D) + mult w.D z at h
  rwa [d.kd,show cdH w.D = w.D from d.hd,eq_comm] at h

private structure Plane (w : Witness P) (x z a : P) (H T : Subgroup P) : Prop where
  opt : Opt w.M (mass w.M) H T
  lo : w.D < H
  hi : H < w.M
  lab : ∀ u ∈ H, u ∉ w.D → ⁅u,x⁆ = z
  bot : ∀ t, t ∈ ⁅H,w.SD⁆ ↔ t = 1 ∨ t = z
  top : ∀ t, t ∈ ⁅w.M,T⁆ ↔ t = 1 ∨ t = a
  va : val w.M a H + 1 = mult w.M a
  vl : val w.M a T = 1
  vz : val w.M z w.D + 1 = val w.M z H

private theorem plane_ex (r : Reduced w x y a e) (d : Data w) (c : w.Branch 1 1) :
    ∃ H T, Plane w x ⁅y,x⁆ a H T := by
  obtain ⟨H,T,i,j,p⟩ := rank_one d c
  obtain ⟨l,k⟩ := half i j d.dm
  obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt i
  obtain ⟨G,g,ug⟩ := w.covered u
  have n : u ∉ w.N := fun h => un ⟨p.left hu,h⟩
  have xt : x ∉ T := fun h => (g_inc d g ug n r.hx r.xn).1
    (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (p.cent h) _ hu))
  obtain ⟨nz,b⟩ := outer d.mb (d.dopt.enlarge inf_le_left) p i.le l le_rfl hu un (d.ww r.hx) xt
  obtain ⟨v,hv,vn⟩ := SetLike.exists_of_lt j
  obtain ⟨t,ht,tn⟩ := SetLike.exists_of_lt (rev_lt d.mb p d.mopt j)
  obtain ⟨na,h⟩ := outer d.mb p d.mopt j.le k
    (O4.Small.reverse (d.dopt.enlarge inf_le_left) p d.mb i.le) hv vn ht tn
  have f (z) := up2 d.mb d.mopt d.dopt p i j d.dm d.hm.symm d.km.symm d.hd.symm d.kd.symm z
  have z1 : ⁅u,x⁆ = ⁅y,x⁆ := by
    have u1 := f ⁅u,x⁆
    rw [r.hm,singleton_hit nz b,singleton_hit na h,if_pos rfl] at u1
    by_contra bad
    rw [if_neg bad] at u1
    have ua : ⁅u,x⁆ = a := by split_ifs at u1 <;> first | assumption | omega
    have s := (r.ca.resolve_left (ua ▸ bad)).2
    have t := r.zg d n
    rw [ua,r.hn,s] at t
    omega
  rw [z1] at b nz
  have a1 : ⁅v,t⁆ = a := by
    have u1 := f a
    rw [r.hm,singleton_hit nz b,singleton_hit na h,if_pos rfl] at u1
    by_contra bad
    rw [if_neg (Ne.symm bad)] at u1
    split_ifs at u1 <;> omega
  rw [a1] at h na
  rw [← d.md] at p
  have vl := val_add p (Path.nil.step p d.mm (Cover.two j.le k) (f := hit a))
  rw [singleton_hit na h,if_pos rfl,zero_add] at vl
  have vm : val w.M a w.M = mult w.M a := by
    unfold mult val
    rw [show cdH w.M = w.M from d.hm]
  rw [vm] at vl
  have vz := val_add d.dmopt (Path.nil.step d.dmopt p (Cover.two i.le l) (f := hit ⁅y,x⁆))
  rw [singleton_hit nz b,if_pos rfl,zero_add] at vz
  refine ⟨H,T,p,i,j,?_,b,h,vl.symm,by have := val_dual p a; omega,vz.symm⟩
  intro s hs ns
  obtain ⟨L,o,sl⟩ := w.covered s
  exact ((b _).mp (commutator_mem_commutator hs (d.ww r.hx))).resolve_left
    (g_inc d o sl (fun q => ns ⟨p.left hs,q⟩) r.hx r.xn).1

variable {z : P}

private theorem Plane.low (s : Plane w x z a H T) (d : Data w) : w.U < T :=
  rev_lt (bd _) s.opt d.mm s.hi

private theorem Plane.high (s : Plane w x z a H T) (d : Data w) : T < w.SD :=
  rev_lt (bd _) d.dmopt s.opt s.lo

private theorem Plane.only (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (p : Good w.M A) (h : w.D ≤ A) :
    A = w.D ∨ A = H ∨ A = w.M := by
  rcases h.eq_or_lt with j|j
  · exact .inl j.symm
  rcases p.sub.eq_or_lt with k|k
  · exact .inr (.inr k)
  obtain ⟨l,t⟩ := half j k d.dm
  obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt j
  have n : u ∉ w.N := fun g => un ⟨p.sub hu,g⟩
  obtain ⟨G,g,ug⟩ := w.covered u
  have hit' := (g_inc d g ug n r.hx r.xn).1
  have v := val_add d.dmopt (Path.nil.step d.dmopt p.choose_spec (Cover.two j.le l)
    (f := hit ⁅u,x⁆))
  rw [show hit ⁅u,x⁆ ⁅A,w.SD⁆ = 1 from if_pos
    ⟨commutator_mem_commutator hu (d.ww r.hx),hit'⟩] at v
  have b := p.lim ⁅u,x⁆
  have m := r.zg d n
  rw [r.hn] at m
  have eq : ⁅u,x⁆ = ⁅y,x⁆ := by
    by_contra ne
    have nt : ⁅u,x⁆ ≠ a := by
      intro h
      have i := (r.ca.resolve_left (fun i => ne (h.trans i))).2
      rw [h,i] at m
      omega
    rw [r.hm,if_neg ne,if_neg nt] at b
    omega
  obtain ⟨v,hv,vn⟩ := SetLike.exists_of_lt s.lo
  have uH : u ∈ H := by
    have act : v⁻¹*u ∈ centralizer ({x} : Set P) := by
      have a := eq.trans (s.lab v hv vn).symm
      rw [commutatorElement_def,commutatorElement_def] at a
      apply mem_centralizer_singleton_iff.mpr
      calc
        _ = v⁻¹ * (u*x*u⁻¹*x⁻¹) * x * u := by group
        _ = _ := by rw [a]; group
    have i : v⁻¹*u ∈ w.N := by
      by_contra o
      obtain ⟨K,b,h⟩ := w.covered (v⁻¹*u)
      exact (g_inc d b h o r.hx r.xn).1
        (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_singleton_iff.mp act))
    exact (H.mul_mem_cancel_left (H.inv_mem hv)).mp (s.lo.le
      ⟨w.M.mul_mem (w.M.inv_mem (s.opt.left hv)) (p.sub hu),i⟩)
  have e' : w.D < A ⊓ H := ⟨le_inf j.le s.lo.le, fun l => un (l ⟨hu,uH⟩)⟩
  have a1 := eq_of_le_of_card_ge (show A ⊓ H ≤ A from inf_le_left)
    (l ▸ (show Nat.card w.D * 2 ≤ Nat.card ↥(A ⊓ H) by rw [mul_comm]; exact twice e'))
  exact .inr (.inl (eq_of_le_of_card_ge (a1.ge.trans inf_le_right)
    ((l.symm.trans (half s.lo s.hi d.dm).1).ge)))

private theorem Good.ofOpt (p : Opt X (mass X) A T) : Good X A := ⟨_,p⟩

private theorem Hall.sup (p : Hall X A) (q : Hall X H) : Hall X (A ⊔ H) :=
  fun _ t => sup_le (p _ t) (q _ t)

private theorem Hall.el (p : Good X A) (q : Elem A) : Hall X A := fun _ t => t _ p q

private theorem Hall.up (p : Hall Y A) (i : Y ≤ X) (eq : mass X = mass Y) : Hall X A :=
  fun T k => p T fun J r => k J (r.up i eq)

private theorem Reduced.no_full (r : Reduced w x y a e) (d : Data w)
    (c : w.Branch 1 1) (p : Good w.M A) (h : Hall w.M A) (g : A ⊔ w.D = w.M) :
    False := by
  have m := Good.ofOpt d.dmopt
  have s := Good.ofOpt d.dmopt.flip
  have t := p.join s
  have l := h.sup (Hall.el s (fun _ k => (mem_B.mp k).2.1))
  have j : (A ⊔ w.SD) ⊔ w.D = w.M := by rw [sup_assoc,sup_eq_right.mpr d.dopt.right,g]
  have full (z : P) (k : mult w.D z = 0) : val w.M z (A ⊔ w.SD) = mult w.M z := by
    have v := t.v m z
    rw [j,show val w.M z w.M = mult w.M z by unfold mult val; rw [show cdH w.M = w.M from d.hm]] at v
    have a := s.mono (t.meet m) (le_inf le_sup_right d.dopt.right) z
    have b := d.sv z
    have u := t.lim z
    omega
  rcases r.ca with eq|⟨ne,da⟩
  · exact r.jbound d c ⟨_,t,l,by rw [full a (eq ▸ r.dz),r.ma]⟩
  have z := full _ r.dz
  rw [r.hm,r.dz,if_pos rfl,if_neg ne.symm] at z
  have q : Jval w.D a 2 := by
    have ma : mult w.M ⁅y,x⁆ = 2 := by rw [r.hm,r.dz,if_pos rfl,if_neg ne.symm]
    have q := compare (R := fun X z => mult X z = 2 ∧ Jval X z 2)
      (x := ⁅y,x⁆) (y := a) w.iso.some
      (fun t i => ⟨(mult_iso _ _).symm.trans i.1,i.2.tr _⟩)
      (fun z hz => by by_contra k; have := (outside k).symm.trans hz.1; contradiction)
      ⟨ma,_,t,l,by omega⟩ (by simp [r.z0]) (by
        intro t ht u
        have h := ht.1
        have tz : t ≠ ⁅y,x⁆ := by intro f; rw [f,r.z0] at h; contradiction
        have te : t ≠ e := by intro f; rw [f,r.hn,if_pos rfl] at h; omega
        have same : mult w.N t = mult w.D t := by rw [r.hn,if_neg te,add_zero]
        exact ⟨by rw [r.hm,if_neg u,if_neg tz,← same,h],
          (ht.2.down inf_le_right d.nd d.hd d.sd same).up inf_le_left d.md⟩)
    exact q.2.down inf_le_right d.nd d.hd d.sd (by rw [r.hn,if_neg r.ae.symm,add_zero])
  obtain ⟨K,b,u,v⟩ := q
  have j' := b.up inf_le_left d.md
  have t' := (t.join j').v m a
  have e1 : A ⊔ w.SD ⊔ K ⊔ w.D = w.M := by
    rw [sup_assoc (A ⊔ w.SD),sup_eq_right.mpr b.sub,j]
  rw [e1,show val w.M a w.M = mult w.M a by unfold mult val; rw [show cdH w.M = w.M from d.hm]] at t'
  have vv := j'.mono ((t.join j').meet m) (le_inf le_sup_right b.sub) a
  rw [val_up (show w.D ≤ w.M from inf_le_left) d.md b.choose_spec,d.kd] at vv
  have dd := d.sv a
  have a4 := r.ma
  exact r.jbound d c ⟨_,t.join j',l.sup (u.up inf_le_left d.md),by omega⟩

private theorem Plane.el_le (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (p : Good w.M A) (u : Elem A) : A ≤ H := by
  have m := p.join (Good.ofOpt d.dmopt)
  rcases s.only r d c m le_sup_right with h|h|h
  · exact le_sup_left.trans (h.le.trans s.lo.le)
  · exact le_sup_left.trans h.le
  exact (r.no_full d c p (Hall.el p u) h).elim

private theorem Plane.mid (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (p : Opt w.M (mass w.M) A J)
    (u : Elem A) (v : val w.M a A = 2) : T ≤ A := by
  by_contra n
  have g := Good.ofOpt p
  have m := Good.ofOpt d.dmopt
  have t := Good.ofOpt d.dmopt.flip
  have i : A ⊓ w.SD = w.U := by
    have h := p.flip.join d.dmopt (bd _)
    rcases s.only r d c (Good.ofOpt h) le_sup_right with f|f|f
    · rw [f] at h
      exact (n ((s.high d).le.trans (O4.Small.reverse h d.dmopt (bd _) le_rfl
        |>.trans inf_le_left))).elim
    · rw [f] at h
      exact (n ((O4.Small.reverse h s.opt (bd _) le_rfl).trans inf_le_left)).elim
    rw [f] at h
    exact uniq (bd _) h d.mm
  obtain ⟨q,j⟩ := clamp g u (show w.D ≤ w.M from inf_le_left) d.md d.hd d.sd
  rw [d.kd] at q j
  have h := j.half q a
  have b := val_up (a := a) (show w.D ≤ w.M from inf_le_left) d.md q.choose_spec
  rw [d.kd] at b
  have w1 := (g.meet m).v t a
  rw [inf_assoc A w.D,inf_eq_right.mpr d.dopt.right,i] at w1
  have w2 := g.v m a
  have u0 := val_at_bottom w.M a
  rw [d.km] at u0
  have hi := (g.join m).mono (Good.ofOpt s.opt) (sup_le (s.el_le r d c g u) s.lo.le) a
  have va := s.va
  have sv := d.sv a
  have dv := val_dual d.dmopt a
  have ma := r.ma
  rcases r.ca with f|⟨_,f⟩
  · have k : mult w.D a = 0 := f.symm ▸ r.dz
    omega
  omega

private theorem join_val_d (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (p : Opt w.M (mass w.M) F J)
    (v : val w.M a F = 0) :
    F ⊓ w.SD = w.U ∧ val w.D a ((F ⊓ w.D) ⊔ w.SD) = 0 := by
  have h := p.flip.join d.dmopt (bd _)
  have vu := val_dual p a
  have j := val_mono p.flip h le_sup_left a
  have va := s.va
  have k := val_mono d.dmopt s.opt s.lo.le a
  have i : J ⊔ w.D = w.M := by
    rcases s.only r d c (Good.ofOpt h) le_sup_right with f|f|f
    · rw [f] at j; omega
    · rw [f] at j; omega
    exact f
  rw [i] at h
  have f := uniq (bd _) h d.mm
  have q := (p.flip.join d.dmopt.flip (bd _)).flip
  have m := val_mono q p inf_le_left a
  have u := q.join d.dmopt.flip (bd _)
  have t := O4.Small.rest u (sup_le inf_le_right d.dopt.right) inf_le_right
  rw [d.md] at t
  have b := val_up (a := a) (show w.D ≤ w.M from inf_le_left) d.md t
  rw [d.kd] at b
  have l := val_sup q d.dmopt.flip a
  exact ⟨f,by omega⟩

private theorem cut_sub_val (p : Good X A) (q : Good X H) {a : P}
    (u : val X a A = 0) : val X a (A ⊔ H) = val X a H := by
  have := p.v q a
  have := q.mono (p.join q) le_sup_right a
  omega

private theorem prod4 (p : Opt X (mass X) F J) (q : Opt X (mass X) A V)
    (i : F ≤ A) (k : Nat.card F * 4 = Nat.card A)
    (u : F < H) (v : H < A) :
    F.relIndex H = 2 ∧ H.relIndex A = 2 := by
  obtain ⟨j,l⟩ := half u v k
  exact ⟨Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_rel u.le).trans j.symm),
    Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card_rel v.le).trans l.symm)⟩

private theorem cosets {u : P} (l : F ≤ A) (i : F.relIndex A = 2)
    (h : u ∈ A) (n : u ∉ F) {t : P} (ht : t ∈ A) (tn : t ∉ F) : u⁻¹ * t ∈ F := by
  simpa using O4.twoCoset i (A.inv_mem h) (A.inv_mem ht)
    (mt inv_mem_iff.mp n) (mt inv_mem_iff.mp tn)

private theorem cent_eq {b p q : P} (h : p⁻¹ * q ∈ centralizer ({b} : Set P)) :
    ⁅b,q⁆ = ⁅b,p⁆ := by
  simpa only [commutatorElement_inv] using congrArg Inv.inv (drop_factor h)

private theorem comm_kl (w : Witness P) (b p : P) : ⁅b,p⁆ ∈ w.D := by
  obtain ⟨f,_,i⟩ := quotient_map w.M w.cyclic.some
  obtain ⟨g,_,j⟩ := quotient_map w.N w.klein.some
  refine ⟨(i _).mp ?_,(j _).mp ?_⟩ <;> rw [map_commutatorElement] <;>
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

private structure Lift (w : Witness P) (a : P) (H T : Subgroup P)
    (E F A J : Subgroup P) (p b : P) : Prop where
  u : Opt w.M (mass w.M) E A
  v : Opt w.M (mass w.M) F J
  h : F ≤ E
  el : Elem E
  sub : E ≤ H
  ts : T ≤ E
  fs : F ⊓ w.SD = w.U
  f0 : val w.D a ((F ⊓ w.D) ⊔ w.SD) = 0
  f : val w.M a F = 0
  ve : val w.M a E = 2
  k : Nat.card F * 4 = Nat.card E
  pp : p ∈ E
  bb : b ∈ J
  out : b ∉ H
  q : ⁅b,p⁆ ∈ F ⊔ T
  qq : ⁅b,⁅b,p⁆⁆ = a

variable {E B0 K : Subgroup P} {p b : P}

private theorem Plane.au (s : Plane w x z a H T) (d : Data w) : a ∈ w.U := by
  obtain ⟨t,ht,tn⟩ := SetLike.exists_of_lt (s.low d)
  obtain ⟨b,bm,bn⟩ := SetLike.exists_of_lt s.hi
  have co : b*t*b⁻¹ ∈ T := by
    apply fullcen s.opt (w.M.mul_mem (w.M.mul_mem bm (s.opt.right ht)) (w.M.inv_mem bm))
    refine mem_centralizer_iff.mpr fun y hy => ?_
    have j : b⁻¹*y*b ∈ H := by
      have l := comm_kl w b⁻¹ y
      simpa [commutatorElement_def,mul_assoc] using H.mul_mem (s.lo.le l) hy
    have ix := mem_centralizer_iff.mp (s.opt.cent ht) _ j
    calc
      _ = b*(b⁻¹*y*b*t)*b⁻¹ := by group
      _ = _ := by rw [ix]; group
  have no : b*t*b⁻¹ ∉ w.U := by
    intro h
    exact tn (by simpa [mul_assoc] using (centerRule.inside_normal w.M).conj_mem _ h b⁻¹)
  have k := (half s.lo s.hi d.dm).2
  obtain ⟨v,_⟩ := outer (bd _) s.opt d.mm s.hi.le k (s.high d).le bm bn ht tn
  have h := ((s.top _).mp (commutator_mem_commutator bm ht)).resolve_left v
  rw [← h]
  exact O4.twoCoset (inv_pair s.opt d.mm k (bd _) s.hi.le).2 co ht no tn

private theorem lift_ex (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) : ∃ E F A J p b, Lift w a H T E F A J p b := by
  obtain ⟨E,A,F,J,u,v,h,el,k,m,p,hp,b,hb,hq,q⟩ := r.cyc.test
  have lo := el.half (Good.ofOpt u) a
  have ma := r.ma
  have f : val w.M a F = 0 := by omega
  have hi := s.mid r d c u el (by omega)
  obtain ⟨i,z⟩ := join_val_d r s d c v f
  have sub : E ≤ H := s.el_le r d c (Good.ofOpt u) el
  have ft : F < F ⊔ T := by
    refine ⟨le_sup_left,fun l => (s.low d).not_ge ?_⟩
    rw [← i]
    exact le_inf (le_sup_right.trans l) (s.high d).le
  have fc (t) (ht : t ∈ F) : ⁅b,t⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (v.cent hb) t ht).symm
  have b2 (t) (ht : t ∈ F ⊔ T) : ⁅b,t⁆ = 1 ∨ ⁅b,t⁆ = a := by
    obtain ⟨l,hl,g,hg,rfl⟩ := product_mem (bd _) s.opt.flip v
      (show t ∈ T ⊔ F by rwa [sup_comm])
    rw [cent_eq (p := l) (by
      rw [inv_mul_cancel_left]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (v.cent hb) _ hg))]
    exact (s.top _).mp (commutator_mem_commutator (v.right hb) hl)
  have af : a ∈ F := by
    have t := bottom_opt v
    rw [d.km] at t
    exact t (s.au d)
  have np : p ∉ F ⊔ T := by
    intro hn
    rcases b2 p hn with g|g
    · rw [g] at q
      exact r.cyc.ne (by rw [← q]; simp [commutatorElement_def])
    rw [g,fc _ af] at q
    exact r.cyc.ne q.symm
  have te : F ⊔ T < E := ⟨sup_le h hi,fun l => np (l hp)⟩
  obtain ⟨_,idx⟩ := prod4 v u h k ft te
  have tq : ⁅b,p⁆ ∈ F ⊔ T := by
    by_contra no
    have j := cosets te.le idx hp np hq no
    rw [inv_eq_of_mul_eq_one_right (show p*p = 1 by rw [← pow_two,el _ hp])] at j
    have t := b2 _ j
    have e : ⁅b,p * ⁅b,p⁆⁆ = ⁅b,p⁆ * a := by
      calc
        _ = ⁅b,p⁆ * (p * ⁅b,⁅b,p⁆⁆ * p⁻¹) := by simp only [commutatorElement_def]; group
        _ = _ := by rw [q,(el.comm hp (h af)).eq,mul_inv_cancel_right]
    rw [e] at t
    rcases t with l|l
    · exact no (((F ⊔ T : Subgroup P).mul_mem_cancel_right (mem_sup_left af)).mp
        (by rw [l]; exact one_mem _))
    have h := mul_right_cancel (l.trans (one_mul a).symm)
    exact no (by rw [h]; exact one_mem _)
  have out : b ∉ H := by
    intro bn
    obtain ⟨t,ht,j,hj,f⟩ := product_mem (bd _) v s.opt.flip tq
    have co := mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (v.cent hb) _ ht)
    have co' := mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (s.opt.cent hj) _ bn).symm
    exact r.cyc.ne (q.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_singleton_iff.mp (f ▸ (centralizer ({b} : Set P)).mul_mem co co')).symm))
  exact ⟨_,_,_,_,_,_,u,v,h,el,sub,hi,i,z,f,by omega,k,hp,hb,out,tq,q⟩

private abbrev supp (X : Subgroup P) := colourSpan X (fun n => 0 < n)

private theorem supp_mem {z : P} (h : 0 < mult X z) : z ∈ supp X :=
  span_mem (g := fun n => 0 < n) (by decide) h

private theorem supp_le {L : Subgroup P} (h : ∀ z, 0 < mult X z → z ∈ L) : supp X ≤ L := by
  rw [supp,colourSpan,closure_le]
  exact fun z hz => h z hz.2

private theorem Reduced.ds (r : Reduced w x y a e) : supp w.D ≤ supp w.N :=
  supp_le fun z h => supp_mem (by rw [r.hn]; omega)

private theorem Reduced.as (r : Reduced w x y a e) (h : a ≠ ⁅y,x⁆) : a ∈ supp w.D :=
  supp_mem (by rw [(r.ca.resolve_left h).2]; decide)

private theorem Reduced.zout (r : Reduced w x y a e) (d : Data w) (c : w.Branch 1 1) :
    ⁅y,x⁆ ∉ supp w.N := by
  intro hz
  have mn : supp w.M ≤ supp w.N := by
    apply supp_le
    intro t ht
    by_cases u : t = ⁅y,x⁆
    · exact u.symm ▸ hz
    by_cases v : t = a
    · subst t; exact r.ds (r.as u)
    rw [r.hm,if_neg u,if_neg v] at ht
    exact r.ds (supp_mem (by omega))
  obtain ⟨G,g,yg⟩ := w.covered y
  have gn : supp G ≤ supp w.N := by
    apply supp_le
    intro t ht
    rw [(g_inc d g yg r.yn r.hx r.xn).2] at ht
    split at ht
    · next h => exact h.symm ▸ hz
    exact supp_mem (by omega)
  have h := span_descent c _ (span_eq_of_le w.iso.some _ mn) (by
    intro H i
    obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt i.1
    have ng : supp w.N ≤ supp H := supp_le fun z l =>
      supp_mem (by rw [(g_inc d i hu un r.hx r.xn).2]; omega)
    exact eq_of_le_of_card_ge ng (by
      rw [← send_card (w.overIso _ _ i.1 i.2 g.1 g.2).some (span_le _ _)]
      exact card_le_of_le ((span_map _ _).trans gn)) |>.symm)
  have z : ⁅y,x⁆ ∈ (⊥ : Subgroup P) := h.le hz
  exact (g_inc d g yg r.yn r.hx r.xn).1 (mem_bot.mp z)

private theorem Reduced.eout (r : Reduced w x y a e) (d : Data w) (c : w.Branch 1 1) :
    e ∉ supp w.D := by
  intro he
  have nm : supp w.N ≤ supp w.M := by
    have dm : supp w.D ≤ supp w.M := supp_le fun z h => supp_mem (by rw [r.hm]; omega)
    apply supp_le
    intro t ht
    by_cases i : t = e
    · exact i.symm ▸ dm he
    rw [r.hn,if_neg i] at ht
    exact dm (supp_mem (by omega))
  exact r.zout d c ((span_eq_of_le w.iso.some.symm _ nm).ge
    (supp_mem (by rw [r.hm,if_pos rfl]; omega)))

private theorem Reduced.central (r : Reduced w x y a e) (d : Data w) (c : w.Branch 1 1)
    {t : P} (ht : t ∈ w.U) (ts : t ∈ supp w.D) : t ∈ w.R := by
  by_contra n
  have tw : t ∉ w.W := fun h => n ((d.uw_inf c).le ⟨ht,h⟩)
  obtain ⟨L,i,j,p⟩ := cyclic_pair d c
  obtain ⟨b,hb,bn⟩ := SetLike.exists_of_lt j
  have k := (half i j d.dn).2
  obtain ⟨ne,lab⟩ := outer d.nb p d.nopt j.le k (sup_le d.uw d.ww) hb bn
    (mem_sup_left ht) tw
  rw [← d.nd] at p
  have ve := val_up (a := e) inf_le_right d.nd (opt w.D)
  change val w.N e (cdH w.D) = val w.N e (cdK w.D) + mult w.D e at ve
  rw [show cdH w.D = w.D from d.hd,d.kd,r.de] at ve
  have nn := val_dual d.dnopt e
  have ne' : mult w.N e = 4 := by rw [r.hn,r.de,if_pos rfl]
  have vm : val w.N e w.N = mult w.N e := by
    unfold val mult; rw [show cdH w.N = w.N from d.hn]
  have v := val_add p (Path.nil.step p d.nn (Cover.two j.le k) (f := hit e))
  rw [singleton_hit ne lab] at v
  have l := (half i j d.dn).1
  have f := val_add d.dnopt (Path.nil.step d.dnopt p (Cover.two i.le l) (f := hit e))
  have h : hit e ⁅L,w.SD⁆ ≤ 1 := by unfold hit; split <;> decide
  have eq : e = ⁅b,t⁆ := by by_contra h; rw [if_neg h] at v; omega
  have ct : b*t*b⁻¹ ∈ supp w.D :=
    span_map (MulAut.conjNormal (H := w.D) b) _ ⟨⟨t,span_le _ _ ts⟩,ts,rfl⟩
  exact r.eout d c (by rw [eq,commutatorElement_def]; exact mul_mem ct (inv_mem ts))

private def rot (g : P) (A : Subgroup P) := A.map (MulAut.conj g).toMonoidHom

private theorem rot_in {g v : P} (i : v ∈ A) : g*v*g⁻¹ ∈ rot g A := ⟨v,i,rfl⟩

private theorem rot_send [X.Normal] (g : P) (i : A ≤ X) :
    rot g A = send (MulAut.conjNormal g : X ≃* X) A := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,i hv⟩,hv,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,hv,rfl⟩

private theorem Good.rot [X.Normal] (p : Good X A) (g : P) :
    Good X (O8.rot g A) := by rw [rot_send g p.sub]; exact p.tr _

private theorem Elem.rot (h : Elem A) (g : P) : Elem (O8.rot g A) := by
  rintro _ ⟨v,hv,rfl⟩
  rw [← map_pow,h _ hv,map_one]

private theorem Good.rv [X.Normal] (p : Good X A) {a : P} (ha : a ∈ X)
    (g : P) (co : g*a = a*g) : val X a (O8.rot g A) = val X a A := by
  rw [rot_send g p.sub]
  let f : X ≃* X := MulAut.conjNormal g
  have h : f ⟨a,ha⟩ = ⟨a,ha⟩ := Subtype.ext (mul_inv_eq_iff_eq_mul.mpr co)
  have v := val_send f ⟨a,ha⟩ p.choose_spec
  rw [h] at v
  exact v

private theorem rot_sup (g : P) (A H : Subgroup P) :
    rot g (A ⊔ H) = rot g A ⊔ rot g H := map_sup _ _ _

private theorem rot_mul (g t : P) (A : Subgroup P) :
    rot (g*t) A = rot g (rot t A) := by
  unfold rot
  rw [Subgroup.map_map]
  congr 1
  ext x
  change g*t*x*(g*t)⁻¹ = g*(t*x*t⁻¹)*g⁻¹
  group

private theorem send_sup (e : X ≃* Y) (p : Good X A) (q : Good X H) :
    send e (A ⊔ H) = send e A ⊔ send e H := by
  refine le_antisymm ?_ (sup_le (send_le e le_sup_left) (send_le e le_sup_right))
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,t,ht,h⟩ := product_mem (bd _) p.choose_spec q.choose_spec
    (show u.val ∈ A ⊔ H from hu)
  have r : u = (⟨v,p.sub hv⟩ : X) * ⟨t,q.sub ht⟩ := Subtype.ext h.symm
  rw [r,map_mul]
  exact mul_mem (mem_sup_left ⟨_,hv,rfl⟩) (mem_sup_right ⟨_,ht,rfl⟩)

private theorem send_rot (e : X ≃* Y) (p : Good X A) (g : X) :
    send e (rot g.val A) = rot (e g).val (send e A) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u,⟨t,ht,h⟩,rfl⟩
    have r : u = g * ⟨t,p.sub ht⟩ * g⁻¹ := Subtype.ext h.symm
    rw [r,map_mul,map_mul,map_inv]
    exact rot_in ⟨_,ht,rfl⟩
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨g*v*g⁻¹,rot_in (show v.val ∈ A from hv),?_⟩
  rw [map_mul,map_mul,map_inv]
  rfl

private theorem Good.swap (p : Good X A) (q : Good X H) (u : Elem A) (v : Elem H)
    {x y : P} (hx : x ∈ A) (hy : y ∈ H) : Commute x (y*x*y⁻¹) := by
  obtain ⟨a,ha,b,hb,eq⟩ := product_mem (bd _) p.choose_spec q.choose_spec
    (mul_mem (mem_sup_right hy) (mem_sup_left hx))
  have ix := inv_eq_of_mul_eq_one_right (show x*x = 1 by rw [← pow_two,u _ hx])
  have iy := inv_eq_of_mul_eq_one_right (show y*y = 1 by rw [← pow_two,v _ hy])
  have ia := inv_eq_of_mul_eq_one_right (show a*a = 1 by rw [← pow_two,u _ ha])
  have ib := inv_eq_of_mul_eq_one_right (show b*b = 1 by rw [← pow_two,v _ hb])
  have e : b*a = x*y := by simpa only [mul_inv_rev,ix,iy,ia,ib] using congrArg Inv.inv eq
  have j : y*a = x*b := by
    calc
      _ = y*a*b*b := by rw [mul_assoc,← pow_two,v _ hb,mul_one]
      _ = _ := by rw [mul_assoc y,eq,← mul_assoc,← pow_two,v _ hy,one_mul]
  have k : a*y = b*x := by simpa only [mul_inv_rev,ix,iy,ia,ib] using congrArg Inv.inv j
  show x*(y*x*y⁻¹) = y*x*y⁻¹*x
  calc
    _ = x*(a*b*y) := by rw [iy,eq]
    _ = a*(x*b)*y := by rw [← mul_assoc,← mul_assoc,(u.comm hx ha).eq]; group
    _ = a*(y*a)*y := by rw [j]
    _ = a*(y*b)*x := by simp only [mul_assoc,k]
    _ = _ := by rw [(v.comm hy hb).eq,iy,← eq]; group

-- §§6–8. Test motion only on elementary members with an index-two
-- zero-valued submember. This property survives clamping to D.
private structure Tiny (X : Subgroup P) (a : P) (A F : Subgroup P) : Prop where
  p : Good X A
  q : Good X F
  el : Elem A
  sub : F ≤ A
  idx : F.relIndex A = 2
  va : val X a A = 1
  vf : val X a F = 0

private theorem Tiny.rigid [X.Normal] (s : Tiny X a A F) (m : mult X a = 2)
    (ha : a ∈ B X) (p : Good X H) (u : Elem H) (hy : y ∈ H) :
    val X a (A ⊔ rot y A) = 1 := by
  have co := mem_centralizer_iff.mp (mem_B.mp ha).2.2 y (p.sub hy)
  have i := (mem_B.mp ha).1
  have f := s.q.rot y
  have v := s.q.rv i y co
  obtain ⟨Y,h⟩ := s.q.join f
  have j := val_dual h a
  have k := cut_sub_val s.q f s.vf
  have z := s.vf
  have l := s.p.v (Good.ofOpt h.flip) a
  have t := (s.p.join (Good.ofOpt h.flip)).lim a
  have b := s.va
  have L := (s.p.meet (Good.ofOpt h.flip))
  have no : ¬ A ⊓ Y ≤ F := fun le => by have := L.mono s.q le a; omega
  obtain ⟨x,⟨hx,hx'⟩,xn⟩ := SetLike.not_le_iff_exists.mp no
  have j' : y*x*y⁻¹ ∈ C F := by
    apply mem_centralizer_iff.mpr
    intro t ht
    have g := mem_centralizer_iff.mp (h.cent hx') _ (mem_sup_right (rot_in (g := y) ht))
    have iy := inv_eq_of_mul_eq_one_right (show y*y = 1 by rw [← pow_two,u _ hy])
    calc
      _ = y⁻¹ * (y*t*y⁻¹*x) * y := by
        simp only [mul_assoc,inv_mul_cancel_left]; rw [iy]
      _ = _ := by rw [g]; simp only [mul_assoc,inv_mul_cancel,mul_one]; rw [iy]
  have commute : rot y A ≤ C (A ⊓ Y : Subgroup P) := by
    have hxy := s.p.swap p s.el u hx hy
    have xy : y*x*y⁻¹ ∈ C (A ⊓ Y : Subgroup P) := by
      refine mem_centralizer_iff.mpr fun b hb => ?_
      let Z := centralizer ({y*x*y⁻¹} : Set P)
      have fz : F ≤ Z := fun _ k => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp j' _ k)
      apply mem_centralizer_singleton_iff.mp
      by_cases e : b ∈ F
      · exact fz e
      exact (Z.mul_mem_cancel_left (Z.inv_mem (mem_centralizer_singleton_iff.mpr hxy.eq))).mp
        (fz (cosets s.sub s.idx hx xn hb.1 e))
    have fr : rot y F ≤ C (A ⊓ Y : Subgroup P) :=
      le_centralizer_iff.mp ((show A ⊓ Y ≤ Y from inf_le_right).trans
        (h.cent.trans (centralizer_le (show rot y F ≤ F ⊔ rot y F from le_sup_right))))
    rintro _ ⟨t,ht,rfl⟩
    change y*t*y⁻¹ ∈ C (A ⊓ Y : Subgroup P)
    by_cases h : t ∈ F
    · exact fr (rot_in h)
    have e := fr (rot_in (g := y) (cosets s.sub s.idx hx xn ht h))
    exact ((C (A ⊓ Y : Subgroup P)).mul_mem_cancel_left
      ((C (A ⊓ Y : Subgroup P)).inv_mem xy)).mp (by simpa [mul_assoc] using e)
  have g := s.p.join (s.p.rot y)
  have cen : A ⊔ rot y A ≤ C (A ⊓ Y : Subgroup P) :=
    sup_le (fun _ a => mem_centralizer_iff.mpr fun _ b => (s.el.comm b.1 a).eq) commute
  have up := g.mono (Good.ofOpt L.choose_spec.flip)
    (fun _ h => fullcen L.choose_spec (g.sub h) (cen h)) a
  have := val_dual L.choose_spec a
  have := s.p.mono g le_sup_left a
  omega

private def Moves (X : Subgroup P) (a : P) :=
  mult X a = 2 ∧ a ∈ B X ∧ ∃ A F, Tiny X a A F ∧ ∃ g ∈ X, val X a (A ⊔ rot g A) = 2

private theorem Moves.tr [X.Normal] (e : X ≃* Y) (a : X) (m : Moves X a) :
    Moves Y (e a) := by
  obtain ⟨u,h,A,F,s,g,hg,v⟩ := m
  have b : send e (B X) = B Y := by
    rw [B,send,Rule.inside_subgroupOf,← Subgroup.map_map,centerRule.transport e]; rfl
  refine ⟨(mult_iso _ _).symm.trans u,b.le ⟨a,h,rfl⟩,_,_,
    ⟨s.p.tr e,s.q.tr e,s.el.tr e,send_le _ s.sub,?_,?_,?_⟩,e ⟨g,hg⟩,(e ⟨g,hg⟩).property,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := send e F))
    rw [card_rel (send_le e s.sub),send_card e s.p.sub,send_card e s.q.sub,
      ← s.idx,card_rel s.sub]
  · rw [val_send e a s.p.choose_spec,s.va]
  · rw [val_send e a s.q.choose_spec,s.vf]
  · rw [← send_rot e s.p ⟨g,hg⟩,← send_sup e s.p (s.p.rot g),
      val_send e a (s.p.join (s.p.rot g)).choose_spec,v]

private theorem SmallIdx (i : F ≤ A) (h : F.relIndex A ≤ 2) {a : P}
    (j : val X a F = 0) (k : val X a A = 1) : F.relIndex A = 2 := by
  have n := rel_ne_zero F A
  have t : F.relIndex A ≠ 1 := fun f => by
    rw [le_antisymm i (relIndex_eq_one.mp f),k] at j
    contradiction
  omega

private theorem idx_clip (p : Good X A) (q : Good X F) (t : Good X T)
    (i : F ≤ A) (k : F.relIndex A = 2) (r : Good X H) :
    ((F ⊓ T) ⊔ H : Subgroup P).relIndex ((A ⊓ T) ⊔ H) ≤ 2 := by
  have l : (A ⊓ T) ⊔ ((F ⊓ T) ⊔ H) = (A ⊓ T) ⊔ H := by
    rw [← sup_assoc,sup_eq_left.mpr (inf_le_inf_right T i)]
  rw [← l,prod_idx (bd X) (p.meet t).choose_spec ((q.meet t).join r).choose_spec]
  have h := relIndex_le_of_le_left
    (show F ⊓ T ≤ (F ⊓ T) ⊔ H from le_sup_left) (rel_ne_zero _ (A ⊓ T))
  rw [rel_inf_of_le (show A ⊓ T ≤ T from inf_le_right)] at h
  exact h.trans ((relIndex_le_of_le_right inf_le_left (rel_ne_zero F A)).trans_eq k)

private theorem Tiny.up (s : Tiny Y a A F) (l : Y ≤ X) (eq : mass X = mass Y)
    (same : mult X a = mult Y a) : Tiny X a A F := by
  refine ⟨s.p.up l eq,s.q.up l eq,s.el,s.sub,s.idx,?_,?_⟩
  · rw [val_up l eq s.p.choose_spec,(val_ext l eq same).1,s.va]
  rw [val_up l eq s.q.choose_spec,(val_ext l eq same).1,s.vf]

private theorem Tiny.clip (d : Data w) (s : Tiny w.M a A F) (ma : mult w.M a = 2)
    (same : mult w.M a = mult w.D a) {g : P} (ha : a ∈ w.R)
    (v : val w.M a (A ⊔ rot g A) = 2) :
    ∃ C K, Tiny w.D a C K ∧ val w.D a (C ⊔ rot g C) = 2 := by
  have aa := Good.ofOpt d.dmopt
  have tt := Good.ofOpt d.dmopt.flip
  have ct {L} (p : Good w.M L) (h : Elem L) :
      Good w.D ((L ⊓ w.D) ⊔ w.SD) ∧ Elem ((L ⊓ w.D) ⊔ w.SD) ∧
      val w.D a ((L ⊓ w.D) ⊔ w.SD) = val w.M a L := by
    obtain ⟨q,u⟩ := clamp p h inf_le_left d.md d.hd d.sd
    rw [d.kd] at q u
    refine ⟨q,u,?_⟩
    have i := val_up (a := a) inf_le_left d.md q.choose_spec
    rw [(val_ext inf_le_left d.md same).1,zero_add,
      (val_clip d same (p.meet aa).choose_spec).2.2,(val_clip d same p.choose_spec).2.1] at i
    exact i.symm
  obtain ⟨p,u,vp⟩ := ct s.p s.el
  obtain ⟨q,_,vq⟩ := ct s.q (fun _ h => s.el _ (s.sub h))
  rw [s.va] at vp
  rw [s.vf] at vq
  have i := sup_le_sup_right (inf_le_inf_right w.D s.sub) w.SD
  refine ⟨_,_,⟨p,q,u,i,SmallIdx i (idx_clip s.p s.q aa s.sub s.idx tt) vq vp,vp,vq⟩,?_⟩
  let L := A ⊓ w.D
  have l : Good w.M L := s.p.meet aa
  have e : val w.M a L = val w.M a A := (val_clip d same s.p.choose_spec).2.1
  have cg := mem_centralizer_iff.mp (mem_B.mp ha).2.2 g (mem_top _)
  have am := d.mopt.right (d.rule ha)
  have j := l.sup_eq s.p (s.p.rot g) inf_le_left e
  have k := (l.rot g).sup_eq (s.p.rot g) l (map_mono inf_le_left)
    (by rw [l.rv am g cg,s.p.rv am g cg,e])
  rw [sup_comm (rot g L),sup_comm (rot g A),j,v] at k
  have b := p.join (p.rot g)
  have h := (l.join (l.rot g)).mono (b.up inf_le_left d.md)
    (sup_le_sup le_sup_left (map_mono le_sup_left)) a
  rw [val_up (show w.D ≤ w.M from inf_le_left) d.md b.choose_spec,
    (val_ext (show w.D ≤ w.M from inf_le_left) d.md same).1] at h
  have y := b.lim a
  omega

private def Esc (w : Witness P) :=
  ∀ G, w.Intermediate G → ∃ A, Good G A ∧ Elem A ∧ ∃ g ∈ A, g ∉ w.N

private theorem Tiny.move (r : Reduced w x y a e) (d : Data w) (esc : Esc w)
    (t : Tiny w.D z A F) (m : mult w.N z = 2) (same : mult w.N z = mult w.D z)
    (hr : z ∈ w.R) {g : P} (v : val w.D z (A ⊔ rot g A) = 2) : Moves w.N z := by
  have mov (h : P) (i : h ∈ w.N) (j : val w.D z (A ⊔ rot h A) = 2) : Moves w.N z := by
    refine ⟨m,d.rwle hr,_,_,t.up inf_le_right d.nd same,h,i,?_⟩
    rw [val_up inf_le_right d.nd (t.p.join (t.p.rot h)).choose_spec,(val_ext inf_le_right d.nd same).1,j]
  by_cases n : g ∈ w.N
  · exact mov g n v
  obtain ⟨G,i,gg⟩ := w.covered g
  obtain ⟨L,l,u,h,hh,hn⟩ := esc G i
  have gh := l.sub hh
  have k := cosets i.1.le (w.index_line i).1 gh hn gg n
  have eq : mult G z = mult w.D z := by
    have ne : z ≠ ⁅g,x⁆ := by intro j; rw [j,r.zg d n] at m; contradiction
    rw [(g_inc d i gg n r.hx r.xn).2,if_neg ne,add_zero,same]
  have sub : w.D ≤ G := inf_le_right.trans i.1.le
  have gn : G.Normal := normal_of_index_eq_two (w.index_line i).2
  have s := t.up sub (d.mg _ i) eq
  have b : z ∈ B G := by
    have j := opt G
    rw [d.hg _ i,d.kg _ i] at j
    exact mem_B.mpr ⟨j.right hr,(mem_B.mp hr).2.1,j.cent hr⟩
  have u := s.rigid (by rw [eq,← same,m]) b l u hh
  rw [val_up sub (d.mg _ i) (t.p.join (t.p.rot h)).choose_spec,
    (val_ext sub (d.mg _ i) eq).1,zero_add] at u
  have cg := mem_centralizer_iff.mp (mem_B.mp hr).2.2 h (mem_top _)
  have zh := d.dopt.right (d.ww (d.rwle hr))
  have f := t.p.rot h
  have j := f.sup_eq (t.p.join f) (t.p.rot g) le_sup_right
    (by rw [t.p.rv zh h cg,u,t.va])
  have y' := (t.p.join (t.p.rot g)).mono ((t.p.join f).join (t.p.rot g))
    (sup_le_sup le_sup_left le_rfl) z
  have u' := (f.join (t.p.rot g)).lim z
  apply mov _ k
  rw [← (t.p.join (t.p.rot (h⁻¹*g))).rv zh h cg,rot_sup,← rot_mul,mul_inv_cancel_left]
  omega

private theorem Reduced.transfer (r : Reduced w x y a e) (d : Data w)
    (c : w.Branch 1 1) (esc : Esc w) {z : P} (h : Moves w.M z)
    (n : z ≠ ⁅y,x⁆) : Moves w.N z := by
  obtain ⟨m,b,A,F,s,g,_,v⟩ := h
  have za : z ≠ a := fun i => by rw [i,r.ma] at m; contradiction
  have h : mult w.M z = mult w.D z := by rw [r.hm,if_neg n,if_neg za,add_zero,add_zero]
  have ze : z ≠ e := by intro i; rw [h,i,r.de] at m; contradiction
  have t : mult w.N z = mult w.D z := by rw [r.hn,if_neg ze,add_zero]
  have hr := r.central d c b (supp_mem (by rw [← h,m]; decide))
  obtain ⟨Q,K,q,u⟩ := s.clip d m h hr v
  exact q.move r d esc (by rw [t,← h,m]) t hr u

private theorem esc_of_j (i : w.Intermediate H) (d : Data w) (m : mult H z = 2)
    (k : mult w.N z = 0) (v : Jval H z 2) :
    ∃ A, Good H A ∧ Elem A ∧ ∃ g ∈ A, g ∉ w.N := by
  obtain ⟨L,p,h,t⟩ := v
  by_contra! no
  have sub : L ≤ w.N := h w.N (fun A g u => fun _ a => no A g u _ a)
  have eq := (d.mg H i).trans d.nd.symm
  have q := d.nn.enlarge i.1.le
  rw [← eq] at q
  have b := val_dual q z
  have r := val_up (a := z) i.1.le eq (opt w.N)
  change val H z (cdH w.N) = val H z (cdK w.N) + mult w.N z at r
  rw [show cdH w.N = w.N from d.hn,d.kn,k] at r
  have := p.mono (Good.ofOpt q) sub z
  omega

private theorem esc_j (i : w.Intermediate H) (d : Data w)
    (m : mult H z = 2) (k : mult w.N z = 0)
    (p : Good H A) (u : Elem A) {g : P} (hg : g ∈ A) (n : g ∉ w.N) :
    Jval H z 2 := by
  have eq := (d.mg H i).trans d.nd.symm
  have q := d.nn.enlarge i.1.le
  rw [← eq] at q
  have a := Good.ofOpt q
  have b := Good.ofOpt q.flip
  have r := val_up (a := z) i.1.le eq (opt w.N)
  change val H z (cdH w.N) = val H z (cdK w.N) + mult w.N z at r
  rw [show cdH w.N = w.N from d.hn,d.kn,k] at r
  have t := p.join b
  refine ⟨_,t,(Hall.el p u).sup (Hall.el b (fun _ h => (mem_B.mp h).2.1)),?_⟩
  have j : A ⊔ w.W ⊔ w.N = H := by
    refine le_antisymm (sup_le t.sub i.1.le) (fun x hx => ?_)
    by_cases e : x ∈ w.N
    · exact mem_sup_right e
    have l := cosets i.1.le (w.index_line i).1 (p.sub hg) n hx e
    exact ((A ⊔ w.W ⊔ w.N : Subgroup P).mul_mem_cancel_left
      (inv_mem (mem_sup_left (mem_sup_left hg)))).mp (mem_sup_right l)
  have L := t.v a z
  rw [j,show val H z H = mult H z by unfold val mult; rw [d.hg H i]] at L
  have := b.mono (t.meet a) (le_inf le_sup_right d.nopt.right) z
  omega

private theorem Plane.esc (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (n : a ≠ ⁅y,x⁆) (v : Jval w.D a 2) :
    Esc w := by
  obtain ⟨K,p,h,j⟩ := r.jmove d n v
  have l : ∃ A, Good w.M A ∧ Elem A ∧ ∃ g ∈ A, g ∉ w.D := by
    by_contra! bad
    have sub : K ≤ w.D := h w.D (fun A q u => fun _ a => bad A q u _ a)
    have k := p.mono (Good.ofOpt d.dmopt) sub ⁅y,x⁆
    have b := d.sv ⁅y,x⁆
    have t := val_dual d.dmopt ⁅y,x⁆
    rw [r.hm,r.dz,if_pos rfl,if_neg n.symm] at t
    rw [r.dz] at b
    omega
  obtain ⟨A,q,u,g,hg,gn⟩ := l
  have ng : g ∉ w.N := fun t => gn ⟨q.sub hg,t⟩
  obtain ⟨G,i,gg⟩ := w.covered g
  have ah := s.el_le r d c q u
  have sub : H ≤ G := by
    intro t ht
    by_cases k : t ∈ w.D
    · exact i.1.le k.2
    have j := cosets s.lo.le (inv_pair d.dmopt s.opt (half s.lo s.hi d.dm).1
      (bd _) s.lo.le).1 (ah hg) gn ht k
    exact (G.mul_mem_cancel_left (G.inv_mem gg)).mp (i.1.le j.2)
  have t := q.choose_spec.join s.opt.flip (bd _)
  have q' : Good G (A ⊔ T) := by
    refine ⟨q.choose ⊓ H,?_⟩
    rw [d.mg G i,← d.md]
    exact (O4.Small.rest t (sup_le ah ((s.high d).le.trans (d.dopt.right.trans s.lo.le)))
      inf_le_right).enlarge sub
  have u' : Elem (A ⊔ T : Subgroup P) := by
    intro t ht
    obtain ⟨b,hb,z,hz,rfl⟩ := product_mem (bd _) q.choose_spec s.opt.flip ht
    have co : Commute b z := mem_centralizer_iff.mp (s.opt.cent hz) _ (ah hb)
    rw [co.mul_pow,u _ hb,(mem_B.mp ((s.high d).le hz)).2.1,one_mul]
  have gm := (g_inc d i gg ng r.hx r.xn).2
  have k := r.zg d ng
  have gg' : mult G ⁅g,x⁆ = 2 := by rw [gm,k,if_pos rfl]
  have l := esc_j i d gg' k q' u' (mem_sup_left hg) ng
  intro L o
  obtain ⟨b,hb,bn⟩ := SetLike.exists_of_lt o.1
  have lm := (g_inc d o hb bn r.hx r.xn).2
  have z := r.zg d bn
  by_cases f : mult L ⁅g,x⁆ = 2 ∧ Jval L ⁅g,x⁆ 2
  · exact esc_of_j o d f.1 k f.2
  have q := compare (R := fun X t => mult X t = 2 ∧ Jval X t 2)
    (x := ⁅g,x⁆) (y := ⁅b,x⁆) (w.overIso G L i.1 i.2 o.1 o.2).some
    (fun t j => ⟨(mult_iso _ _).symm.trans j.1,j.2.tr _⟩)
    (fun z h => by by_contra k; have := (outside k).symm.trans h.1; contradiction)
    ⟨gg',l⟩ f (by
      intro t h n
      have same : mult L t = mult w.N t := by rw [lm,if_neg n,add_zero]
      have tt : t ≠ ⁅g,x⁆ := by intro j; have := h.1; rw [same,j,k] at this; contradiction
      exact ⟨by rw [gm,if_neg tt,← same,h.1],
        (h.2.down o.1.le ((d.mg _ o).trans d.nd.symm) d.hn d.wn same).up i.1.le
          ((d.mg _ i).trans d.nd.symm)⟩)
  exact esc_of_j o d q.1 z q.2

variable {Z : Subgroup P}

-- The absence test turns agreement modulo Z into exact agreement
-- on a member with no nonidentity colour from Z.
private def Silent (Z A : Subgroup P) (b : P) :=
  ∀ v ∈ A, ⁅b,v⁆ ∈ Z

private theorem silent_iff [Z.Normal] : Silent Z A b ↔
    A ≤ (centralizer ({QuotientGroup.mk' Z b} : Set (P ⧸ Z))).comap (QuotientGroup.mk' Z) := by
  let π := QuotientGroup.mk' Z
  have h (g : P) : ⁅b,g⁆ ∈ Z ↔ π g ∈ centralizer ({π b} : Set (P ⧸ Z)) := by
    rw [mem_centralizer_singleton_iff,eq_comm,← commutatorElement_eq_one_iff_mul_comm,
      ← map_commutatorElement,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  exact ⟨fun s g i => (h g).mp (s g i),fun s g i => (h g).mpr (s i)⟩

private theorem Silent.join [Z.Normal] (s : Silent Z A b) (t : Silent Z H b) :
    Silent Z (A ⊔ H) b := silent_iff.mpr (sup_le (silent_iff.mp s) (silent_iff.mp t))

private theorem Silent.rot [Z.Normal] (s : Silent Z A b) (g : P) :
    Silent Z (O8.rot g A) (g*b*g⁻¹) := by
  rintro _ ⟨v,hv,rfl⟩
  change ⁅MulAut.conj g b,MulAut.conj g v⁆ ∈ Z
  rw [← map_commutatorElement]
  exact (inferInstance : Z.Normal).conj_mem _ (s _ hv) g

private theorem Silent.change (s : Silent Z A b) {t : P} (h : b⁻¹*t ∈ C A) : Silent Z A t :=
  fun v hv => by
    rw [drop_factor (x := b) (mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp h _ hv).symm)]
    exact s _ hv

private theorem Silent.intro (h : b ∈ C A) : Silent Z A b :=
  fun v hv => by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp h _ hv).symm]
    exact one_mem _

private def Void (w : Witness P) (Z K : Subgroup P) :=
  ∀ t ∈ Z, t ≠ 1 → val w.D t K = 0

private theorem Void.down (h : Void w Z K) (p : Good w.D A) (q : Good w.D K) (i : A ≤ K) :
    Void w Z A := fun t ht n => Nat.eq_zero_of_le_zero ((p.mono q i t).trans_eq (h _ ht n))

private theorem Silent.diff [Z.Normal] (d : Data w) (s : Silent Z K b)
    (u : Silent Z K p) (p' : Opt w.D (mass w.D) K Y)
    (h : Void w Z K) (i : b⁻¹*p ∈ w.D) : b⁻¹*p ∈ Y := by
  let π := QuotientGroup.mk' Z
  apply fullcen p' i
  apply absent i d.dopt.flip p' (by rw [← d.kd]; exact bottom_opt p')
    (d.dopt.flip.cent i)
  intro v hv n
  have j : ⁅v,b⁻¹*p⁆ ∈ Z := by
    have sv : π v * π b = π b * π v :=
      mem_centralizer_singleton_iff.mp ((silent_iff.mp s) hv)
    have uv : π v * π p = π p * π v :=
      mem_centralizer_singleton_iff.mp ((silent_iff.mp u) hv)
    rw [← QuotientGroup.ker_mk' Z,MonoidHom.mem_ker,map_commutatorElement,map_mul,map_inv]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (((show Commute (π v) (π b) from sv).inv_right.mul_right uv).eq)
  rw [h _ j n,← d.kd,val_at_bottom]

private theorem lower_pair (d : Data w) (p : Opt w.M (mass w.M) A T) :
    Opt w.D (mass w.D) ((A ⊓ w.D) ⊔ w.SD) ((T ⊓ w.D) ⊔ w.SD) := by
  have h := (p.flip.join d.dmopt.flip (bd _)).flip.join d.dmopt.flip (bd _)
  have k : (T ⊔ w.SD) ⊓ w.D = (T ⊓ w.D) ⊔ w.SD := by
    refine le_antisymm ?_ (sup_le (inf_le_inf_right _ le_sup_left)
      (le_inf le_sup_right d.dopt.right))
    rintro v ⟨hv,iv⟩
    obtain ⟨a,ha,s,hs,rfl⟩ := product_mem (bd _) p.flip d.dmopt.flip hv
    exact mul_mem (mem_sup_left ⟨ha,(w.D.mul_mem_cancel_right (d.dopt.right hs)).mp iv⟩)
      (mem_sup_right hs)
  rw [k,d.md] at h
  exact O4.Small.rest h (sup_le inf_le_right d.dopt.right) (sup_le inf_le_right d.dopt.right)

private theorem displace (w : Witness P) (p g : P) : p⁻¹ * (g*p*g⁻¹) ∈ w.D := by
  simpa [commutatorElement_def,mul_assoc] using comm_kl w p⁻¹ g

private theorem Plane.zfix (s : Plane w x z a H T) (d : Data w)
    (p : Opt w.M (mass w.M) E A) (q : Opt w.M (mass w.M) F J)
    (u : Elem E) (v : Elem F) (i : E ≤ H) (j : F ≤ H)
    (kt : T ≤ F) (zr : z ∈ w.R)
    {b t : P} (hb : b ∈ E) (ht' : t ∈ F) (n : b ∉ w.D) (o : t ∉ w.D)
    (dz : mult w.D z = 0) : ¬ E ⊓ F ≤ w.D := by
  let L := ⁅H,w.SD⁆
  have c : L ≤ w.R := by
    intro x hx
    rcases (s.bot x).mp hx with h|h
    · rw [h]; exact one_mem _
    exact h.symm ▸ zr
  have ln : L.Normal := by
    constructor
    intro x hx g
    rw [mem_centralizer_iff.mp (mem_B.mp (c hx)).2.2 g (mem_top _),mul_inv_cancel_right]
    exact hx
  have ce := lower_pair d p
  have cf := lower_pair d q
  have z1 : Silent L ((A ⊓ w.D) ⊔ w.SD) b :=
    Silent.join (Silent.intro (centralizer_le inf_le_left (p.flip.cent hb)))
      (fun _ k => commutator_mem_commutator (i hb) k)
  have z2 : Silent L ((J ⊓ w.D) ⊔ w.SD) t :=
    Silent.join (Silent.intro (centralizer_le inf_le_left (q.flip.cent ht')))
      (fun _ k => commutator_mem_commutator (j ht') k)
  have qq := (ce.join cf (bd _)).flip
  have vo : Void w L _ := fun x h n =>
    Nat.eq_zero_of_le_zero ((Good.ofOpt qq).lim x |>.trans_eq (by
      rw [((s.bot x).mp h).resolve_left n,dz]))
  have bt := cosets s.lo.le (inv_pair d.dmopt s.opt (half s.lo s.hi d.dm).1 (bd _)
    s.lo.le).1 (i hb) n (j ht') o
  have eq := Silent.diff d (b := b) (p := t)
    (K := ((A ⊓ w.D) ⊔ w.SD) ⊓ ((J ⊓ w.D) ⊔ w.SD)) (fun v hv => z1 _ hv.1)
    (fun v hv => z2 _ hv.2) qq vo bt
  obtain ⟨g,hg,k,hk,e⟩ := product_mem (bd _) ce cf eq
  obtain ⟨l,hl,r,hr,rfl⟩ := product_mem (bd _) ((p.flip.join d.dmopt.flip (bd _)).flip)
    d.dmopt.flip hg
  obtain ⟨m,hm,s',hs',rfl⟩ := product_mem (bd _) ((q.flip.join d.dmopt.flip (bd _)).flip)
    d.dmopt.flip hk
  let y := b*l
  let x := t*m⁻¹
  have hy : y ∈ E := E.mul_mem hb hl.1
  have hx : x ∈ F := F.mul_mem ht' (F.inv_mem hm.1)
  have yn : y ∉ w.D := fun f => n ((w.D.mul_mem_cancel_right hl.2).mp f)
  have xy : y⁻¹*x ∈ w.SD := by
    have h : t = b*(l*r*(m*s')) := by rw [e,mul_inv_cancel_left]
    have a := mem_centralizer_iff.mp (d.dopt.cent hs') _ hm.2
    unfold y x
    rw [h,a]
    convert w.SD.mul_mem hr hs' using 1
    group
  have iy := inv_eq_of_mul_eq_one_right (show y*y = 1 by rw [← pow_two,u _ hy])
  have ix := inv_eq_of_mul_eq_one_right (show x*x = 1 by rw [← pow_two,v _ hx])
  have iv := inv_eq_of_mul_eq_one_right (show y⁻¹*x*(y⁻¹*x) = 1 by
    rw [← pow_two,(mem_B.mp xy).2.1])
  have co : y⁻¹*x ∈ T := by
    apply fullcen s.opt (d.dmopt.right xy)
    refine mem_centralizer_iff.mpr fun f hf => ?_
    let R := centralizer ({y⁻¹*x} : Set P)
    have dR : w.D ≤ R := fun _ h => mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (d.dopt.cent xy) _ h)
    apply mem_centralizer_singleton_iff.mp
    by_cases h : f ∈ w.D
    · exact dR h
    have ry : y ∈ R := by
      apply mem_centralizer_singleton_iff.mpr
      rw [mul_inv_rev,ix,inv_inv] at iv
      conv_rhs => rw [← iv, mul_assoc,← pow_two,u _ hy,mul_one]
      rw [← mul_assoc,mul_inv_cancel,one_mul]
    exact (R.mul_mem_cancel_left (R.inv_mem ry)).mp
      (dR (cosets s.lo.le (inv_pair d.dmopt s.opt (half s.lo s.hi d.dm).1 (bd _)
        s.lo.le).1 (i hy) yn hf h))
  intro l
  exact yn (l ⟨hy,F.inv_mem_iff.mp ((F.mul_mem_cancel_right hx).mp (kt co))⟩)

private theorem Plane.inactive (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (n : a ≠ ⁅y,x⁆) : ¬ Moves w.M ⁅y,x⁆ := by
  rintro ⟨m,b,A,F,t,g,gm,v⟩
  let z := ⁅y,x⁆
  have h := Good.ofOpt s.opt
  have l := Good.ofOpt d.dmopt
  have k := Good.ofOpt d.dmopt.flip
  have i := Good.ofOpt s.opt.flip
  have u := d.sv z
  have z0 : mult w.D z = 0 := r.dz
  have j := val_dual d.dmopt z
  have e := val_dual s.opt z
  have a' := s.vz
  have zt : val w.M z T = 0 := by unfold z at *; omega
  have zd : val w.M z w.D = 1 := by unfold z at *; omega
  have zr := w_bracket d r.hx r.xn y
  have co := mem_centralizer_iff.mp (mem_B.mp zr).2.2 g (mem_top _)
  have zm := (mem_B.mp b).1
  have q := t.p.rot g
  have u' := t.el.rot g
  have l' := t.p.rv zm g co
  have va := t.va
  have I := s.el_le r d c t.p t.el
  have J := s.el_le r d c q u'
  have aux (L) (p : Good w.M L) (e : Elem L) (sub : L ≤ H) :
      Elem (L ⊔ T : Subgroup P) := by
    intro v hv
    obtain ⟨j,hj,b,hb,rfl⟩ := product_mem (bd _) p.choose_spec s.opt.flip hv
    have comm : Commute j b := mem_centralizer_iff.mp (s.opt.cent hb) _ (sub hj)
    rw [comm.mul_pow,e _ hj,(mem_B.mp ((s.high d).le hb)).2.1,one_mul]
  have P' := t.p.join i
  have Q' := q.join i
  have Z (L) (p : Good w.M L) : val w.M z (L ⊔ T) = val w.M z L := by
    rw [sup_comm]; exact cut_sub_val i p zt
  have O := P'.v Q' z
  have U := (t.p.join q).mono (P'.join Q') (sup_le_sup le_sup_left le_sup_left) z
  rw [Z _ t.p,Z _ q] at O
  have D : ¬ A ≤ w.D := by
    intro h
    have u : rot g A ≤ w.D := by
      rintro _ ⟨v,hv,rfl⟩
      exact (inferInstance : w.D.Normal).conj_mem _ (h hv) g
    have := (t.p.join q).mono l (sup_le h u) z
    exact (by unfold z at *; omega)
  obtain ⟨v,hv,vn⟩ := SetLike.not_le_iff_exists.mp D
  have gn : g*v*g⁻¹ ∉ w.D := by
    intro j
    exact vn (by simpa [mul_assoc] using (inferInstance : w.D.Normal).conj_mem _ j g⁻¹)
  have ne := s.zfix d P'.choose_spec Q'.choose_spec (aux _ t.p t.el I) (aux _ q u' J)
    (sup_le I ((s.high d).le.trans (d.dopt.right.trans s.lo.le)))
    (sup_le J ((s.high d).le.trans (d.dopt.right.trans s.lo.le))) le_sup_right zr
    (mem_sup_left hv) (mem_sup_left (rot_in (g := g) hv)) vn gn r.dz
  have L := P'.meet Q'
  have lo : w.D < ((A ⊔ T) ⊓ (rot g A ⊔ T)) ⊔ w.D :=
    ⟨le_sup_right,fun sub => ne (le_sup_left.trans sub)⟩
  have hh := (L.join l)
  have hi : H ≤ ((A ⊔ T) ⊓ (rot g A ⊔ T)) ⊔ w.D := by
    rcases s.only r d c hh le_sup_right with r|r|r
    · exact (lo.ne r.symm).elim
    · exact r.ge
    exact s.hi.le.trans r.ge
  have h1 := h.mono hh hi z
  have h2 := L.v l z
  unfold z at *
  omega

private theorem Plane.stationary (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (n : a ≠ ⁅y,x⁆)
    (t : Tiny w.D a A F) (g : P) : val w.D a (A ⊔ rot g A) ≠ 2 := by
  intro v
  have esc := s.esc r d c n ⟨_,t.p.join (t.p.rot g),
    (Hall.el t.p t.el).sup (Hall.el (t.p.rot g) (t.el.rot g)),v.ge⟩
  have i := r.central d c (s.au d) (r.as n)
  have same : mult w.N a = mult w.D a := by rw [r.hn,if_neg r.ae.symm,add_zero]
  have m := t.move r d esc (same.trans (r.ca.resolve_left n).2) same i v
  exact s.inactive r d c n (compare (R := Moves) (x := a) (y := ⁅y,x⁆) w.iso.some.symm
    (fun a h => h.tr _ a) (fun z h => (mem_B.mp h.2.1).1) m
    (fun h => by have := h.1; rw [r.ma] at this; contradiction)
    (fun _ h j => r.transfer d c esc h j))

private theorem Lift.lt (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) :
    F < F ⊔ T ∧ F ⊔ T < E ∧ p ∉ F ⊔ T := by
  have ft : F < F ⊔ T := by
    refine ⟨le_sup_left,fun h => (s.low d).not_ge ?_⟩
    rw [← l.fs]
    exact le_inf (le_sup_right.trans h) (s.high d).le
  have no : p ∉ F ⊔ T := by
    intro hp
    obtain ⟨t,ht,u,hu,rfl⟩ := product_mem (bd _) s.opt.flip l.v
      (show p ∈ T ⊔ F by rwa [sup_comm])
    have h := cent_eq (p := t) (q := t*u) (b := b) (by
      rw [inv_mul_cancel_left]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (l.v.cent l.bb) _ hu))
    have q := l.qq
    rw [h] at q
    rcases (s.top _).mp (commutator_mem_commutator (l.v.right l.bb) ht) with k|k
    · exact r.cyc.ne (by rw [← q,k]; simp [commutatorElement_def])
    exact r.cyc.ne (by
      rw [← q,k]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp (d.mopt.cent (s.au d)) _ (l.v.right l.bb)))
  exact ⟨ft,⟨sup_le l.h l.ts,fun z => no (z l.pp)⟩,no⟩

private theorem Lift.inner (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w)
    {g : P} (hg : g ∈ J) (gh : g ∈ H) : ⁅g,p⁆ = 1 ∨ ⁅g,p⁆ = a := by
  have t := l.v.join s.opt.flip (bd _)
  have i := l.lt r s d
  have idx := (inv_pair t l.u (half i.1 i.2.1 l.k).2 (bd _) i.2.1.le).2
  by_cases n : g ∈ A
  · exact .inl (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (l.u.cent n) _ l.pp).symm)
  have sq : b^2 ∈ J ⊓ H := by
    refine ⟨J.pow_mem l.bb _,?_⟩
    have h := (inv_pair s.opt d.mm (half s.lo s.hi d.dm).2 (bd _) s.hi.le).1
    have bm := l.v.right l.bb
    simpa [pow_two] using O4.twoCoset h bm (w.M.inv_mem bm) l.out (mt inv_mem_iff.mp l.out)
  have iv := inv_eq_of_mul_eq_one_right (show ⁅b,p⁆ * ⁅b,p⁆ = 1 by
    rw [← pow_two,l.el _ (i.2.1.le l.q)])
  have u : ⁅b^2,p⁆ = a := by
    calc
      _ = b * ⁅b,p⁆ * b⁻¹ * ⁅b,p⁆ := by
        simp only [commutatorElement_def,pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      _ = a := by rw [← l.qq,commutatorElement_def b ⁅b,p⁆,iv]
  have bn : b^2 ∉ A := fun h => r.cyc.ne (u.symm.trans
    (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (l.u.cent h) _ l.pp).symm))
  exact .inr ((drop_factor (x := b^2) (mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp (l.u.cent (cosets (O4.Small.reverse t l.u (bd _) i.2.1.le)
      idx sq bn ⟨hg,gh⟩ n)) _ l.pp).symm)).trans u)

private theorem bracket_mul {g h t : P} (co : g * ⁅h,t⁆ = ⁅h,t⁆ * g) :
    ⁅g*h,t⁆ = ⁅h,t⁆ * ⁅g,t⁆ := by
  calc
    _ = g * ⁅h,t⁆ * g⁻¹ * ⁅g,t⁆ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [co,mul_inv_cancel_right]

private theorem Lift.choose (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) (c : w.Branch 1 1) :
    ∃ b', Lift w a H T E F A J p b' ∧ mult w.D (a * ⁅b',x⁆) = 0 := by
  by_cases j : mult w.D (a * ⁅b,x⁆) = 0
  · exact ⟨_,l,j⟩
  have jm : J ⊔ w.D = w.M := by
    have q := Good.ofOpt (l.v.flip.join d.dmopt (bd _))
    rcases s.only r d c q le_sup_right with h|h|h
    · exact (l.out (s.lo.le (h.le (mem_sup_left l.bb)))).elim
    · exact (l.out (h.le (mem_sup_left l.bb))).elim
    exact h
  obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt s.lo
  obtain ⟨v,hv,t,ht,e⟩ := product_mem (bd _) l.v.flip d.dmopt (jm.ge (s.opt.left hu))
  have vh := (H.mul_mem_cancel_right (s.lo.le ht)).mp (e.symm ▸ hu)
  have vn : v ∉ w.D := fun h => un (e ▸ w.D.mul_mem h ht)
  have z := s.lab _ vh vn
  have w' := w_bracket d r.hx r.xn v
  have e' := bracket_mul (mem_centralizer_iff.mp (mem_B.mp w').2.2 b (mem_top _))
  have q' : mult w.D (a * ⁅b*v,x⁆) = 0 := by
    by_contra k
    apply r.zout d c
    apply r.ds
    have h := (supp w.D).mul_mem (supp_mem (Nat.pos_of_ne_zero k))
      ((supp w.D).inv_mem (supp_mem (Nat.pos_of_ne_zero j)))
    rw [e',← mul_assoc a,mem_centralizer_iff.mp (mem_B.mp w').2.2 a (mem_top _),
      mul_assoc ⁅v,x⁆ a,mul_inv_cancel_right,z] at h
    exact h
  have gv : b*v ∈ J := J.mul_mem l.bb hv
  have go : b*v ∉ H := fun h => l.out ((H.mul_mem_cancel_right vh).mp h)
  have f := l.inner r s d hv vh
  have k : ⁅v,p⁆ ∈ w.U := by rcases f with h|h <;> rw [h]; exact one_mem _; exact s.au d
  have bm := l.v.right l.bb
  have q := bracket_mul (mem_centralizer_iff.mp (d.mopt.cent k) _ bm)
  have ih := bottom_opt l.v
  rw [d.km] at ih
  have u := (F ⊔ T : Subgroup P).mul_mem (mem_sup_left (ih k)) l.q
  have co : v ∈ C (F ⊔ T : Subgroup P) := by
    have t := l.v.join s.opt.flip (bd _)
    exact t.cent ⟨hv,vh⟩
  have qq : ⁅b*v,⁅b*v,p⁆⁆ = a := by
    rw [q,drop_factor (x := b) (by
      rw [inv_mul_cancel_left]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp co _ u).symm)]
    rw [cent_eq (p := ⁅b,p⁆) (by
      rw [← mem_centralizer_iff.mp (d.mopt.cent k) _ (l.u.left ((l.lt r s d).2.1.le l.q)),
        inv_mul_cancel_left]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (d.mopt.cent k) _ bm).symm)]
    exact l.qq
  exact ⟨b*v,⟨l.u,l.v,l.h,l.el,l.sub,l.ts,l.fs,l.f0,l.f,l.ve,l.k,l.pp,gv,go,by rw [q]; exact u,qq⟩,q'⟩

private theorem Silent.merge [Z.Normal] (d : Data w) (k : Good w.D K)
    (l : Good w.D L) (z : Void w Z K) (s : Silent Z K b) (t : Silent Z L p)
    (j : b⁻¹*p ∈ w.D) : ∃ v, b⁻¹*v ∈ w.D ∧ Silent Z (K ⊔ L) v := by
  have h := (k.choose_spec.flip.join l.choose_spec.flip (bd _)).flip
  have u := Silent.diff d (b := b) (p := p) (K := K ⊓ L) (fun _ r => s _ r.1) (fun _ r => t _ r.2)
    h (z.down (k.meet l) k inf_le_left) j
  obtain ⟨v,hv,f,hf,e⟩ := product_mem (bd _) k.choose_spec.flip l.choose_spec.flip u
  have eq : p = b*(v*f) := by rw [e,mul_inv_cancel_left]
  refine ⟨b*v,by rw [inv_mul_cancel_left]; exact k.choose_spec.right hv,
    (s.change (by rw [inv_mul_cancel_left]; exact k.choose_spec.cent hv)).join (t.change ?_)⟩
  rw [eq,show (b*(v*f))⁻¹*(b*v) = f⁻¹ by group]
  exact l.choose_spec.cent (inv_mem hf)

private theorem Void.fix [Z.Normal] (d : Data w) (h : Void w Z K)
    (s : Silent Z K b) (p : Opt w.D (mass w.D) K Y) [K.Normal] (g : P) :
    b⁻¹*(g*b*g⁻¹) ∈ Y := by
  refine s.diff d (fun x hx => s.rot g x ?_) p h (displace _ _ _)
  simpa [mul_assoc] using rot_in (g := g)
    ((inferInstance : K.Normal).conj_mem _ hx g⁻¹)

private theorem Good.normal_dual (p : Opt w.D (mass w.D) K Y) [K.Normal] :
    Y.Normal := by
  constructor
  intro y hy g
  apply fullcen p ((inferInstance : w.D.Normal).conj_mem _ (p.right hy) g)
  refine mem_centralizer_iff.mpr fun t ht => ?_
  have k := mem_centralizer_iff.mp (p.cent hy) _ ((inferInstance : K.Normal).conj_mem _ ht g⁻¹)
  rw [inv_inv] at k
  calc
    _ = g*(g⁻¹*t*g*y)*g⁻¹ := by group
    _ = _ := by rw [k]; group

-- Glue compatible lifts on the largest colour-free member on which
-- some lift works. Conjugation invariance then gives normality.
private theorem Silent.glue [Z.Normal] (d : Data w) (zr : Z ≤ w.R)
    (h : Void w Z A) (s : Silent Z A b) (p : Opt w.D (mass w.D) A T) :
    ∃ K Y t, Opt w.D (mass w.D) K Y ∧ K.Normal ∧ A ≤ K ∧ Void w Z K ∧
      b⁻¹*t ∈ T ∧ Silent Z K t := by
  let f := fun L => Void w Z L ∧ ∃ t, b⁻¹*t ∈ w.D ∧ Silent Z L t
  obtain ⟨K,k,⟨z,t,bt,u⟩,max⟩ := largest f
    (A := A) ⟨h,b,by rw [inv_mul_cancel]; exact one_mem _,s⟩ (Good.ofOpt p) (by
      rintro L J l j ⟨g,v,hv,sv⟩ ⟨g',p,hp,sp⟩
      refine ⟨fun x hx n => by rw [cut_sub_val l j (g x hx n),g' x hx n],?_⟩
      have a : v⁻¹*p ∈ w.D := by simpa [mul_assoc] using w.D.mul_mem (w.D.inv_mem hv) hp
      obtain ⟨t,vt,r⟩ := sv.merge d l j g sp a
      exact ⟨t,by simpa [mul_assoc] using w.D.mul_mem hv vt,r⟩)
  have ak := max A (Good.ofOpt p) ⟨h,b,by rw [inv_mul_cancel]; exact one_mem _,s⟩
  refine ⟨_,_,t,k.choose_spec,?_,ak,z,s.diff d (fun _ i => u _ (ak i)) p h bt,u⟩
  constructor
  intro y hy g
  refine max _ (k.rot g) ⟨?_,g*t*g⁻¹,?_,u.rot g⟩ (rot_in hy)
  · intro l hl n
    rw [k.rv (d.dopt.right (d.ww (d.rwle (zr hl)))) g
      (mem_centralizer_iff.mp (mem_B.mp (zr hl)).2.2 _ (mem_top _)),z _ hl n]
  simpa [mul_assoc] using w.D.mul_mem bt (displace w t g)

private theorem Plane.ar (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) : a ∈ w.R := by
  by_cases h : a = ⁅y,x⁆
  · rw [h]; exact w_bracket d r.hx r.xn y
  exact r.central d c (s.au d) (r.as h)

private theorem Plane.bx (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (bm : b ∈ w.M) (bo : b ∉ H) : ⁅b,x⁆ ≠ a := by
  intro i
  have bn : b ∉ w.N := fun k => bo (s.lo.le ⟨bm,k⟩)
  rcases r.ca with h|⟨_,v⟩
  · obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt s.lo
    have j : b*u⁻¹ ∉ w.N := fun k => bo ((H.mul_mem_cancel_right (H.inv_mem hu)).mp
      (s.lo.le ⟨w.M.mul_mem bm (w.M.inv_mem (s.opt.left hu)),k⟩))
    obtain ⟨G,g,k⟩ := w.covered (b*u⁻¹)
    have z := bracket_mul (mem_centralizer_iff.mp (mem_B.mp (w_bracket d r.hx r.xn u)).2.2
      (b*u⁻¹) (mem_top _))
    rw [inv_mul_cancel_right,s.lab u hu un,i,h] at z
    exact (g_inc d g k j r.hx r.xn).1 (mul_left_cancel (z.symm.trans (mul_one _).symm))
  have f := r.zg d bn
  rw [i,r.hn,v] at f
  omega

private theorem Plane.silent (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) [Z.Normal] (bm : b ∈ w.M) (az : a ∈ Z) (xz : ⁅b,x⁆ ∈ Z) :
    Silent Z w.SD b := by
  have h : T.relIndex w.SD = 2 :=
    (inv_pair d.dmopt s.opt (half s.lo s.hi d.dm).1 (bd _) s.lo.le).2
  have xt : x ∉ T := by
    intro xt
    obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt s.lo
    obtain ⟨G,g,k⟩ := w.covered u
    exact (g_inc d g k (fun t => un ⟨s.opt.left hu,t⟩) r.hx r.xn).1
      (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp (s.opt.cent xt) _ hu))
  have t : Silent Z T b := by
    intro y hy
    rcases (s.top _).mp (commutator_mem_commutator bm hy) with j|j
    · rw [j]; exact one_mem _
    rwa [j]
  have f : Silent Z (zpowers x) b := silent_iff.mpr (zpowers_le.mpr (by
    rw [mem_comap,mem_centralizer_singleton_iff,eq_comm,← commutatorElement_eq_one_iff_mul_comm,
      ← map_commutatorElement,← MonoidHom.mem_ker,QuotientGroup.ker_mk']; exact xz))
  intro v hv
  by_cases k : v ∈ T
  · exact t _ k
  have j := cosets (s.high d).le h (d.ww r.hx) xt hv k
  exact (f.join t) _ (((zpowers x ⊔ T : Subgroup P).mul_mem_cancel_left
    (inv_mem (mem_sup_left (mem_zpowers _)))).mp (mem_sup_right j))

private theorem line_center (w : Witness P) (ha : a ∈ w.R) :
    ∃ Z : Subgroup P, Z ≤ w.R ∧ a ∈ Z ∧ ∀ t ∈ Z, t = 1 ∨ t = a := by
  have sq := (mem_B.mp ha).2.1
  let Z : Subgroup P :=
    { carrier := {x | x = 1 ∨ x = a}
      one_mem' := .inl rfl
      mul_mem' := by rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [← pow_two,sq]
      inv_mem' := by
        rintro _ (rfl|rfl)
        · exact .inl inv_one
        exact .inr (inv_eq_of_mul_eq_one_right (by rw [← pow_two,sq])) }
  exact ⟨Z,fun x h => h.elim (fun i => by rw [i]; exact one_mem _) (fun i => i.symm ▸ ha),
    Or.inr rfl,fun _ h => h⟩

private theorem central_normal (w : Witness P) (h : Z ≤ w.R) : Z.Normal := by
  constructor
  intro t ht g
  rw [mem_centralizer_iff.mp (mem_B.mp (h ht)).2.2 g (mem_top _),mul_inv_cancel_right]
  exact ht

private theorem Plane.makeZ (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (bm : b ∈ w.M) (bo : b ∉ H)
    (zero : mult w.D (a * ⁅b,x⁆) = 0) :
    ∃ Z, Z ≤ w.R ∧ a ∈ Z ∧ Silent Z w.SD b ∧
      ∀ L, Good w.D L → val w.D a L = 0 → Void w Z L := by
  obtain ⟨V,u,h,k⟩ := line_center w (s.ar r d c)
  obtain ⟨W,v,t,j⟩ := line_center w (w_bracket d r.hx r.xn b)
  have wn := central_normal w v
  have l := sup_le u v
  have ln := central_normal w l
  have zn : mult w.D ⁅b,x⁆ = 0 := by
    have p := r.zg d (t := b) (fun g => bo (s.lo.le ⟨bm,g⟩))
    rw [r.hn] at p; omega
  refine ⟨_,l,mem_sup_left h,s.silent r d bm (mem_sup_left h) (mem_sup_right t),?_⟩
  intro L p q z hz nz
  obtain ⟨m,hm,n,hn,rfl⟩ := mem_sup_of_normal_right.mp hz
  rcases k _ hm with rfl|rfl <;> rcases j _ hn with rfl|rfl
  · simp at nz
  · rw [one_mul]; exact Nat.eq_zero_of_le_zero ((p.lim _).trans_eq zn)
  · rwa [mul_one]
  exact Nat.eq_zero_of_le_zero ((p.lim _).trans_eq zero)

private theorem Data.uw_of_bracket (d : Data w) (c : w.Branch 1 1)
    {u : P} (hu : u ∈ w.SD) (h : ∀ g : P, ⁅g,u⁆ ∈ w.R) : u ∈ w.U ⊔ w.W := by
  obtain ⟨L,i,j,p⟩ := cyclic_pair d c
  rw [← d.nd] at p
  obtain ⟨t,ht,o⟩ := w.square_outside c.full
  have tn : t ∉ w.D := fun e => o (w.M.pow_mem e.1 _)
  have k := (inv_pair d.dnopt p (half i j d.dn).1 (bd _) i.le).1
  have tl : t ∉ L := by
    intro v
    have l := O4.twoCoset k v (L.inv_mem v) tn (mt inv_mem_iff.mp tn)
    rw [inv_inv,← pow_two] at l
    exact o l.1
  have idx := (inv_pair p d.nn (half i j d.dn).2 (bd _) j.le).1
  have t2 : t^2 ∈ L := by
    simpa [pow_two] using O4.twoCoset idx ht (w.N.inv_mem ht) tl (mt inv_mem_iff.mp tl)
  have ce : ⁅t^2,u⁆ = 1 := by
    rw [pow_two,bracket_mul (mem_centralizer_iff.mp (mem_B.mp (h t)).2.2 t (mem_top _)),
      ← pow_two,(mem_B.mp (h t)).2.1]
  apply fullcen p (d.dnopt.right hu)
  refine mem_centralizer_iff.mpr fun v hv => ?_
  by_cases n : v ∈ w.D
  · exact mem_centralizer_iff.mp (d.dopt.cent hu) _ n
  have l := cosets i.le k t2 (fun h => o h.1) hv n
  rw [← drop_factor (y := v) (x := t^2) (mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp (d.dopt.cent hu) _ l))] at ce
  exact commutatorElement_eq_one_iff_mul_comm.mp ce

private theorem Lift.norm (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) :
    ∃ t, Lift w a H T E F A J t b ∧ (a = ⁅y,x⁆ ∨ t ∈ w.D) := by
  by_cases h : a = ⁅y,x⁆
  · exact ⟨p,l,.inl h⟩
  by_cases pd : p ∈ w.D
  · exact ⟨p,l,.inr pd⟩
  have n : ¬ F ≤ w.D := by
    intro i
    have hX := d.ww r.hx
    have k := l.inner r s d (fullcen l.v (d.dmopt.right hX)
      (centralizer_le i (d.dopt.cent hX))) (s.lo.le (d.dopt.right hX))
    have g := s.lab _ (l.sub l.pp) pd
    have f := w_bracket d r.hx r.xn p
    have inv := inv_eq_of_mul_eq_one_right (show ⁅p,x⁆ * ⁅p,x⁆ = 1 by
      rw [← pow_two,(mem_B.mp f).2.1])
    rw [commutatorElement_inv,g] at inv
    rw [inv] at k
    obtain ⟨G,i,gy⟩ := w.covered y
    exact h (k.resolve_left (g_inc d i gy r.yn r.hx r.xn).1).symm
  obtain ⟨f,hf,fn⟩ := SetLike.not_le_iff_exists.mp n
  have k := O4.twoCoset (inv_pair d.dmopt s.opt (half s.lo s.hi d.dm).1
    (bd _) s.lo.le).1 (l.sub l.pp) (l.sub (l.h hf)) pd fn
  have q : ⁅b,p*f⁻¹⁆ = ⁅b,p⁆ := cent_eq (by
    rw [inv_mul_cancel_left]
    exact mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (l.v.cent l.bb) _ (F.inv_mem hf)))
  exact ⟨_,⟨l.u,l.v,l.h,l.el,l.sub,l.ts,l.fs,l.f0,l.f,l.ve,l.k,
    E.mul_mem l.pp (E.inv_mem (l.h hf)),l.bb,l.out,by rw [q]; exact l.q,
    by rw [q]; exact l.qq⟩,.inr k⟩

private theorem Lift.sp (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) [Z.Normal] (az : a ∈ Z)
    (norm : a = ⁅y,x⁆ ∨ p ∈ w.D) :
    Silent Z ((J ⊓ w.D) ⊔ w.SD) p := by
  apply Silent.join
  · intro u hu
    have k : ⁅u,p⁆ ∈ Z := by
      rcases l.inner r s d hu.1 (s.lo.le hu.2) with i|i
      · rw [i]; exact one_mem _
      rwa [i]
    simpa only [commutatorElement_inv] using Z.inv_mem k
  rcases norm with h|h
  · intro u hu
    rcases (s.bot _).mp (commutator_mem_commutator (l.sub l.pp) hu) with i|i
    · rw [i]; exact one_mem _
    rw [i,← h]; exact az
  exact Silent.intro (d.dopt.flip.cent h)

private theorem Lift.tiny (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) (n : a ≠ ⁅y,x⁆)
    (hp : p ∈ w.D) :
    Tiny w.D a ((E ⊓ w.D) ⊔ w.SD) ((F ⊓ w.D) ⊔ w.SD) := by
  have k := l.v.join s.opt.flip (bd _)
  obtain ⟨ft,te,np⟩ := l.lt r s d
  have idx := (prod4 l.v l.u l.h l.k ft te).2
  have t := (s.high d).le.trans d.dopt.right
  have i : E ≤ F ⊔ w.D := by
    have j : F ⊔ T ≤ F ⊔ w.D := sup_le_sup_left t _
    intro u hu
    by_cases v : u ∈ F ⊔ T
    · exact j v
    exact ((F ⊔ w.D : Subgroup P).mul_mem_cancel_left (inv_mem (mem_sup_right hp))).mp
      (j (cosets te.le idx l.pp np hu v))
  have j := le_antisymm (sup_le i le_sup_right) (sup_le_sup_right l.h w.D)
  have g : ((F ⊔ T) ⊓ w.D) ⊔ w.SD = (F ⊓ w.D) ⊔ w.SD := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right
      (inf_le_inf_right _ le_sup_left) _)
    rintro _ ⟨u,v⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := product_mem (bd _) l.v s.opt.flip u
    exact mul_mem (mem_sup_left ⟨hx,(w.D.mul_mem_cancel_right (t hy)).mp v⟩)
      (mem_sup_right ((s.high d).le hy))
  have ix := idx_clip (Good.ofOpt l.u) (Good.ofOpt k) (Good.ofOpt d.dmopt)
    te.le idx (Good.ofOpt d.dmopt.flip)
  rw [g] at ix
  obtain ⟨q,h⟩ := clamp (Good.ofOpt l.u) l.el (show w.D ≤ w.M from inf_le_left)
    d.md d.hd d.sd
  rw [d.kd] at q h
  have va : val w.D a ((E ⊓ w.D) ⊔ w.SD) = 1 := by
    have w1 := val_sup l.u d.dmopt a
    rw [j] at w1
    have w2 := val_sup l.v d.dmopt a
    have lo := val_mono (l.u.flip.join d.dmopt.flip (bd _)).flip
      ((l.u.flip.join d.dmopt.flip (bd _)).flip.join d.dmopt.flip (bd _)) le_sup_left a
    have up := val_up (a := a) (show w.D ≤ w.M from inf_le_left) d.md q.choose_spec
    rw [d.kd] at up
    have vv := h.half q a
    have v := (r.ca.resolve_left n).2
    have sv := d.sv a
    have j := val_dual d.dmopt a
    have m := r.ma
    have f := l.f
    have e := l.ve
    omega
  have sub := sup_le_sup_right (inf_le_inf_right w.D l.h) w.SD
  exact ⟨q,Good.ofOpt (lower_pair d l.v),h,sub,SmallIdx sub ix l.f0 va,va,l.f0⟩

private theorem Tiny.fixed (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (n : a ≠ ⁅y,x⁆) (t : Tiny w.D a A F)
    (k : Good w.D K) [K.Normal] (v : val w.D a K = 0) (i : F ≤ K)
    (hp : p ∈ A) (g : P) : p⁻¹*(g*p*g⁻¹) ∈ K := by
  have kn := (inferInstance : K.Normal)
  by_cases h : p ∈ K
  · exact K.mul_mem (K.inv_mem h) (kn.conj_mem _ h g)
  have na := s.stationary r d c n t g
  have q := t.p.rot g
  have j := t.p.v q a
  have b := t.p.rv (d.dopt.right (d.uw (s.au d))) g
    (mem_centralizer_iff.mp (mem_B.mp (s.ar r d c)).2.2 g (mem_top _))
  have va := t.va
  have no : ¬ A ⊓ rot g A ≤ K := fun l => by
    have := (t.p.meet q).mono k l a
    omega
  obtain ⟨u,⟨hu,hg⟩,un⟩ := SetLike.not_le_iff_exists.mp no
  obtain ⟨y,hy,rfl⟩ := hg
  have yn : y ∉ K := fun l => un (kn.conj_mem _ l g)
  have pq := i (cosets t.sub t.idx hp (fun j => h (i j)) hu (fun j => un (i j)))
  have qp := kn.conj_mem _ (i (cosets t.sub t.idx hy (fun j => yn (i j)) hp
    (fun j => h (i j)))) g
  change p⁻¹ * (g*y*g⁻¹) ∈ K at pq
  rw [show p⁻¹*(g*p*g⁻¹) = p⁻¹*(g*y*g⁻¹) * (g*(y⁻¹*p)*g⁻¹) by group]
  exact K.mul_mem pq qp

private theorem commute_change {Q : Type} [Group Q] {u v k y : Q}
    (h : u*k = k*u) (j : v*y = y*v) (l : k*y = y*k) :
    ⁅u*y,v*k⁆ = ⁅u,v⁆ := by
  calc
    _ = u*(y*v)*k*y⁻¹*u⁻¹*k⁻¹*v⁻¹ := by simp only [commutatorElement_def]; group
    _ = u*v*(y*k)*y⁻¹*u⁻¹*k⁻¹*v⁻¹ := by rw [← j]; group
    _ = u*v*k*u⁻¹*k⁻¹*v⁻¹ := by rw [← l]; group
    _ = _ := by
      have co : Commute u k := h
      rw [mul_assoc (u*v) k,← co.inv_left.eq,commutatorElement_def]
      group

private theorem bracket_fixed [Z.Normal] (o : Opt w.D (mass w.D) K Y)
    (sb : Silent Z K b) (sp : Silent Z Y p) (g : P)
    (h : b⁻¹*(g*b*g⁻¹) ∈ Y) (j : p⁻¹*(g*p*g⁻¹) ∈ K) :
    ⁅g,⁅b,p⁆⁆ ∈ Z := by
  let π := QuotientGroup.mk' Z
  let f := MulAut.conj g
  let k := p⁻¹ * f p
  let y := b⁻¹ * f b
  have bk : π b * π k = π k * π b :=
    (mem_centralizer_singleton_iff.mp (silent_iff.mp sb j)).symm
  have py : π p * π y = π y * π p :=
    (mem_centralizer_singleton_iff.mp (silent_iff.mp sp h)).symm
  have ky : π k * π y = π y * π k := by
    rw [← map_mul,← map_mul]
    exact congrArg π (mem_centralizer_iff.mp (o.cent h) _ j)
  have eq : π (f ⁅b,p⁆) = π ⁅b,p⁆ := by
    rw [map_commutatorElement,map_commutatorElement,map_commutatorElement,
      show f b = b*y by unfold y; rw [mul_inv_cancel_left],
      show f p = p*k by unfold k; rw [mul_inv_cancel_left],map_mul,map_mul]
    exact commute_change bk py ky
  rw [← QuotientGroup.ker_mk' Z,MonoidHom.mem_ker]
  change π (f ⁅b,p⁆ * ⁅b,p⁆⁻¹) = 1
  rw [map_mul,map_inv,eq,mul_inv_cancel]

private theorem Void.center (d : Data w) (v : Void w Z K)
    (o : Opt w.D (mass w.D) K Y) {q : P} (h : q ∈ K)
    (co : ∀ g : P, ⁅g,q⁆ ∈ Z) : q ∈ w.SD := by
  rw [← d.cp]
  refine absent (o.left h) o.flip d.dopt o.right (o.flip.cent h) ?_
  intro t _ n
  have i := val_dual o ⁅t,q⁆
  rw [v _ (co t) n,add_zero] at i
  unfold mult at i
  rw [show cdH w.D = w.D from d.hd] at i
  exact i.symm

private theorem Plane.final (r : Reduced w x y a e) (s : Plane w x ⁅y,x⁆ a H T)
    (d : Data w) (c : w.Branch 1 1) (bm : b ∈ w.M) (bo : b ∉ H)
    {q : P} (h : q ∈ w.SD) (co : ∀ g : P, ⁅g,q⁆ ∈ w.R) (eq : ⁅b,q⁆ = a) : False := by
  have wn : w.W.Normal := centerRule.inside_normal _
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_sup_of_normal_right.mp (d.uw_of_bracket c h co)
  have cm := mem_centralizer_iff.mp (d.dopt.cent (d.uw hu)) _ (d.dopt.right (d.ww ht))
  rw [← cm,cent_eq (p := t) (q := t*u) (b := b) (by
    rw [inv_mul_cancel_left]
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (d.mopt.cent hu) _ bm).symm)] at eq
  by_cases n : t ∈ w.R
  · exact r.cyc.ne (eq.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_B.mp n).2.2 _ (mem_top _))))
  have k := cosets d.rwle d.rw' r.hx r.xn ht n
  exact s.bx r d bm bo ((cent_eq (p := x) (q := t) (b := b)
    (mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp
      (mem_B.mp k).2.2 _ (mem_top _)).symm)).symm.trans eq)

-- In both remaining cases glue the b-lifts. The opposite lift p is
-- fixed modulo K either by absence (§5) or by the motion test (§8).
private theorem Lift.close (r : Reduced w x y a e) (l : Lift w a H T E F A J p b)
    (s : Plane w x ⁅y,x⁆ a H T) (d : Data w) (c : w.Branch 1 1)
    (norm : a = ⁅y,x⁆ ∨ p ∈ w.D) (zero : mult w.D (a * ⁅b,x⁆) = 0) : False := by
  have bm := l.v.right l.bb
  obtain ⟨Z,zr,az,sb,vo⟩ := s.makeZ r d c bm l.out zero
  have zn := central_normal w zr
  have low := lower_pair d l.v
  have sp := l.sp r s d az norm
  have u : Silent Z ((F ⊓ w.D) ⊔ w.SD) b :=
    (Silent.intro (centralizer_le (show F ⊓ w.D ≤ F from inf_le_left)
      (l.v.cent l.bb))).join sb
  obtain ⟨K,Y,t,o,kn,ik,v,bt,st⟩ := u.glue d zr (vo _ (Good.ofOpt low) l.f0) low
  have yn := Good.normal_dual o
  have yl := O4.Small.reverse low o (bd _) ik
  have py : Silent Z Y p := fun _ h => sp _ (yl h)
  have move (g : P) : p⁻¹*(g*p*g⁻¹) ∈ K := by
    by_cases n : a = ⁅y,x⁆
    · have va : val w.D a Y = 0 := Nat.eq_zero_of_le_zero
        (((Good.ofOpt o.flip).lim a).trans_eq (by rw [n,r.dz]))
      exact (vo _ (Good.ofOpt o.flip) va).fix d py o.flip g
    have pd := norm.resolve_left n
    have k := l.tiny r s d n pd
    exact k.fixed r s d c n (Good.ofOpt o) (v a az r.cyc.ne) ik
      (mem_sup_left ⟨l.pp,pd⟩) g
  have all (g : P) : ⁅g,⁅t,p⁆⁆ ∈ Z :=
    bracket_fixed o st py g (v.fix d st o g) (move g)
  have q0 : ⁅b,p⁆ ∈ (F ⊓ w.D) ⊔ w.SD := by
    have j := comm_kl w b p
    obtain ⟨f,hf,z,hz,e⟩ := product_mem (bd _) l.v s.opt.flip l.q
    rw [← e] at j ⊢
    exact mul_mem (mem_sup_left ⟨hf,(w.D.mul_mem_cancel_right (d.dopt.right ((s.high d).le hz))).mp j⟩)
      (mem_sup_right ((s.high d).le hz))
  have act : ⁅b⁻¹*t,p⁆ ∈ w.R := zr (by
    simpa only [commutatorElement_inv] using Z.inv_mem (sp _ bt))
  have eq : ⁅t,p⁆ = ⁅b⁻¹*t,p⁆ * ⁅b,p⁆ := by
    simpa only [mul_inv_cancel_left] using bracket_mul
      (mem_centralizer_iff.mp (mem_B.mp act).2.2 b (mem_top _))
  have h : ⁅t,p⁆ ∈ K := by
    rw [eq]
    exact ik (mul_mem (mem_sup_right (d.uw (d.rule act))) q0)
  have q := v.center d o h all
  have tm : t ∈ w.M := (w.M.mul_mem_cancel_left (w.M.inv_mem bm)).mp
    (low.right bt).1
  have to' : t ∉ H := fun ht => l.out (H.inv_mem_iff.mp
    ((H.mul_mem_cancel_right ht).mp (s.lo.le (low.right bt))))
  apply s.final r d c tm to' q (fun g => zr (all g))
  have co := mem_centralizer_iff.mp (mem_B.mp act).2.2 ⁅b,p⁆ (mem_top _)
  have eq' : ⁅t,p⁆ = ⁅b,p⁆ * ⁅b⁻¹*t,p⁆ := eq.trans co.symm
  have unchanged : ⁅t,⁅t,p⁆⁆ = ⁅t,⁅b,p⁆⁆ := cent_eq (by
    rw [eq',inv_mul_cancel_left]
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp
      (mem_B.mp act).2.2 _ (mem_top _)).symm)
  rw [unchanged,drop_factor (x := b) (mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp (low.cent bt) _ q0).symm),l.qq]

private theorem finish (d : Data w) (c : w.Branch 1 1) : False := by
  obtain ⟨x,y,a,e,r⟩ := reduce d c
  obtain ⟨H,T,s⟩ := plane_ex r d c
  obtain ⟨E,F,A,J,p,b,l⟩ := lift_ex r s d c
  obtain ⟨b',l',z⟩ := l.choose r s d c
  obtain ⟨p',u,h⟩ := l'.norm r s d
  exact u.close r s d c h z

end O8

/-- [CLOSED-VERIFIED] L3/leaf_O8_draft.md §§2, 5, 7–8 and L3/leaf_O8_review.md: cyclic projection. -/
theorem leaf_O8 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (cyclic : w.HN ⊔ w.D = w.N) :
    False := by
  have data := O8.setup c hb common hs hq cyclic
  exact O8.finish data c

namespace O9

open Subgroup L16

-- If adjoining S to K_N doubled its size, the half of H_N in D would
-- optimize in D, although it is strictly larger than H_D.
private theorem center_le (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    (hq : w.q = 4) (idx : w.D.relIndex w.HN = 2) : w.SD ≤ cdK w.N := by
  have md : mass w.M ≤ mass w.D :=
    (N18.replace_bound w c hs (hle w.M) (kle w.M) (hc w.M)).trans
      (pair (N18.replace_le w _) (N18.replace_le w _) (N18.replace_commute w (hc w.M))).1
  have nd : mass w.N ≤ mass w.D := (mass_iso w.iso.some).ge.trans md
  have kd : cdK w.N ≤ w.D := (k_mono inf_le_right nd).trans (kle w.D)
  by_contra h
  have growth := twice (show cdK w.N < cdK w.N ⊔ w.SD from
    ⟨le_sup_left, fun e => h (le_sup_right.trans e)⟩)
  have co : w.D ⊓ w.HN ≤ C (cdK w.N ⊔ w.SD) := by
    apply le_centralizer_iff.mpr
    exact sup_le (le_centralizer_iff.mp (inf_le_right.trans (hc w.N)))
      (fun _ hz => centralizer_le (show w.D ⊓ w.HN ≤ w.D from inf_le_left) (mem_B.mp hz).2.2)
  have le : w.D ⊓ w.HN ≤ w.HD := by
    apply (pair inf_le_left (sup_le kd (centerRule.inside_le _)) co).2
    apply (mass_mono (show w.D ≤ w.N from inf_le_right)).trans
    change Nat.card w.HN * Nat.card (cdK w.N) ≤ _
    rw [← card_inf w.D w.HN, idx, mul_assoc]
    exact Nat.mul_le_mul_left _ growth
  have size : Nat.card w.HD * w.HD.relIndex w.HM = Nat.card w.HM :=
    card_rel (h_mono inf_le_left md)
  change w.HD.relIndex w.HM = 4 at hq
  have iso : Nat.card w.HM = Nat.card w.HN := CD.topRule.card_inside w.iso.some
  rw [hq, iso, ← card_inf w.D w.HN, idx] at size
  have bound := card_le_of_le le
  have pos : 0 < Nat.card w.HD := Nat.card_pos
  omega

-- For J = C_P(I), [J : J ∩ D] = 8. The gain bound in M forces J ∩ M
-- to project onto exactly one line, and J itself to supplement M.
private theorem projections (w : Witness P) (c : w.Branch 1 1) (hs : 2 ≤ w.s)
    {I : Subgroup P} (sk : w.SD ≤ cdK w.N) (ik : I ≤ cdK w.N)
    (nk : Nat.card (cdK w.N) = 2 * Nat.card I)
    (en : w.N ⊓ C I = w.HN) (pn : w.N ⊔ C I = ⊤) (idx : w.M.relIndex w.HN = 2) :
    w.Intermediate ((w.M ⊓ C I) ⊔ w.N) ∧ w.M ⊔ C I = ⊤ := by
  have two : I.relIndex (cdK w.N) = 2 := by
    have h := card_rel ik
    rw [nk, mul_comm 2] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have upper : w.N.relIndex (w.M ⊓ C I) ≤ 2 :=
    (N18.gain w c hs inf_le_left (le_centralizer_iff.mp inf_le_right)).trans
      ((relIndex_le_of_le_right sk (rel_ne_zero I _)).trans_eq two)
  have four : w.N.relIndex (C I) = 4 := by
    rw [← relIndex_sup_left, pn, relIndex_top_right, w.indexN]
  have prod : w.N.relIndex (w.M ⊓ C I) * w.M.relIndex (C I) = 8 := by
    rw [relIndex_inf_mul_relIndex, inf_comm w.N w.M, ← relIndex_inf_mul_relIndex,
      en, idx, four]
  have bound := relIndex_le_of_le_right (show C I ≤ ⊤ from le_top) (rel_ne_zero w.M _)
  rw [relIndex_top_right, w.indexM] at bound
  have line : w.N.relIndex (w.M ⊓ C I) = 2 := by
    have h := Nat.mul_le_mul_left (w.N.relIndex (w.M ⊓ C I)) bound
    omega
  rw [line] at prod
  have p := relIndex_mul_index (show w.M ≤ w.M ⊔ C I from le_sup_left)
  rw [relIndex_sup_left, w.indexM, show w.M.relIndex (C I) = 4 by omega] at p
  refine ⟨?_, index_eq_one.mp (by omega)⟩
  rw [← relIndex_sup_right] at line
  refine ⟨⟨le_sup_right, fun le => ?_⟩, lt_top_iff_ne_top.mpr fun e => ?_⟩
  · rw [relIndex_eq_one.mpr le] at line
    contradiction
  · rw [e, relIndex_top_right, w.indexN] at line
    contradiction

end O9

open Subgroup L16 in
/-- [CLOSED-VERIFIED] L2/leaf_O9_draft.md, common-character obstruction;
L2/leaf_O9_review.md §2, steps 1–8. -/
theorem leaf_O9 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (middle : w.imageN = 2) :
    False := by
  obtain ⟨T, t, _⟩ := w.covered 1
  let I := cdK T
  have ci : ∀ G, w.Intermediate G → cdK G = I := fun G g => common G T g t
  obtain ⟨_, gen⟩ := line_pair w hb common ci
  have mv := moving w c.rank.1 ci gen
  obtain ⟨_, ik, _, nk⟩ := line_data w ci gen mv t
  have en := fixed_eq ik nk
  have pn : w.N ⊔ C I = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨G, g, hx⟩ := w.covered x
    have le : G ≤ w.N ⊔ C I := by
      rw [← gen G g, ← ci G g]
      exact sup_le ((hc G).trans le_sup_right) le_sup_left
    exact le hx
  have idx : w.D.relIndex w.HN = 2 := by
    rw [← relIndex_sup_right]
    exact middle
  have sk := O9.center_le w c hs hq idx
  rw [rel_inf_of_le (hle w.N)] at idx
  obtain ⟨line, pm⟩ := O9.projections w c hs sk ik nk en pn idx
  have um : w.U ≤ C w.M := fun _ h => (mem_B.mp h).2.2
  have un : w.U ≤ w.N :=
    mv _ (le_centralizer_iff.mp (um.trans (centralizer_le (c.safe.trans inf_le_left))))
  have us : w.U ≤ w.SD := fun _ h => mem_B.mpr
    ⟨⟨(mem_B.mp h).1, un h⟩, (mem_B.mp h).2.1,
      centralizer_le (show w.D ≤ w.M from inf_le_left) (um h)⟩
  have hu : w.HN ≤ C w.U := (hc w.N).trans (centralizer_le (us.trans sk))
  -- On the line generated by J ∩ M and N the whole CD top centralizes U.
  let G := (w.M ⊓ C I) ⊔ w.N
  have ui : w.U ≤ I := by
    rw [← ci G line, k_eq]
    refine le_inf (un.trans line.1.le) (le_centralizer_iff.mpr ?_)
    rw [h_eq, ci G line]
    intro x hx
    obtain ⟨a, ha, n, hn, rfl⟩ := mem_sup_of_normal_right.mp hx.1
    have nj : n ∈ C I := ((C I).mul_mem_cancel_left ha.2).mp hx.2
    exact mul_mem (le_centralizer_iff.mp um ha.1) (hu (en.le ⟨hn, nj⟩))
  have all : (⊤ : Subgroup P) ≤ C w.U := by
    rw [← pm]
    exact sup_le (le_centralizer_iff.mp um) (centralizer_le ui)
  have ur : w.U ≤ w.R := fun _ h => mem_B.mpr
    ⟨mem_top _, (mem_B.mp h).2.1, le_centralizer_iff.mp all h⟩
  have uw : w.U ≤ w.W := fun _ h => mem_B.mpr
    ⟨un h, (mem_B.mp h).2.1, le_centralizer_iff.mp (le_top.trans all) h⟩
  have wr := (eq_of_le_of_card_ge uw (centerRule.card_inside w.iso.some).ge).ge.trans ur
  have hr := c.rank.1
  unfold Witness.r at hr
  rw [relIndex_eq_one.mpr wr, Nat.log_one_right] at hr
  contradiction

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
