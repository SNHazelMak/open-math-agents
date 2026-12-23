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
  exact me ((congrArg Subtype.val hz : (g z : P) = e) ▸ (k z).1)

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
        exact eq_of_le_of_card_ge l (Nat.le_of_mul_le_left k Nat.card_pos)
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
  exact ny ((congrArg Subtype.val hz : (g z : P) = x) ▸ k z)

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
    ((l.symm.trans (half s.lo s.hi d.dm).1).le)))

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
  rw [val_up inf_le_left d.md b.choose_spec,d.kd] at vv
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
  obtain ⟨q,j⟩ := clamp g u inf_le_left d.md d.hd d.sd
  rw [d.kd] at q j
  have h := j.half q a
  have b := val_up (a := a) inf_le_left d.md q.choose_spec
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
  have b := val_up (a := a) inf_le_left d.md t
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
  exact ⟨(i _).mp (by rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.mpr
      (mul_comm _ _)), (j _).mp (by rw [map_commutatorElement]; exact
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))⟩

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
  exact ⟨_,_,_,_,_,_,u,v,h,el,sub,hi,i,z,f,k,hp,hb,out,tq,q⟩

end O8

/-- [CLOSED-VERIFIED] L3/leaf_O8_draft.md §§2, 5, 7–8 and L3/leaf_O8_review.md: cyclic projection. -/
theorem leaf_O8 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : 2 ≤ w.s) (hq : w.q = 4) (cyclic : w.HN ⊔ w.D = w.N) :
    False := by
  have data := O8.setup c hb common hs hq cyclic
  sorry

