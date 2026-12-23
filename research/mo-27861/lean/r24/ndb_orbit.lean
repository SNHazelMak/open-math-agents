
/-! ## Nondirect leaf: periodic orbits of successor covers (Lnd3b §3–§4) -/

namespace NonDirect
open Subgroup

/-- A finite surjective cover `π : P ↠ Q`. -/
structure Cover (Q : Type) [Group Q] where
  P : Type
  [grp : Group P]
  [fin : Finite P]
  π : P →* Q
  surj : Function.Surjective π

attribute [instance] Cover.grp Cover.fin

section Orbit
variable {Q : Type} [Group Q]

/-- The successor cover `T_Q(P) → Q`. -/
def succCover [Finite Q] (C : Cover Q) : Cover Q where
  P := Succ C.π
  π := succProj C.π
  surj q := by
    obtain ⟨x, hx⟩ := C.surj q
    exact ⟨diag C.π x, hx⟩

/-- Isomorphism of covers over `Q` up to a twist by an automorphism of `Q`. -/
def Rel (C D : Cover Q) : Prop :=
  ∃ (e : C.P ≃* D.P) (l : MulAut Q), ∀ x, D.π (e x) = l (C.π x)

theorem admissible_bot {p : ℕ} (C : Cover Q) : Admissible p C.π ⊥ := by
  refine ⟨bot_le, fun x y => ?_, fun x => ?_, ?_⟩
  · rw [Subsingleton.elim x 1]; exact Commute.one_left y
  · rw [Subsingleton.elim x 1, one_pow]
  · rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := C.surj q
    refine ⟨x, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro h hh
    rw [SetLike.mem_coe, mem_bot] at hh
    rw [hh, one_mul, mul_one]

theorem admissible_rel {p : ℕ} {C D : Cover Q} (h : Rel C D) {E : Subgroup C.P}
    (hE : Admissible p C.π E) :
    ∃ F : Subgroup D.P, Admissible p D.π F ∧ Nat.card F = Nat.card E := by
  obtain ⟨e, l, he⟩ := h
  refine ⟨E.map e.toMonoidHom, ⟨?_, ?_, ?_, ?_⟩, card_map_of_injective e.injective⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker]
    change D.π (e x) = 1
    rw [he, MonoidHom.mem_ker.mp (hE.1 hx), map_one]
  · rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
    apply Subtype.ext
    change e x * e y = e y * e x
    rw [← map_mul, ← map_mul]
    exact congrArg e (congrArg Subtype.val (hE.2.1 ⟨x, hx⟩ ⟨y, hy⟩).eq)
  · rintro ⟨_, ⟨x, hx, rfl⟩⟩
    apply Subtype.ext
    change (e x) ^ p = 1
    rw [← map_pow]
    have := congrArg Subtype.val (hE.2.2.1 ⟨x, hx⟩)
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this
    rw [this, map_one]
  · rw [eq_top_iff]
    intro q _
    have hq : l⁻¹ q ∈ (centralizer (E : Set C.P)).map C.π := by rw [hE.2.2.2]; exact mem_top _
    obtain ⟨g, hg, hgq⟩ := hq
    refine ⟨e g, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_centralizer_iff]
      rintro _ ⟨x, hx, rfl⟩
      change e x * e g = e g * e x
      rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hg x hx]
    · rw [he, hgq, MulAut.apply_inv_self]

open Classical in
/-- Largest order of an admissible subgroup. -/
noncomputable def mx (p : ℕ) (C : Cover Q) : ℕ :=
  Nat.findGreatest (fun n => ∃ E : Subgroup C.P, Admissible p C.π E ∧ Nat.card E = n)
    (Nat.card C.P)

theorem mx_spec (p : ℕ) (C : Cover Q) :
    ∃ E : Subgroup C.P, Admissible p C.π E ∧ Nat.card E = mx p C := by
  classical
  have h1 : (1 : ℕ) ≤ Nat.card C.P := Nat.card_pos
  exact Nat.findGreatest_spec (P := fun n => ∃ E : Subgroup C.P, Admissible p C.π E ∧
    Nat.card E = n) h1 ⟨⊥, admissible_bot C, Subgroup.card_bot⟩

theorem le_mx {p : ℕ} (C : Cover Q) {E : Subgroup C.P} (hE : Admissible p C.π E) :
    Nat.card E ≤ mx p C := by
  classical
  exact Nat.le_findGreatest (P := fun n => ∃ E : Subgroup C.P, Admissible p C.π E ∧
    Nat.card E = n) (card_le_card_group E) ⟨E, hE, rfl⟩

theorem mx_rel {p : ℕ} {C D : Cover Q} (h : Rel C D) : mx p C ≤ mx p D := by
  obtain ⟨E, hE, hc⟩ := mx_spec p C
  obtain ⟨F, hF, hFc⟩ := admissible_rel h hE
  rw [← hc, ← hFc]
  exact le_mx D hF

variable [Finite Q] {p : ℕ}

theorem mx_succ_le (hp : p.Prime)
    {two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)}
    (htwo : Function.Surjective two) (C : Cover Q) : mx p C ≤ mx p (succCover C) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨E, hE, hc⟩ := mx_spec p C
  obtain ⟨hB, hcard⟩ := grow (π := C.π) htwo hE
  have hV : 0 < Nat.card (V C.π p) := Nat.card_pos
  have := le_mx (succCover C) hB
  rw [← hc]
  calc Nat.card E ≤ Nat.card E * Nat.card (V C.π p) := Nat.le_mul_of_pos_right _ hV
    _ ≤ _ := hcard
    _ ≤ _ := this

theorem mx_succ_lt (hp : p.Prime)
    {two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)}
    (htwo : Function.Surjective two) (C : Cover Q)
    (hv : ∃ v : C.P, v ∈ C.π.ker ⊓ Subgroup.center C.P ∧ v ≠ 1 ∧ v ^ p = 1) :
    mx p C < mx p (succCover C) := by
  obtain ⟨E, hE, hc⟩ := mx_spec p C
  obtain ⟨B, hB, hcard⟩ := step hp C.π C.surj two htwo hv E hE
  have := le_mx (succCover C) hB
  rw [← hc]
  exact lt_of_lt_of_le hcard this

/-- Lnd3b §3: a returning orbit of successor covers cannot start at a cover whose
kernel meets the centre in an element of order `p`. -/
theorem periodic_false (hp : p.Prime)
    {two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)}
    (htwo : Function.Surjective two) (c : ℕ → Cover Q)
    (hrel : ∀ i, Rel (succCover (c i)) (c (i + 1)))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hper : Rel (c ℓ) (c 0))
    (hv : ∃ v : (c 0).P, v ∈ (c 0).π.ker ⊓ Subgroup.center (c 0).P ∧ v ≠ 1 ∧ v ^ p = 1) :
    False := by
  have key : ∀ n, mx p (c 0) < mx p (c (n + 1)) := by
    intro n
    induction n with
    | zero => exact lt_of_lt_of_le (mx_succ_lt hp htwo _ hv) (mx_rel (hrel 0))
    | succ n ih =>
      exact lt_of_lt_of_le ih (le_trans (mx_succ_le hp htwo _) (mx_rel (hrel (n + 1))))
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  exact absurd (mx_rel (p := p) hper) (not_le.mpr (key n))

end Orbit
end NonDirect
