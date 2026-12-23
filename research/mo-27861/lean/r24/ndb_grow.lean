namespace NonDirect
open Subgroup

section Grow
variable {P Q : Type} [Group P] [Group Q] {p : ℕ}

/-- The shear group `V × V → Succ π`. -/
def sh [NeZero p] (π : P →* Q) (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    (V π p × V π p) →* Succ π where
  toFun z := ⟨(1, shear π two z.1.2 z.2.2), fun x => by simp [shear_proj]⟩
  map_one' := by
    refine Subtype.ext (Prod.ext rfl (MulEquiv.ext fun x => ?_))
    change x * corr two ((1 : V π p × V π p).1 : P) ((1 : V π p × V π p).2 : P) (π x) = x
    simp [corr]
  map_mul' z w := by
    refine Subtype.ext (Prod.ext (by simp) (MulEquiv.ext fun x => ?_))
    change x * corr two ((z * w).1 : P) ((z * w).2 : P) (π x) =
      shear π two z.1.2 z.2.2 (shear π two w.1.2 w.2.2 x)
    rw [shear_apply, shear_proj, shear_apply]
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    rw [corr_mul_ab z.1.2 z.2.2, mul_assoc, mem_center_iff.mp (corr_center z.1.2 z.2.2 _)]

variable {π : P →* Q} {two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)}

@[simp] theorem sh_fst [NeZero p] (z : V π p × V π p) : ((sh π two z : Q × MulAut P)).1 = 1 := rfl
@[simp] theorem sh_snd [NeZero p] (z : V π p × V π p) :
    ((sh π two z : Q × MulAut P)).2 = shear π two z.1.2 z.2.2 := rfl

theorem sh_diag [NeZero p] (z : V π p × V π p) (g : P) :
    sh π two z * diag π g = diag π g * sh π two z :=
  Subtype.ext (Prod.ext (by simp) (shear_conj z.1.2 z.2.2 g))

/-- `(e, z) ↦ Δ(e) · shear(z)`. -/
def Phi [NeZero p] (π : P →* Q) (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (E : Subgroup P) : (E × (V π p × V π p)) →* Succ π :=
  MonoidHom.noncommCoprod ((diag π).comp E.subtype) (sh π two)
    (fun e z => (sh_diag z (e : P)).symm)

theorem Phi_apply [NeZero p] (E : Subgroup P) (k : E × (V π p × V π p)) :
    Phi π two E k = diag π (k.1 : P) * sh π two k.2 := rfl

theorem ker_shape [NeZero p] [Fact (1 < p)] (htwo : Function.Surjective two) {E : Subgroup P}
    (hE : Admissible p π E) (k : E × (V π p × V π p)) (hk : Phi π two E k = 1) :
    k.2 = 1 ∧ (k.1 : P) ∈ V π p := by
  have h2 : MulAut.conj (k.1 : P) * shear π two k.2.1.2 k.2.2.2 = 1 :=
    congrArg (fun g : Succ π => (g : Q × MulAut P).2) hk
  have hc1 : ∀ q, corr two (k.2.1 : P) (k.2.2 : P) q = 1 := by
    intro q
    have hq : q ∈ (centralizer (E : Set P)).map π := by rw [hE.2.2.2]; exact mem_top q
    obtain ⟨h, hh, rfl⟩ := hq
    have hx := DFunLike.congr_fun h2 h
    simp only [MulAut.mul_apply, MulAut.conj_apply, shear_apply, MulAut.one_apply] at hx
    rw [← mul_assoc, mul_assoc ((k.1 : P) * h),
      ← mem_center_iff.mp (corr_center k.2.1.2 k.2.2.2 (π h)) (k.1 : P)⁻¹, ← mul_assoc,
      mem_centralizer_iff.mp hh _ k.1.2, mul_inv_cancel_right] at hx
    simpa using hx
  obtain ⟨q0, hq0⟩ := htwo (Multiplicative.ofAdd 1, 1)
  obtain ⟨q1, hq1⟩ := htwo (1, Multiplicative.ofAdd 1)
  have ha : (k.2.1 : P) = 1 := by
    have := hc1 q0
    simpa [corr, hq0, ZMod.val_one] using this
  have hb : (k.2.2 : P) = 1 := by
    have := hc1 q1
    simpa [corr, hq1, ZMod.val_one] using this
  refine ⟨Prod.ext (Subtype.ext ha) (Subtype.ext hb), ?_, MonoidHom.mem_ker.mp (hE.1 k.1.2), ?_⟩
  · rw [mem_center_iff]
    intro g
    have hx := DFunLike.congr_fun h2 g
    simp only [MulAut.mul_apply, MulAut.conj_apply, shear_apply, MulAut.one_apply, hc1,
      mul_one] at hx
    exact (mul_inv_eq_iff_eq_mul.mp hx).symm
  · have := congrArg Subtype.val (hE.2.2.1 k.1)
    simpa using this

theorem grow [NeZero p] [Fact (1 < p)] [Finite P] (htwo : Function.Surjective two)
    {E : Subgroup P} (hE : Admissible p π E) :
    Admissible p (succProj π) (Phi π two E).range ∧
      Nat.card E * Nat.card (V π p) ≤ Nat.card (Phi π two E).range := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨e, z⟩, rfl⟩
    rw [MonoidHom.mem_ker]
    change π (e : P) * 1 = 1
    rw [MonoidHom.mem_ker.mp (hE.1 e.2), mul_one]
  · rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
    apply Subtype.ext
    change Phi π two E x * Phi π two E y = Phi π two E y * Phi π two E x
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (hE.2.1 x.1 y.1).eq (Prod.ext
      (Subtype.ext (mem_center_iff.mp x.2.1.2.1 _).symm)
      (Subtype.ext (mem_center_iff.mp x.2.2.2.1 _).symm))
  · rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext
    change (Phi π two E x) ^ p = 1
    rw [← map_pow]
    have hx : x ^ p = 1 := Prod.ext (hE.2.2.1 x.1) (Prod.ext
      (Subtype.ext (by simpa using x.2.1.2.2.2)) (Subtype.ext (by simpa using x.2.2.2.2.2)))
    rw [hx, map_one]
  · rw [eq_top_iff]
    intro q _
    have hq : q ∈ (centralizer (E : Set P)).map π := by rw [hE.2.2.2]; exact mem_top q
    obtain ⟨h, hh, rfl⟩ := hq
    refine ⟨diag π h, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    rintro _ ⟨⟨e, z⟩, rfl⟩
    change diag π (e : P) * sh π two z * diag π h = diag π h * (diag π (e : P) * sh π two z)
    have he : diag π (e : P) * diag π h = diag π h * diag π (e : P) := by
      rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hh _ e.2]
    rw [mul_assoc, sh_diag, ← mul_assoc, he, mul_assoc]
  · let f : (Phi π two E).ker → V π p := fun k =>
      ⟨(k.1.1 : P), (ker_shape htwo hE k.1 (MonoidHom.mem_ker.mp k.2)).2⟩
    have hf : Function.Injective f := by
      intro k k' h
      have h1 := (ker_shape htwo hE k.1 (MonoidHom.mem_ker.mp k.2)).1
      have h1' := (ker_shape htwo hE k'.1 (MonoidHom.mem_ker.mp k'.2)).1
      have h0 : ((k.1.1 : E) : P) = (k'.1.1 : P) := congrArg (fun v : V π p => (v : P)) h
      exact Subtype.ext (Prod.ext (Subtype.ext h0) (h1.trans h1'.symm))
    have hle : Nat.card (Phi π two E).ker ≤ Nat.card (V π p) := Nat.card_le_card_of_injective f hf
    have hcard := (Phi π two E).ker.card_mul_index
    rw [Subgroup.index_ker, Nat.card_prod, Nat.card_prod] at hcard
    have hV : 0 < Nat.card (V π p) := Nat.card_pos
    have hm : Nat.card (V π p) * (Nat.card E * Nat.card (V π p)) ≤
        Nat.card (V π p) * Nat.card (Phi π two E).range := by
      calc _ = Nat.card (Phi π two E).ker * Nat.card (Phi π two E).range := by
              rw [hcard]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left hm hV

end Grow

/-- Lnd3b local strictness (Lean-facing statement). -/
theorem step {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q]
    {p : ℕ} (hp : p.Prime)     (π : P →* Q) (_hπ : Function.Surjective π)
    (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (htwo : Function.Surjective two)
    (hv : ∃ v : P, v ∈ π.ker ⊓ Subgroup.center P ∧ v ≠ 1 ∧ v ^ p = 1)
    (E : Subgroup P) (hE : Admissible p π E) :
    ∃ B : Subgroup (Succ π), Admissible p (succProj π) B ∧
      Nat.card E < Nat.card B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨hB, hc⟩ := grow (π := π) htwo hE
  refine ⟨_, hB, ?_⟩
  obtain ⟨v, hvk, hv1, hvp⟩ := hv
  have hvV : v ∈ V π p := ⟨hvk.2, MonoidHom.mem_ker.mp hvk.1, hvp⟩
  have h2 : 1 < Nat.card (V π p) := (Subgroup.one_lt_card_iff_ne_bot _).mpr
    (fun h => hv1 (Subgroup.mem_bot.mp (h ▸ hvV)))
  have hE0 : 0 < Nat.card E := Nat.card_pos
  calc Nat.card E < Nat.card E * Nat.card (V π p) := lt_mul_of_one_lt_right hE0 h2
    _ ≤ _ := hc

end NonDirect
