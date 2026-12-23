import Mathlib

-- BEGIN DEFS
namespace OMA.S_mo_27861

/-- The automorphism tower of `G` (verbatim from `statements/mo-27861.lean`). -/
def tower (G : Type) [Group G] : ℕ → Σ H : Type, Group H
  | 0 => ⟨G, inferInstance⟩
  | (n + 1) =>
    letI := (tower G n).2
    ⟨MulAut (tower G n).1, inferInstance⟩

end OMA.S_mo_27861

namespace MO27861Skel

open OMA.S_mo_27861

/-- `G` is finite, `Aut G ≇ G`, and `Aut⁽ⁿ⁾ G ≅ G` for some `n ≥ 2` (exactly the body of `main`). -/
def OnCycle (G : Type) [Group G] : Prop :=
  Finite G ∧ IsEmpty (MulAut G ≃* G) ∧
    ∃ n : ℕ, 2 ≤ n ∧
      letI := (tower G n).2
      Nonempty ((tower G n).1 ≃* G)

/-- A complete group: trivial centre and every automorphism inner. -/
def IsCompleteGroup (K : Type) [Group K] : Prop :=
  Subgroup.center K = ⊥ ∧ Function.Surjective (MulAut.conj : K →* MulAut K)

/-- `G ≅ K × N` with `K` complete and `N` nilpotent (an "all-direct" member, S1/D1). -/
def DirectShape (G K N : Type) [Group G] [Group K] [Group N] : Prop :=
  Nonempty (G ≃* K × N) ∧ IsCompleteGroup K ∧ Group.IsNilpotent N

-- END DEFS

/-! ## Nondirect leaf: local strictness (Lnd3b §2) -/

namespace NonDirect
open Subgroup

section Step
variable {P Q : Type} [Group P] [Group Q]

/-- The successor cover `T_Q(P) ≤ Q × Aut P` of `π : P → Q`. -/
def Succ (π : P →* Q) : Subgroup (Q × MulAut P) where
  carrier := {a | ∀ x, π (a.2 x) = a.1 * π x * a.1⁻¹}
  mul_mem' {a b} ha hb x := by
    change π (a.2 (b.2 x)) = (a.1 * b.1) * π x * (a.1 * b.1)⁻¹
    rw [ha, hb]; group
  one_mem' x := by simp
  inv_mem' {a} ha x := by
    have h := ha (a.2⁻¹ x)
    change π (a.2⁻¹ x) = a.1⁻¹ * π x * a.1⁻¹⁻¹
    rw [MulAut.apply_inv_self] at h
    rw [h]; group

def succProj (π : P →* Q) : Succ π →* Q := (MonoidHom.fst Q (MulAut P)).comp (Succ π).subtype

def Admissible (p : ℕ) (π : P →* Q) (E : Subgroup P) : Prop :=
  E ≤ π.ker ∧ (∀ x y : E, Commute x y) ∧ (∀ x : E, x ^ p = 1) ∧
    (Subgroup.centralizer (E : Set P)).map π = ⊤

/-- The diagonal `x ↦ (π x, c_x)`. -/
def diag (π : P →* Q) : P →* Succ π :=
  (MonoidHom.prod π MulAut.conj).codRestrict (Succ π) (fun x y => by simp)

@[simp] theorem diag_fst (π : P →* Q) (x : P) : ((diag π x : Q × MulAut P)).1 = π x := rfl
@[simp] theorem diag_snd (π : P →* Q) (x : P) : ((diag π x : Q × MulAut P)).2 = MulAut.conj x := rfl

/-- Central elements of exponent `p` in the kernel. -/
def V (π : P →* Q) (p : ℕ) : Subgroup P where
  carrier := {z | z ∈ center P ∧ π z = 1 ∧ z ^ p = 1}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by simp [ha.2.1, hb.2.1], by
    rw [(Commute.mul_pow (mem_center_iff.mp ha.1 b).symm p), ha.2.2, hb.2.2, one_mul]⟩
  one_mem' := ⟨one_mem _, map_one _, one_pow _⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by simp [ha.2.1], by rw [inv_pow, ha.2.2, inv_one]⟩

variable {p : ℕ}

theorem pow_val_add [NeZero p] {a : P} (ha : a ^ p = 1) (m n : ZMod p) :
    a ^ (m + n).val = a ^ m.val * a ^ n.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (m.val + n.val) p, pow_add, pow_mul, ha, one_pow, mul_one]

/-- The correction `q ↦ a^{χ₁ q} b^{χ₂ q}`. -/
def corr (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)) (a b : P) (q : Q) : P :=
  a ^ (Multiplicative.toAdd (two q).1).val * b ^ (Multiplicative.toAdd (two q).2).val

variable {π : P →* Q} {two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)}

theorem corr_center {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (q : Q) :
    corr two a b q ∈ center P :=
  mul_mem (pow_mem ha.1 _) (pow_mem hb.1 _)

theorem corr_ker {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (q : Q) :
    π (corr two a b q) = 1 := by
  simp [corr, ha.2.1, hb.2.1]

theorem corr_mul [NeZero p] {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (q q' : Q) :
    corr two a b (q * q') = corr two a b q * corr two a b q' := by
  simp only [corr, map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
  rw [pow_val_add ha.2.2, pow_val_add hb.2.2]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, mem_center_iff.mp (pow_mem hb.1 _) (a ^ _)]

theorem corr_mul_ab {a b a' b' : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (q : Q) :
    corr two (a * a') (b * b') q = corr two a b q * corr two a' b' q := by
  simp only [corr]
  rw [(Commute.mul_pow (mem_center_iff.mp ha.1 a').symm),
    (Commute.mul_pow (mem_center_iff.mp hb.1 b').symm)]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← mem_center_iff.mp (pow_mem hb.1 _) (a' ^ _)]

theorem corr_one (q : Q) : corr two (1 : P) 1 q = 1 := by simp [corr]

theorem corr_unit (a b : P) : corr two a b 1 = 1 := by simp [corr]

theorem corr_inv [NeZero p] {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (q : Q) :
    corr two a b q⁻¹ = (corr two a b q)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← corr_mul ha hb, inv_mul_cancel, corr_unit]

/-- The central shear `x ↦ x · corr(π x)`. -/
def shear [NeZero p] (π : P →* Q) (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) : MulAut P where
  toFun x := x * corr two a b (π x)
  invFun x := x * (corr two a b (π x))⁻¹
  left_inv x := by simp [corr_ker ha hb]
  right_inv x := by simp [corr_ker ha hb]
  map_mul' x y := by
    simp only [map_mul, corr_mul ha hb, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, mem_center_iff.mp (corr_center ha hb _) y]

theorem shear_apply [NeZero p] {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (x : P) :
    shear π two ha hb x = x * corr two a b (π x) := rfl

theorem shear_proj [NeZero p] {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (x : P) :
    π (shear π two ha hb x) = π x := by
  simp [shear_apply, corr_ker ha hb]

theorem shear_conj [NeZero p] {a b : P} (ha : a ∈ V π p) (hb : b ∈ V π p) (g : P) :
    shear π two ha hb * MulAut.conj g = MulAut.conj g * shear π two ha hb := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply]
  have h1 := mem_center_iff.mp (corr_center (two := two) ha hb (π g))
  have h2 := mem_center_iff.mp (corr_center (two := two) ha hb (π y))
  rw [shear_apply, shear_apply, map_mul, map_mul, map_inv, corr_mul ha hb, corr_mul ha hb,
    corr_inv ha hb, ← h1 (corr two a b (π y)), mul_inv_cancel_right, mul_assoc (g * y), h2 g⁻¹]
  simp only [mul_assoc]

end Step
end NonDirect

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
variable {R : Type} [Group R]
variable {Q : Type} [Group Q]

/-- The successor cover `T_Q(P) → Q`. -/
def succCover [Finite Q] (C : Cover Q) : Cover Q where
  P := Succ C.π
  π := succProj C.π
  surj q := by
    obtain ⟨x, hx⟩ := C.surj q
    exact ⟨diag C.π x, hx⟩

/-- Isomorphism of covers allowing an isomorphism of bases. -/
def Rel (C : Cover Q) (D : Cover R) : Prop :=
  ∃ (e : C.P ≃* D.P) (l : Q ≃* R), ∀ x, D.π (e x) = l (C.π x)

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

theorem admissible_rel {p : ℕ} {C : Cover Q} {D : Cover R} (h : Rel C D) {E : Subgroup C.P}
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
    have hq : l.symm q ∈ (centralizer (E : Set C.P)).map C.π := by rw [hE.2.2.2]; exact mem_top _
    obtain ⟨g, hg, hgq⟩ := hq
    refine ⟨e g, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_centralizer_iff]
      rintro _ ⟨x, hx, rfl⟩
      change e x * e g = e g * e x
      rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hg x hx]
    · rw [he, hgq, MulEquiv.apply_symm_apply]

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

theorem mx_rel {p : ℕ} {C : Cover Q} {D : Cover R} (h : Rel C D) : mx p C ≤ mx p D := by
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

end Orbit
end NonDirect

namespace NonDirect.Tower
open NonDirect
open Subgroup
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

abbrev Level (G : Type) [Group G] (i : ℕ) := (tower G i).1

local instance levelGroup (G : Type) [Group G] (i : ℕ) : Group (Level G i) :=
  (tower G i).2

theorem levelAdd (G : Type) [Group G] (i j : ℕ) :
    Nonempty (Level G (i+j) ≃* Level (Level G i) j) := by
  induction j with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ j ih =>
    obtain ⟨f⟩ := ih
    exact ⟨MulAut.congr f⟩

theorem levelShift (G : Type) [Group G] (i : ℕ) :
    Nonempty (Level G (i+1) ≃* Level (MulAut G) i) := by
  rw [Nat.add_comm]
  exact levelAdd G 1 i

theorem autCycle (hc : OnCycle G) : OnCycle (MulAut G) := by
  obtain ⟨hf, hem, n, hn, ⟨e⟩⟩ := hc
  obtain ⟨s⟩ := levelShift G n
  refine ⟨inferInstance, ⟨fun a => ?_⟩, n, hn, ⟨s.symm.trans (MulAut.congr e)⟩⟩
  have aux : ∀ m : ℕ, 1 ≤ m → Nonempty (MulAut (Level G m) ≃* Level G m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _
      cases m with
      | zero => exact ⟨a⟩
      | succ m =>
        obtain ⟨f⟩ := ih (Nat.succ_pos _)
        exact ⟨MulAut.congr f⟩
  obtain ⟨f⟩ := aux n (by omega)
  exact hem.false (((MulAut.congr e).symm.trans f).trans e)

theorem levelCycle (hc : OnCycle G) (i : ℕ) : OnCycle (Level G i) := by
  induction i with
  | zero => exact hc
  | succ i ih => exact autCycle ih

theorem pull_conj {X : Type} [Group X] (d : ℕ) (x : X)
    (hx : MulAut.conj x ∈ Subgroup.upperCentralSeries (MulAut X) d) :
    x ∈ Subgroup.upperCentralSeries X (d+1) := by
  induction d generalizing x with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, mem_bot] at hx
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
    intro y
    have h := DFunLike.congr_fun hx y
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  | succ d ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    rw [map_commutatorElement]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx _

noncomputable abbrev Syl (G : Type) [Group G] (p : ℕ) : Subgroup G := (default : Sylow p G)
abbrev Pr (G : Type) := ↥(Nat.card G).primeFactors

theorem sylPi (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    Nonempty ((∀ p : Pr G, Syl G p) ≃* G) := by
  let e := Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)
  have d : Nonempty ((∀ p : Pr G, ∀ P : Sylow p G, P) ≃* (∀ p : Pr G, Syl G p)) := by
    refine ⟨MulEquiv.piCongrRight ?_⟩
    intro p
    haveI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    letI := Sylow.unique_of_normal (default : Sylow p G) inferInstance
    exact MulEquiv.piUnique _
  obtain ⟨f⟩ := d
  exact ⟨f.symm.trans e⟩

section Separation
variable {p : ℕ} [hp : Fact p.Prime] [Finite G]
theorem primeQuotient [Nontrivial G] (hg : IsPGroup p G) (hh : Nat.card H = p) :
    ∃ f : G →* H, Function.Surjective f := by
  obtain ⟨n, hn, he⟩ := hg.nontrivial_iff_card.mp (inferInstance : Nontrivial G)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨L, hL⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := m)
    (by rw [he, pow_succ]; exact dvd_mul_right _ _)
  have hi : L.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := L))
    rw [L.index_mul_card, hL, he, pow_succ, Nat.mul_comm]
  have hmin := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
  have heq := (Nat.prime_dvd_prime_iff_eq hmin hp.out).mp
    (hmin.dvd_of_dvd_pow (show (Nat.card G).minFac ∣ p ^ (m+1) by
      exact (Nat.minFac_dvd (Nat.card G)).trans (dvd_of_eq he)))
  have : L.Normal := normal_of_index_eq_minFac_card (hi.trans heq.symm)
  let e := mulEquivOfPrimeCardEq (G := G ⧸ L) (L.index_eq_card.symm.trans hi) hh
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' L),
    e.surjective.comp (QuotientGroup.mk'_surjective L)⟩

end Separation

noncomputable section
variable {X Y : Type} [Group X] [Group Y]

theorem highest (X : Type) [Group X] [Finite X] :
    ∃ n, ∀ i, Subgroup.upperCentralSeries X i ≤ Subgroup.upperCentralSeries X n := by
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := (Set.range (Subgroup.upperCentralSeries X)).toFinite.exists_maximal
    (Set.range_nonempty _)
  refine ⟨n,fun i => ?_⟩
  rcases le_total i n with h|h
  · exact Subgroup.upperCentralSeries_mono X h
  · exact hm ⟨i,rfl⟩ (Subgroup.upperCentralSeries_mono X h)

def Z (X : Type) [Group X] [Finite X] := Subgroup.upperCentralSeries X (highest X).choose
instance zChar [Finite X] : (Z X).Characteristic := by unfold Z; infer_instance
abbrev Base (X : Type) [Group X] [Finite X] := X ⧸ Z X
abbrev q (X : Type) [Group X] [Finite X] : X →* Base X := QuotientGroup.mk' (Z X)

abbrev C (p : ℕ) := Multiplicative (ZMod p)
def Two (p : ℕ) (Y : Type) [Group Y] :=
  ∃ f : Y →* C p × C p, Function.Surjective f

variable [Finite X] [Finite Y]

theorem locked {α : Type} [PartialOrder α]
    (v : ∀ (A : Type) [Group A] [Finite A], α)
    (iso : ∀ {A B : Type} [Group A] [Group B] [Finite A] [Finite B],
      (A ≃* B) → v A = v B)
    (inc : ∀ {A : Type} [Group A] [Finite A], OnCycle A → v A ≤ v (MulAut A))
    (hc : OnCycle X) : v X = v (MulAut X) := by
  obtain ⟨n,hn,⟨e⟩⟩ := hc.2.2
  have ff : ∀ i, Finite (Level X i) := fun i => (levelCycle hc i).1
  have aux (i : ℕ) (hi : 1 ≤ i) : v (MulAut X) ≤ v (Level X i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => exact le_rfl
      | succ i =>
        have h := levelCycle hc (i+1)
        exact (ih (Nat.succ_pos _)).trans (inc h)
  exact le_antisymm (inc hc) ((aux n (by omega)).trans_eq (iso e))

theorem qsurj (X : Type) [Group X] [Finite X] : Function.Surjective (q X) :=
  QuotientGroup.mk'_surjective _

theorem qone {x : X} : q X x = 1 ↔ x ∈ Z X := QuotientGroup.eq_one_iff _

theorem zmap (e : X ≃* Y) : (Z X).map e.toMonoidHom = Z Y := by
  refine le_antisymm ((Subgroup.upperCentralSeries.map (f := e.toMonoidHom) e.surjective
    (highest X).choose).trans ((highest Y).choose_spec _)) ?_
  intro y hy
  exact ⟨e.symm y,(highest X).choose_spec _ (Subgroup.upperCentralSeries.map
    (f := e.symm.toMonoidHom) e.symm.surjective (highest Y).choose ⟨_,hy,rfl⟩),e.apply_symm_apply _⟩

def baseIso (e : X ≃* Y) : Base X ≃* Base Y := QuotientGroup.congr _ _ e (zmap e)

abbrev diag (X : Type) [Group X] [Finite X] := (q (MulAut X)).comp MulAut.conj

theorem diagKer (X : Type) [Group X] [Finite X] : (diag X).ker ≤ Z X :=
  fun x hx => (highest X).choose_spec _ (pull_conj (highest (MulAut X)).choose x (qone.mp hx))

theorem diagBounds (X : Type) [Group X] [Finite X] :
    Nat.card (Base X) ≤ Nat.card (diag X).range ∧
    Nat.card (diag X).range ≤ Nat.card (Base (MulAut X)) := by
  rw [← index_eq_card, ← index_ker]
  exact ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le (diagKer X)),by
    rw [index_ker]; exact card_le_card_group _⟩

theorem edge (hc : OnCycle X) :
    ∃ e : Base X ≃* Base (MulAut X), ∀ x, e (q X x) = q _ (MulAut.conj x) := by
  have he := locked (fun A _ _ => Nat.card (Base A))
    (fun e => Nat.card_congr (baseIso e).toEquiv)
    (fun {_} _ _ _ => (diagBounds _).1.trans (diagBounds _).2) hc
  obtain ⟨h₁,h₂⟩ := diagBounds X
  have hs : Function.Surjective (diag X) :=
    MonoidHom.range_eq_top.mp (eq_of_le_of_card_ge le_top (by
      rw [card_top]; exact he ▸ h₁))
  have hk : Z X = (diag X).ker := by
    apply Eq.symm
    apply eq_of_le_of_card_ge (diagKer X)
    have hi : (Z X).index = (diag X).ker.index := by
      rw [index_eq_card,index_ker]
      exact le_antisymm h₁ (h₂.trans_eq he.symm)
    apply le_of_mul_le_mul_left _ (show 0 < (Z X).index from Nat.pos_of_ne_zero index_ne_zero_of_finite)
    rw [index_mul_card,hi,index_mul_card]
  exact ⟨QuotientGroup.liftEquiv _ hs hk,fun _ => rfl⟩

theorem baseCenter (X : Type) [Group X] [Finite X] : center (Base X) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨x,rfl⟩ := qsurj X a
  apply mem_bot.mpr
  apply qone.mpr
  apply (highest X).choose_spec ((highest X).choose+1)
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  apply qone.mp
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp ha _).symm

theorem zsurj (f : X →* Y) (hf : Function.Surjective f) {x : X} (hx : x ∈ Z X) :
    f x ∈ Z Y :=
  (highest Y).choose_spec _ (Subgroup.upperCentralSeries.map hf (highest X).choose ⟨x,hx,rfl⟩)

omit [Finite X] in
theorem conjNat (a : MulAut X) (x : X) :
    a * MulAut.conj x * a⁻¹ = MulAut.conj (a x) := by
  apply MulEquiv.ext
  intro y
  obtain ⟨w,rfl⟩ := a.surjective y
  change a (x * a.symm (a w) * x⁻¹) = a x * a w * (a x)⁻¹
  rw [a.symm_apply_apply,map_mul,map_mul,map_inv]

theorem diagOnto (hc : OnCycle X) : Function.Surjective (diag X) := by
  obtain ⟨e,he⟩ := edge hc
  intro a
  obtain ⟨x,rfl⟩ := (e.surjective.comp (qsurj X)) a
  exact ⟨x,(he x).symm⟩

theorem bottomSeries (X : Type) [Group X] [Finite X] :
    ∃ n, ∀ i, (⊤ : Subgroup X).lowerCentralSeries n ≤ (⊤ : Subgroup X).lowerCentralSeries i := by
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := (Set.range (⊤ : Subgroup X).lowerCentralSeries).toFinite.exists_minimal
    (Set.range_nonempty _)
  refine ⟨n,fun i => ?_⟩
  rcases le_total i n with h|h
  · exact Subgroup.lowerCentralSeries_antitone _ h
  · exact hm ⟨i,rfl⟩ (Subgroup.lowerCentralSeries_antitone _ h)

def D (X : Type) [Group X] [Finite X] :=
  (⊤ : Subgroup X).lowerCentralSeries (bottomSeries X).choose
instance dChar : (D X).Characteristic := by unfold D; infer_instance

theorem dMap (f : X →* Y) (hf : Function.Surjective f) : (D X).map f = D Y := by
  refine le_antisymm ?_ ?_
  · refine (map_mono ((bottomSeries X).choose_spec (bottomSeries Y).choose)).trans ?_
    rw [map_lowerCentralSeries,map_top_of_surjective f hf]
    exact le_rfl
  · unfold D
    rw [map_lowerCentralSeries,map_top_of_surjective f hf]
    exact (bottomSeries Y).choose_spec _

theorem dNil (X : Type) [Group X] [Finite X] : Group.IsNilpotent X ↔ D X = ⊥ := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨n,hn⟩
    exact eq_bot_iff.mpr (((bottomSeries X).choose_spec n).trans_eq hn)
  · exact fun h => ⟨_,h⟩

theorem nilImage (f : X →* Y) (hf : Function.Surjective f)
    (h : ∀ x ∈ D X, f x = 1) : Group.IsNilpotent Y := by
  rw [dNil,← dMap f hf,Subgroup.map_eq_bot_iff]
  exact fun x hx => h x hx

/-- After factoring out the inner image of the residual, the quotient by the
hypercentre is a nilpotent image of X, hence trivial by centrelessness. -/
theorem residualCover (hc : OnCycle X) (u : MulAut X →* Y)
    (hu : Function.Surjective u) (hk : ∀ x ∈ D X, u (MulAut.conj x) = 1) :
    Group.IsNilpotent Y := by
  let f := ((q Y).comp u).comp MulAut.conj
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a,rfl⟩ := ((qsurj Y).comp hu) b
    obtain ⟨x,hx⟩ := diagOnto hc (q _ a)
    have hz : MulAut.conj x / a ∈ Z (MulAut X) := qone.mp (by rw [map_div,div_eq_one]; exact hx)
    have hh := qone.mpr (zsurj u hu hz)
    rw [map_div,map_div,div_eq_one] at hh
    exact ⟨x,hh⟩
  have : Group.IsNilpotent (Base Y) := nilImage f hf (by
    intro x hx
    change q Y (u (MulAut.conj x)) = 1
    rw [hk x hx,map_one])
  have : Subsingleton (Base Y) := not_nontrivial_iff_subsingleton.mp fun hn =>
    Group.IsNilpotent.center_ne_bot (Base Y) (baseCenter Y)
  exact ⟨(highest Y).choose,eq_top_iff.mpr fun y _ => qone.mp (Subsingleton.elim _ _)⟩

theorem dRange (hc : OnCycle X) : D (MulAut X) ≤ (D X).map MulAut.conj := by
  let M := (D X).map MulAut.conj
  have : M.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ a
    exact ⟨a x,characteristic_iff_le_comap.mp inferInstance a hx,(conjNat a x).symm⟩
  let f := QuotientGroup.mk' M
  have h := residualCover hc f (QuotientGroup.mk'_surjective M)
    (fun x hx => (QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩)
  have hd := (dMap f (QuotientGroup.mk'_surjective _)).trans ((dNil _).mp h)
  exact fun x hx => (QuotientGroup.eq_one_iff _).mp ((Subgroup.map_eq_bot_iff _).mp hd hx)

theorem dBound (hc : OnCycle X) : Nat.card (D (MulAut X)) ≤ Nat.card (D X) :=
  (Nat.card_le_card_of_injective _ (inclusion_injective (dRange hc))).trans
    (Nat.le_of_dvd Nat.card_pos ((D X).card_map_dvd _))

theorem dLocked (hc : OnCycle X) : Nat.card (D X) = Nat.card (D (MulAut X)) := by
  apply locked (α := OrderDual ℕ) (fun A _ _ => Nat.card (D A)) _ _ hc
  · intro A B _ _ _ _ e
    change Nat.card (D A) = Nat.card (D B)
    rw [← dMap e.toMonoidHom e.surjective]
    exact Nat.card_congr (e.subgroupMap (D A)).toEquiv
  · exact fun h => dBound h

theorem separate (hc : OnCycle X) (z : X) (hz : z ∈ center X) (hn : z ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P), Group.IsNilpotent P ∧
      ∃ f : X →* P, f z ≠ 1 := by
  let f := (MulAut.conj : X →* MulAut X).subgroupMap (D X)
  have hi : Function.Injective f := by
    apply ((Nat.bijective_iff_surjective_and_card f).mpr
      ⟨MonoidHom.subgroupMap_surjective _ _,?_⟩).1
    exact le_antisymm ((dLocked hc).le.trans
      (Nat.card_le_card_of_injective _ (inclusion_injective (dRange hc))))
      (Nat.le_of_dvd Nat.card_pos ((D X).card_map_dvd _))
  refine ⟨X ⧸ D X,inferInstance,inferInstance,
    nilImage (QuotientGroup.mk' (D X)) (QuotientGroup.mk'_surjective _)
      (fun _ hx => (QuotientGroup.eq_one_iff _).mpr hx), QuotientGroup.mk' (D X), ?_⟩
  intro h
  let t : D X := ⟨z,(QuotientGroup.eq_one_iff _).mp h⟩
  have he : f t = f 1 := by
    rw [map_one]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp hz x).symm
  exact hn (congrArg Subtype.val (hi he))

theorem action (hc : OnCycle X) :
    ∃ r : MulAut X →* Base X, (∀ a, r a = 1 ↔ a ∈ Z (MulAut X)) ∧
      ∀ a x, q X (a x) = MulAut.conj (r a) (q X x) := by
  obtain ⟨e,he⟩ := edge hc
  let r := e.symm.toMonoidHom.comp (q (MulAut X))
  refine ⟨r,fun a => e.symm.map_eq_one_iff.trans qone,?_⟩
  intro a x
  have hr : e (r a) = q _ a := e.apply_symm_apply _
  apply e.injective
  rw [he,← conjNat,map_mul,map_mul,map_inv,MulAut.conj_apply,map_mul,map_mul,map_inv,hr,he]

theorem trivialAction (hc : OnCycle X) (a : MulAut X) :
    a ∈ Z (MulAut X) ↔ ∀ x, q X (a x) = q X x := by
  obtain ⟨r,hr,ha⟩ := action hc
  rw [← hr]
  constructor
  · intro h x
    rw [ha,h,map_one,MulAut.one_apply]
  · intro h
    rw [← mem_bot,← baseCenter,mem_center_iff]
    intro b
    obtain ⟨x,rfl⟩ := qsurj X b
    exact (mul_inv_eq_iff_eq_mul.mp ((ha a x).symm.trans (h x))).symm

/-- Keep exactly those primary projections which can detect the centre. -/
def W (X : Type) [Group X] : Subgroup X where
  carrier := {x | ∀ p : ℕ, p.Prime → p ∣ Nat.card (center X) →
    ∀ (T : Type) [Group T] [Finite T], IsPGroup p T → ∀ f : X →* T, f x = 1}
  one_mem' := fun _ _ _ _ _ _ _ f => map_one f
  mul_mem' := by
    intro x y hx hy p hp hd T _ _ ht f
    rw [map_mul,hx p hp hd T ht f, hy p hp hd T ht f,one_mul]
  inv_mem' := by
    intro x hx p hp hd T _ _ ht f
    rw [map_inv,hx p hp hd T ht f,inv_one]

instance wChar : (W X).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx p hp hd T _ _ ht f
  exact hx p hp hd T ht (f.comp a.toMonoidHom)

theorem dW (X : Type) [Group X] [Finite X] : D X ≤ W X := by
  intro x hx p hp hd T _ _ ht f
  have : Fact p.Prime := ⟨hp⟩
  have hnil := (ht.to_subgroup f.range).isNilpotent
  have h := (dMap f.rangeRestrict f.rangeRestrict_surjective).trans ((dNil _).mp hnil)
  have h1 : f.rangeRestrict x = 1 := (Subgroup.map_eq_bot_iff _).mp h hx
  exact congrArg f.range.subtype h1

theorem wCenter (hc : OnCycle X) (x : X) (hx : x ∈ W X) (hz : x ∈ center X) : x = 1 := by
  classical
  by_contra hn
  obtain ⟨P,_,_,hP,f,hf⟩ := separate hc x hz hn
  obtain ⟨e⟩ := sylPi P
  apply hf
  apply e.symm.map_eq_one_iff.mp
  funext i
  let g := (Pi.evalMonoidHom (fun i : Pr P => ↥(Syl P i)) i).comp (e.symm.toMonoidHom.comp f)
  change g x = 1
  have hi := Nat.prime_of_mem_primeFactors i.property
  have : Fact i.val.Prime := ⟨hi⟩
  have hpg : IsPGroup i.val (Syl P i) := (default : Sylow i P).isPGroup'
  by_contra hne
  have hd : i.val ∣ Nat.card (center X) := (hpg.dvd_orderOf hne).trans
    ((orderOf_map_dvd (g.comp (center X).subtype) (⟨x,hz⟩ : center X)).trans (orderOf_dvd_natCard _))
  exact hne (hx i hi hd _ hpg g)

theorem wZ (hc : OnCycle X) : ∀ x ∈ W X, x ∈ Z X → x = 1 := by
  suffices h : ∀ n, ∀ x ∈ W X, x ∈ Subgroup.upperCentralSeries X n → x = 1 from
    h (highest X).choose
  intro n
  induction n with
  | zero => exact fun _ _ hx => hx
  | succ n ih =>
    intro x hx hz
    apply wCenter hc _ hx
    apply mem_center_iff.mpr
    intro y
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply ih _ _ (Subgroup.mem_upperCentralSeries_succ_iff.mp hz y)
    exact commutator_le_left (W X) ⊤ (commutator_mem_commutator hx (mem_top y))

theorem baseFaithful (X : Type) [Group X] [Finite X] :
    Function.Injective (MulAut.conj : Base X →* MulAut (Base X)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro b hb
  rw [← mem_bot,← baseCenter,mem_center_iff]
  intro y
  exact (mul_inv_eq_iff_eq_mul.mp (show b * y * b⁻¹ = y from DFunLike.congr_fun hb y)).symm

/-! The two characteristic projections of S1 §1. We keep their names
intrinsic to each group and transport both across an edge. -/

abbrev P (X : Type) [Group X] [Finite X] := X ⧸ D X
abbrev Q (X : Type) [Group X] [Finite X] := P (Base X)
abbrev low (X : Type) [Group X] [Finite X] : X →* P X := QuotientGroup.mk' (D X)

theorem low_surj (X : Type) [Group X] [Finite X] : Function.Surjective (low X) :=
  QuotientGroup.mk'_surjective _

theorem low_one {x : X} : low X x = 1 ↔ x ∈ D X := QuotientGroup.eq_one_iff _

def lowIso (e : X ≃* Y) : P X ≃* P Y :=
  QuotientGroup.congr _ _ e (dMap e.toMonoidHom e.surjective)

def proj (X : Type) [Group X] [Finite X] : P X →* Q X :=
  QuotientGroup.lift (D X) ((low (Base X)).comp (q X)) fun x hx =>
    low_one.mpr (by rw [← dMap (q X) (qsurj X)]; exact ⟨x,hx,rfl⟩)

theorem proj_low (x : X) : proj X (low X x) = low (Base X) (q X x) := rfl

def cover (X : Type) [Group X] [Finite X] : Cover (Q X) where
  P := P X
  π := proj X
  surj t := by
    obtain ⟨x,hx⟩ := ((low_surj (Base X)).comp (qsurj X)) t
    exact ⟨low X x,hx⟩

theorem cover_iso (e : X ≃* Y) : Rel (cover X) (cover Y) := by
  refine ⟨lowIso e,lowIso (baseIso e),?_⟩
  intro t
  obtain ⟨x,rfl⟩ := low_surj X t
  rfl

theorem joint (hc : OnCycle X) {x y : X} (hq : q X x = q X y)
    (hl : low X x = low X y) : x = y := by
  apply div_eq_one.mp
  apply wZ hc
  · apply dW X
    apply low_one.mp
    rwa [map_div,div_eq_one]
  · apply qone.mp
    rwa [map_div,div_eq_one]

/-- S1 (2): the simultaneous projections identify X with the fibre product. -/
theorem fibre (hc : OnCycle X) (k : Base X) (t : P X) (h : low (Base X) k = proj X t) :
    ∃! x : X, q X x = k ∧ low X x = t := by
  obtain ⟨y,rfl⟩ := low_surj X t
  have hd : k / q X y ∈ (D X).map (q X) := by
    rw [dMap _ (qsurj X),← low_one,map_div,div_eq_one]
    exact h
  obtain ⟨d,hd,hdq⟩ := hd
  have hk : q X (d * y) = k := by rw [map_mul,hdq,div_mul_cancel]
  have ht : low X (d * y) = low X y := by rw [map_mul,low_one.mpr hd,one_mul]
  exact ⟨d*y,⟨hk,ht⟩,fun x hx => joint hc (hx.1.trans hk.symm) (hx.2.trans ht.symm)⟩

theorem liftPair (hc : OnCycle X) (k : Base X) (b : MulAut (P X))
    (hb : ∀ t, proj X (b t) = low (Base X) k * proj X t * (low (Base X) k)⁻¹) :
    ∃ a : MulAut X, (∀ x, q X (a x) = MulAut.conj k (q X x)) ∧
      ∀ x, low X (a x) = b (low X x) := by
  have ex (x : X) : ∃ y : X, q X y = MulAut.conj k (q X x) ∧ low X y = b (low X x) := by
    apply (fibre hc _ _ ?_).exists
    rw [hb,proj_low,MulAut.conj_apply,map_mul,map_mul,map_inv]
  choose f hf hg using ex
  let a : X →* X :=
    { toFun := f
      map_one' := joint hc (by rw [hf,map_one,map_one]) (by rw [hg,map_one,map_one])
      map_mul' := by
        intro x y
        apply joint hc
        · rw [hf,map_mul,map_mul,map_mul,hf,hf]
        · rw [hg,map_mul,map_mul,map_mul,hg,hg] }
  have hi : Function.Injective a := by
    intro x y h
    change f x = f y at h
    apply joint hc
    · apply (MulAut.conj k).injective
      rw [← hf,← hf,h]
    · apply b.injective
      rw [← hg,← hg,h]
  exact ⟨MulEquiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩,hf,hg⟩

def lowAction (X : Type) [Group X] [Finite X] : MulAut X →* MulAut (P X) where
  toFun a := lowIso a
  map_one' := by
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rfl
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rfl

theorem lowAction_low (a : MulAut X) (x : X) : lowAction X a (low X x) = low X (a x) := rfl

section Motion
variable (r : MulAut X →* Base X) (hr : ∀ a x, q X (a x) = MulAut.conj (r a) (q X x))

def motion (r : MulAut X →* Base X) (hr : ∀ a x, q X (a x) = MulAut.conj (r a) (q X x)) :
    MulAut X →* Succ (proj X) :=
  (((low (Base X)).comp r).prod (lowAction X)).codRestrict _ (by
    intro a t
    obtain ⟨x,rfl⟩ := low_surj X t
    change proj X (low X (a x)) = low (Base X) (r a) * proj X (low X x) * (low (Base X) (r a))⁻¹
    rw [proj_low,hr,MulAut.conj_apply,map_mul,map_mul,map_inv,proj_low])

theorem motion_surj (hc : OnCycle X) : Function.Surjective (motion r hr) := by
  rintro ⟨⟨u,b⟩,hb⟩
  obtain ⟨k,rfl⟩ := low_surj (Base X) u
  obtain ⟨a,ha,ha'⟩ := liftPair hc k b hb
  have hk : r a = k := by
    apply baseFaithful
    apply MulEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := qsurj X z
    exact (hr a x).symm.trans (ha x)
  refine ⟨a,Subtype.ext (Prod.ext (congrArg (low (Base X)) hk) (MulEquiv.ext ?_))⟩
  intro t
  obtain ⟨x,rfl⟩ := low_surj X t
  exact ha' x

theorem motion_ker (hc : OnCycle X) (hrc : ∀ x, r (MulAut.conj x) = q X x) :
    D (MulAut X) = (motion r hr).ker := by
  have hd : D (MulAut X) = (D X).map MulAut.conj :=
    eq_of_le_of_card_ge (dRange hc) ((Nat.le_of_dvd Nat.card_pos
      ((D X).card_map_dvd _)).trans_eq (dLocked hc))
  rw [hd]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply Prod.ext
    · change low (Base X) (r (MulAut.conj x)) = 1
      rw [hrc,← proj_low,low_one.mpr hx,map_one]
    · apply MulEquiv.ext
      intro t
      obtain ⟨y,rfl⟩ := low_surj X t
      change low X (MulAut.conj x y) = low X y
      rw [MulAut.conj_apply,map_mul,map_mul,map_inv,low_one.mpr hx]
      simp
  · intro a ha
    have he : (low (Base X) (r a),lowAction X a) = (1,1) :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    have hm : r a ∈ (D X).map (q X) := by
      rw [dMap _ (qsurj X),← low_one]
      exact congrArg Prod.fst he
    obtain ⟨x,hx,hxa⟩ := hm
    refine ⟨x,hx,MulEquiv.ext fun y => joint hc ?_ ?_⟩
    · rw [hr,hr,hrc,hxa]
    · have h : low X (a y) = low X y :=
        DFunLike.congr_fun (show lowAction X a = 1 from congrArg Prod.snd he) (low X y)
      rw [h,MulAut.conj_apply,map_mul,map_mul,map_inv,low_one.mpr hx]
      simp

end Motion

/-- S1 (3) with change of base along the canonical hypercentral isomorphism. -/
theorem cover_edge (hc : OnCycle X) : Rel (succCover (cover X)) (cover (MulAut X)) := by
  obtain ⟨e,he⟩ := edge hc
  let r := e.symm.toMonoidHom.comp (q (MulAut X))
  have hrc (x : X) : r (MulAut.conj x) = q X x := by
    change e.symm (q _ (MulAut.conj x)) = q X x
    rw [← he,e.symm_apply_apply]
  have hr (a : MulAut X) (x : X) : q X (a x) = MulAut.conj (r a) (q X x) := by
    rw [← hrc,← conjNat,map_mul,map_mul,map_inv,hrc,MulAut.conj_apply]
  let f : P (MulAut X) ≃* Succ (proj X) :=
    QuotientGroup.liftEquiv _ (motion_surj r hr hc) (motion_ker r hr hc hrc)
  refine ⟨f.symm,lowIso e,?_⟩
  intro t
  obtain ⟨a,rfl⟩ := (f.surjective.comp (low_surj (MulAut X))) t
  change proj (MulAut X) (f.symm (f (low (MulAut X) a))) =
    low (Base (MulAut X)) (e (e.symm (q (MulAut X) a)))
  rw [f.symm_apply_apply,proj_low,e.apply_symm_apply]

/-! Lnd3b §3. Intrinsic scores avoid choosing a common base and untwisting. -/

omit [Finite X] [Finite Y] in
theorem twoIso {p : ℕ} (e : X ≃* Y) (h : Two p X) : Two p Y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩

theorem twoLow {p : ℕ} [Fact p.Prime] (h : Two p X) : Two p (P X) := by
  obtain ⟨f,hf⟩ := h
  have hn : Group.IsNilpotent (C p × C p) := by
    refine ⟨1,?_⟩
    rw [Subgroup.upperCentralSeries_one,center_eq_top_iff]
    infer_instance
  have hk : D X ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp
    ((dMap f hf).trans ((dNil _).mp hn))
  exact ⟨QuotientGroup.lift (D X) f hk,QuotientGroup.lift_surjective_of_surjective _ f hf hk⟩

open Classical in
def score (p : ℕ) (X : Type) [Group X] [Finite X] :=
  if Two p (Base X) then mx p (cover X) else 0

theorem scoreIso (p : ℕ) (e : X ≃* Y) : score p X = score p Y := by
  classical
  have ht : Two p (Base X) ↔ Two p (Base Y) :=
    ⟨twoIso (baseIso e),twoIso (baseIso e).symm⟩
  have hm : mx p (cover X) = mx p (cover Y) :=
    le_antisymm (mx_rel (cover_iso e)) (mx_rel (cover_iso e.symm))
  simp only [score,ht,hm]

theorem scoreInc {p : ℕ} [hp : Fact p.Prime] (hc : OnCycle X) :
    score p X ≤ score p (MulAut X) := by
  classical
  obtain ⟨e,_⟩ := edge hc
  by_cases ht : Two p (Base X)
  · rw [score,score,if_pos ht,if_pos (twoIso e ht)]
    obtain ⟨f,hf⟩ := twoLow ht
    exact (mx_succ_le hp.out hf (cover X)).trans (mx_rel (cover_edge hc))
  rw [score,if_neg ht]
  exact Nat.zero_le _

theorem centerWitness (hc : OnCycle X) (p : ℕ) [Fact p.Prime] (hd : p ∣ Nat.card (center X)) :
    ∃ v : P X, v ∈ (proj X).ker ⊓ center (P X) ∧ v ≠ 1 ∧ v ^ p = 1 := by
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨hpow,hne⟩ := orderOf_eq_prime_iff.mp hz
  have hq : q X z = 1 := qone.mpr ((highest X).choose_spec 1
    (by rw [Subgroup.upperCentralSeries_one]; exact z.property))
  refine ⟨low X z,⟨MonoidHom.mem_ker.mpr ?_,mem_center_iff.mpr ?_⟩,?_,?_⟩
  · rw [proj_low,hq,map_one]
  · intro t
    obtain ⟨x,rfl⟩ := low_surj X t
    rw [← map_mul,← map_mul,mem_center_iff.mp z.property x]
  · intro h
    exact hne (Subtype.ext (joint hc (hq.trans (map_one _).symm) (h.trans (map_one _).symm)))
  · rw [← map_pow,show (z : X) ^ p = 1 from congrArg (center X).subtype hpow,map_one]

theorem noTwo (hc : OnCycle X) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card (center X)) :
    ¬ Two p (Base X) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro ht
  obtain ⟨e,_⟩ := edge hc
  have he := locked (score p) (scoreIso p) (scoreInc (p := p)) hc
  rw [score,score,if_pos ht,if_pos (twoIso e ht)] at he
  obtain ⟨f,hf⟩ := twoLow ht
  have hlt := mx_succ_lt hp hf (cover X) (centerWitness hc p hd)
  exact (hlt.trans_le (mx_rel (cover_edge hc))).ne he

/-- A noncyclic finite p-group has two independent characters. After choosing
the first, kill a lift of a generator by passing to a maximal subgroup. -/
theorem twoOfNoncyclic {p : ℕ} [hp : Fact p.Prime] (hg : IsPGroup p X) (hn : ¬ IsCyclic X) :
    Two p X := by
  have : Nontrivial X := Nontrivial.of_not_isCyclic hn
  have : Group.IsNilpotent X := hg.isNilpotent
  have hcard : Nat.card (C p) = p := Nat.card_zmod _
  obtain ⟨f,hf⟩ := primeQuotient hg hcard
  obtain ⟨t,ht⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (C p))
  obtain ⟨x,hx⟩ := hf t
  have hne : zpowers x ≠ ⊤ := fun h => hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩)
  obtain ⟨L,hL,hle⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left hne
  have : L.Normal := NormalizerCondition.normal_of_coatom L Group.normalizerCondition_of_isNilpotent hL
  have : Nontrivial (X ⧸ L) := not_subsingleton_iff_nontrivial.mp
    (fun h => hL.1 (QuotientGroup.subgroup_eq_top_of_subsingleton L h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient L) hcard
  let b := g.comp (QuotientGroup.mk' L)
  have bx : b x = 1 := by
    change g (QuotientGroup.mk' L x) = 1
    rw [show QuotientGroup.mk' L x = 1 from (QuotientGroup.eq_one_iff _).mpr (hle (mem_zpowers _)),
      map_one]
  refine ⟨f.prod b,?_⟩
  rintro ⟨u,v⟩
  obtain ⟨y,hy⟩ := (hg'.comp (QuotientGroup.mk'_surjective L)) v
  have hm : u / f y ∈ zpowers t := by rw [ht]; trivial
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hm
  refine ⟨x ^ k * y,Prod.ext ?_ ?_⟩
  · change f (x ^ k * y) = u
    rw [map_mul,map_zpow,hx,hk,div_mul_cancel]
  · change b (x ^ k * y) = v
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]
    exact hy

omit [Finite X] in
theorem wOutside {p : ℕ} [hp : Fact p.Prime] (hd : ¬ p ∣ Nat.card (center X)) :
    Syl X p ≤ W X := by
  intro x hx r hr hrd T _ _ ht f
  have : Fact r.Prime := ⟨hr⟩
  have hne : r ≠ p := fun h => hd (h ▸ hrd)
  obtain ⟨k,hk⟩ := (default : Sylow p X).isPGroup' ⟨x,hx⟩
  have hpow : f x ^ p ^ k = 1 := by
    rw [← map_pow,show x ^ p ^ k = 1 from congrArg (Syl X p).subtype hk,map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (ht.orderOf_coprime (((Nat.coprime_primes hr hp.out).mpr hne).pow_right k) (f x))
    dvd_rfl (orderOf_dvd_of_pow_eq_one hpow))

theorem quotientCyclic (hc : OnCycle X) {p : ℕ} [hp : Fact p.Prime]
    (hg : IsPGroup p Y) (f : X →* Y) (hf : Function.Surjective f)
    (hw : W X ≤ f.ker) (hz : Z X ≤ f.ker) : IsCyclic Y := by
  by_contra hn
  have hd : p ∣ Nat.card (center X) := by
    by_contra h
    let Q := Sylow.mapSurjective hf (default : Sylow p X)
    have htop : (⊤ : Subgroup Y) ≤ Q := (Q.is_maximal' (hg.to_subgroup _) le_top).le
    have : Nontrivial Y := Nontrivial.of_not_isCyclic hn
    obtain ⟨y,hy⟩ := exists_ne (1 : Y)
    obtain ⟨x,hx,rfl⟩ := (show y ∈ (Syl X p).map f from htop (mem_top y))
    exact hy (hw (wOutside h hx))
  obtain ⟨u,hu⟩ := twoOfNoncyclic hg hn
  exact noTwo hc p hp.out hd ⟨u.comp (QuotientGroup.lift (Z X) f hz),
    hu.comp (QuotientGroup.lift_surjective_of_surjective _ f hf hz)⟩

theorem quotientComm (hc : OnCycle X) [Group.IsNilpotent Y]
    (f : X →* Y) (hf : Function.Surjective f) (hw : W X ≤ f.ker) (hz : Z X ≤ f.ker)
    (a b : Y) : a * b = b * a := by
  classical
  obtain ⟨e⟩ := sylPi Y
  apply e.symm.injective
  rw [map_mul,map_mul]
  funext i
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let g := (Pi.evalMonoidHom (fun i : Pr Y => ↥(Syl Y i)) i).comp e.symm.toMonoidHom
  have hs : Function.Surjective g := by
    intro t
    refine ⟨e (Pi.mulSingle i t),?_⟩
    change e.symm (e _) i = t
    rw [e.symm_apply_apply,Pi.mulSingle_eq_same]
  have : IsCyclic (Syl Y i) := quotientCyclic hc (default : Sylow i Y).isPGroup'
    (g.comp f) (hs.comp hf)
    (fun x hx => show g (f x) = 1 by rw [MonoidHom.mem_ker.mp (hw hx),map_one])
    (fun x hx => show g (f x) = 1 by rw [MonoidHom.mem_ker.mp (hz hx),map_one])
  exact (inferInstance : IsMulCommutative (Syl Y i)).is_comm.comm _ _

theorem cutoff (hc : OnCycle X) :
    ∃ W : Subgroup X, W.Characteristic ∧ (∀ x ∈ W, x ∈ Z X → x = 1) ∧
      ∀ x y : X, ∃ w ∈ W, q X w = q X ⁅x,y⁆ := by
  let M := W X ⊔ Z X
  let f := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hw : W X ≤ f.ker := fun x hx => (QuotientGroup.eq_one_iff x).mpr (mem_sup_left hx)
  have hz : Z X ≤ f.ker := fun x hx => (QuotientGroup.eq_one_iff x).mpr (mem_sup_right hx)
  have : Group.IsNilpotent (X ⧸ M) := nilImage f hf (fun _ hx => hw (dW X hx))
  refine ⟨W X,inferInstance,wZ hc,?_⟩
  intro x y
  have h : ⁅x,y⁆ ∈ W X ⊔ Z X := by
    apply (QuotientGroup.eq_one_iff _ (N := M)).mp
    change f ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact quotientComm hc f hf hw hz _ _
  obtain ⟨w,h₁,z,h₂,h₃⟩ := mem_sup_of_normal_right.mp h
  exact ⟨w,h₁,by rw [← h₃,map_mul,qone.mpr h₂,mul_one]⟩

section Splitting
variable {N : Subgroup X} [N.Characteristic]

abbrev remQ (N : Subgroup X) [N.Characteristic] := QuotientGroup.mk' N

theorem jointEq (hi : ∀ x ∈ N, x ∈ Z X → x = 1) {x y : X}
    (hq : q X x = q X y) (hn : remQ N x = remQ N y) : x = y := by
  apply div_eq_one.mp
  apply hi
  · apply (QuotientGroup.eq_one_iff _ (N := N)).mp
    change remQ N (x / y) = 1
    rw [map_div,div_eq_one]
    exact hn
  · apply qone.mp
    rw [map_div,div_eq_one]
    exact hq

omit [Finite X] in
theorem remPreserved (a : MulAut X) {x y : X} (h : remQ N x = remQ N y) :
    remQ N (a x) = remQ N (a y) := by
  have hxy : x / y ∈ N := (QuotientGroup.eq_one_iff _).mp
    (show remQ N (x / y) = 1 by rw [map_div,div_eq_one]; exact h)
  have ha : a (x / y) ∈ N := characteristic_iff_le_comap.mp inferInstance a hxy
  rw [← div_eq_one,← map_div,← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ha

/-- On the base act by conjugation, and on the retained primary quotients
act trivially. The commutator condition gives existence of the lift;
injectivity of the pair of projections then gives all its laws. -/
theorem oneLift (hi : ∀ x ∈ N, x ∈ Z X → x = 1)
    (hw : ∀ x y : X, ∃ w ∈ N, q X w = q X ⁅x,y⁆) (b : Base X) :
    ∃ a : MulAut X, (∀ y, q X (a y) = MulAut.conj b (q X y)) ∧
      ∀ y, remQ N (a y) = remQ N y := by
  obtain ⟨x,rfl⟩ := qsurj X b
  have h (y : X) : ∃ z : X, q X z = MulAut.conj (q X x) (q X y) ∧ remQ N z = remQ N y := by
    obtain ⟨w,h₁,h₂⟩ := hw x y
    refine ⟨w*y,?_,?_⟩
    · rw [map_mul,h₂,map_commutatorElement,commutatorElement_def,MulAut.conj_apply,
        inv_mul_cancel_right]
    · rw [map_mul,show remQ N w = 1 from (QuotientGroup.eq_one_iff _).mpr h₁,one_mul]
  choose f hf hg using h
  let t : X →* X :=
    { toFun := f
      map_one' := jointEq hi (by rw [hf,map_one,map_one]) (hg _)
      map_mul' := by
        intro u v
        apply jointEq hi
        · rw [hf,map_mul,map_mul,map_mul,hf,hf]
        · rw [hg,map_mul,map_mul,hg,hg] }
  have inj : Function.Injective t := by
    intro a b hab
    change f a = f b at hab
    apply jointEq hi
    · apply (MulAut.conj (q X x)).injective
      rw [← hf,← hf,hab]
    · rw [← hg a,← hg b,hab]
  exact ⟨MulEquiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩,hf,hg⟩

theorem sectionLift (hc : OnCycle X) (hi : ∀ x ∈ N, x ∈ Z X → x = 1)
    (hw : ∀ x y : X, ∃ w ∈ N, q X w = q X ⁅x,y⁆) :
    ∃ s : Base X →* MulAut X, (∀ b y, q X (s b y) = MulAut.conj b (q X y)) ∧
      ∀ b (a : Z (MulAut X)), Commute (s b) a.val := by
  choose f hf hg using oneLift hi hw
  let s : Base X →* MulAut X :=
    { toFun := f
      map_one' := by
        apply MulEquiv.ext
        intro x
        apply jointEq hi
        · rw [hf,map_one,MulAut.one_apply,MulAut.one_apply]
        · exact hg _ _
      map_mul' := by
        intro b c
        apply MulEquiv.ext
        intro x
        rw [MulAut.mul_apply]
        apply jointEq hi
        · rw [hf,hf,hf,map_mul,MulAut.mul_apply]
        · rw [hg,hg,hg] }
  refine ⟨s,hf,?_⟩
  intro b a
  have ha := (trivialAction hc a.val).mp a.property
  show f b * a.val = a.val * f b
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply,MulAut.mul_apply]
  apply jointEq hi
  · rw [hf,ha,ha,hf]
  · rw [hg,remPreserved a.val (hg b x)]

end Splitting

theorem zNil (X : Type) [Group X] [Finite X] : Group.IsNilpotent (Z X) := by
  have h (n : ℕ) (x : Z X) (hx : x.val ∈ Subgroup.upperCentralSeries X n) :
      x ∈ Subgroup.upperCentralSeries (Z X) n := by
    induction n generalizing x with
    | zero => exact mem_bot.mpr (Subtype.ext (mem_bot.mp hx))
    | succ n ih =>
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      exact ih _ (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y.val)
  exact ⟨(highest X).choose,eq_top_iff.mpr fun x _ => h _ x x.property⟩

theorem splitProduct (r : Y →* Base X) (hr : ∀ a, r a = 1 ↔ a ∈ Z Y)
    (s : Base X →* Y) (hs : ∀ k, r (s k) = k) (hcomm : ∀ k (a : Z Y), Commute (s k) a.val) :
    ∃ e : Base X × Z Y ≃* Y, ∀ k z, r (e (k,z)) = k := by
  let f := s.noncommCoprod (Z Y).subtype hcomm
  have proj (k : Base X) (z : Z Y) : r (f (k,z)) = k := by
    change r (s k * (z : Y)) = k
    rw [map_mul,hs,(hr _).mpr z.property,mul_one]
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      rintro ⟨k,z⟩ h
      have hk : k = 1 := by rw [← proj k z,h,map_one]
      change s k * (z : Y) = 1 at h
      rw [hk,map_one,one_mul] at h
      exact Prod.ext hk (Subtype.ext h)
    · intro y
      have hz : (s (r y))⁻¹ * y ∈ Z Y := (hr _).mp (by rw [map_mul,map_inv,hs,inv_mul_cancel])
      exact ⟨(r y,⟨_,hz⟩),mul_inv_cancel_left _ _⟩
  exact ⟨MulEquiv.ofBijective f bij,proj⟩

theorem completeFactor (hc : OnCycle Y) (r : Y →* Base X) (hr : ∀ a, r a = 1 ↔ a ∈ Z Y)
    (e : Base X × Z Y ≃* Y) (he : ∀ k z, r (e (k,z)) = k) :
    IsCompleteGroup (Base X) := by
  obtain ⟨u,_,hu⟩ := action hc
  refine ⟨baseCenter X,?_⟩
  intro a
  let b : MulAut Y := e.symm.trans ((MulEquiv.prodCongr a (MulEquiv.refl (Z Y))).trans e)
  obtain ⟨y,hy⟩ := qsurj Y (u b)
  refine ⟨r y,MulEquiv.ext fun k => ?_⟩
  have h (x : Y) : q Y (b x) = q Y (MulAut.conj y x) := by
    rw [hu,← hy,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have hh (x : Y) : r (b x) = r (MulAut.conj y x) := by
    rw [← div_eq_one,← map_div,hr,← qone,map_div,div_eq_one]
    exact h x
  have hb : b (e (k,1)) = e (a k,1) := by
    change e ((MulEquiv.prodCongr a (MulEquiv.refl (Z Y))) (e.symm (e (k,1)))) = _
    rw [e.symm_apply_apply]
    rfl
  have eq := hh (e (k,1))
  rw [hb,he,MulAut.conj_apply,map_mul,map_mul,map_inv,he] at eq
  exact eq.symm

theorem successor (hc : OnCycle X) : DirectShape (MulAut X) (Base X) (Z (MulAut X)) := by
  obtain ⟨N,hN,hi,hw⟩ := cutoff hc
  obtain ⟨s,hs,hcomm⟩ := sectionLift hc hi hw
  obtain ⟨r,hr,ha⟩ := action hc
  have hrs (k : Base X) : r (s k) = k := by
    apply baseFaithful
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := qsurj X t
    exact (ha _ _).symm.trans (hs _ _)
  obtain ⟨e,he⟩ := splitProduct r hr s hrs hcomm
  exact ⟨⟨e.symm⟩,completeFactor (autCycle hc) r hr e he,zNil _⟩

end
end NonDirect.Tower

attribute [local instance] NonDirect.Tower.levelGroup

theorem nondirect_false (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  have _ := hnil
  obtain ⟨n,hn,⟨e⟩⟩ := hG.2.2
  cases n with
  | zero => omega
  | succ n =>
    have hc := NonDirect.Tower.levelCycle hG n
    have : Finite (NonDirect.Tower.Level G n) := hc.1
    obtain ⟨⟨a⟩,hk,hz⟩ := NonDirect.Tower.successor hc
    exact hnd _ _ ⟨⟨e.symm.trans a⟩,hk,hz⟩

end MO27861Skel
