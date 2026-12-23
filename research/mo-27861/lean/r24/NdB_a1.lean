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


/-! ## Nondirect leaf: assembly

Remaining gap (single sorried helper): `NonDirect.nondirect_orbit`.
Everything else in this leaf is proved: the Lnd3b one-step growth `NonDirect.grow`, the local
strictness `NonDirect.step`, transport of admissible subgroups along twisted isomorphisms of covers
`NonDirect.admissible_rel`, and the periodicity contradiction `NonDirect.periodic_false`. -/

namespace NonDirect

/-- The data produced by S1 §1 (2)–(4) + N1f for a non-nilpotent, nondirect cycle member:
a finite group `Q`, a prime `p` with `Q ↠ C_p × C_p`, a sequence of finite covers
`c i : P_i ↠ Q` with `P_{i+1} ≅ T_Q(P_i)` over `Q` up to a twist, returning after `ℓ ≥ 1` steps,
whose initial kernel contains a nontrivial central element of order `p`. -/
structure Orbit where
  Q : Type
  [grp : Group Q]
  [fin : Finite Q]
  p : ℕ
  hp : p.Prime
  two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p)
  htwo : Function.Surjective two
  c : ℕ → Cover Q
  hrel : ∀ i, Rel (succCover (c i)) (c (i + 1))
  ℓ : ℕ
  hℓ : 1 ≤ ℓ
  hper : Rel (c ℓ) (c 0)
  hv : ∃ v : (c 0).P, v ∈ (c 0).π.ker ⊓ Subgroup.center (c 0).P ∧ v ≠ 1 ∧ v ^ p = 1

attribute [instance] Orbit.grp Orbit.fin

/-- REMAINING GAP. Informal proof (verified: S1 §1 (2)–(4) in `aletheia/g15/S1_gen.md`,
N1f (a4),(b)–(d) in `aletheia/g13/N1f_rev.md`, Lnd3b §4 in `aletheia/g22/Lnd3b_gen.md`).
Let `G = G_0, G_1 = Aut G_0, …` be the cycle through `G` (period `ℓ₀ ≥ 2`).
(1) Structure (S1 §1 (2)–(4)): `K = G/Z_∞(G)` is centreless and the same for all members,
  `Q = K/γ_∞(K)` is its largest nilpotent quotient, and there are finite nilpotent covers
  `π_i : P_i ↠ Q` with `G_i ≅ K ×_Q P_i` and `P_{i+1} ≅ T_Q(P_i) = Succ π_i` over `Q`
  (after the S1 twist removal, up to an automorphism of `Q`); `P_{i+ℓ₀} ≅ P_i` up to twist.
(2) Dichotomy (Lnd3b §4): suppose for every `i` and every prime `p` with noncyclic Sylow `Q_p`
  the Sylow `p`-subgroup of `ker π_i` is trivial. For cyclic `Q_p` the local successor is
  `Q_p × R(P_{i,p})` (all `c_q` trivial on `Q_p`), so by the product formula N1f (a4) every
  `π_i` is direct over `Q`; then every automorphism of `Q` lifts, and N1f (c)
  (`r_K⁻¹(Λ(P_i)) = Inn K`) gives `Aut K = Inn K`, i.e. `K` complete, so
  `G ≅ K × ker π_0` with nilpotent second factor: `DirectShape G K (ker π_0)`, contradicting `hnd`.
(3) Hence some `i` and prime `p` with `Q_p` noncyclic have `N_{i,p} ≠ 1`. As `P_i` is nilpotent,
  `N_{i,p} ⊓ Z(P_{i,p}) ≠ 1` by the class equation, and it is central in `P_i` (other Sylow
  factors commute); Cauchy gives `v` of order `p`. `Q_p` noncyclic gives `d_p(Q) ≥ 2`, i.e. a
  surjection `two : Q ↠ C_p × C_p` (Burnside basis theorem on the Frattini quotient).
  Reindex `c j := P_{i+j}`, `ℓ := ℓ₀`. Non-nilpotency of `G` makes `Q ≠ K` meaningful but is only
  used through (1). -/
theorem nondirect_orbit (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : Nonempty Orbit := by
  sorry

theorem Orbit.false (O : Orbit) : False :=
  periodic_false O.hp O.htwo O.c O.hrel O.hℓ O.hper O.hv

end NonDirect

theorem nondirect_false (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  obtain ⟨O⟩ := NonDirect.nondirect_orbit G hG hnil hnd
  exact O.false

end MO27861Skel
