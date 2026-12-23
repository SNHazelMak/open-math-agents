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
