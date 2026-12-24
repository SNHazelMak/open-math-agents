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

namespace PG

-- BEGIN PGDEFS
/-! ## Invariants (Lp5b, "Claim" and §0–§2 notation)

All invariants are honest definitions for an arbitrary group `P` and a prime `p`;
they are only *used* for finite `p`-groups. -/

open Subgroup

/-- `H` is elementary abelian of exponent dividing `p`. -/
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

/-- `a(P)`: the largest dimension of an elementary abelian `p`-subgroup (Lp5b, Claim). -/
noncomputable def eaRank (p : ℕ) (P : Type) [Group P] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}

/-- A *maximum*: an elementary abelian subgroup of dimension `a(P)`. -/
def IsMaximum (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsElemAb p M ∧ Nat.card M = p ^ eaRank p P

/-- The cost of `M`: `log_p |(⟨M^P⟩)'|`. -/
noncomputable def maxCost (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  Nat.log p (Nat.card ↥⁅normalClosure (M : Set P), normalClosure (M : Set P)⁆)

/-- `q(P) = min` of the cost over all maxima (Lp5b, Claim). -/
noncomputable def qInv (p : ℕ) (P : Type) [Group P] : ℕ :=
  sInf {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c}

/-- Exponent of the centre (P3 §1). -/
noncomputable def zExp (P : Type) [Group P] : ℕ := Monoid.exponent (center P)

/-- `|S|` for `S = Z(P)[p]`; thus `r = log_p (sCard p P)` and `r ≥ 2 ↔ p < sCard p P`. -/
noncomputable def sCard (p : ℕ) (P : Type) [Group P] : ℕ :=
  Nat.card {z : P // z ∈ center P ∧ z ^ p = 1}

/-- The centre is elementary abelian (`S = Z(P)`, Lp5b §5 end / §6). -/
def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1

/-- `S = Z(P)[p] ≤ Φ(P)` (Lp5b §1). -/
def SLeFrat (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ z ∈ center P, z ^ p = 1 → z ∈ frattini P

/-- A normal maximum. -/
def IsNormalMax (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsMaximum p M ∧ M.Normal

/-- The large-centralizer alternative of Lp5b §4–§5: a normal maximum `M` with `C_P(M) > M`. -/
def BigCent (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, IsNormalMax p M ∧ M < centralizer (M : Set P)

/-- Lp5b §5 conclusion "T is the unique subgroup of order p in W = P/M", phrased without
quotients: for every normal maximum `M` with `C_P(M) > M` there is exactly one subgroup `H ≥ M`
with `|H : M| = p`. -/
def UniqAbove (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsNormalMax p M → M < centralizer (M : Set P) →
    ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M

/-- A nonabelian *equality edge* `P → Aut P` of `p`-groups (Lp5b §1): `P`, `Aut P` are `p`-groups,
`P` is nonabelian and `a(Aut P) = a(P)`. -/
def Edge (p : ℕ) (P : Type) [Group P] : Prop :=
  IsPGroup p P ∧ IsPGroup p (MulAut P) ∧ ¬ IsMulCommutative P ∧ eaRank p (MulAut P) = eaRank p P

-- END PGDEFS

/-! ## Lp5b §7: central shifts on the equality edge -/

namespace Jordan
variable {p : ℕ} {P : Type} [Group P]

-- The shift bound and cyclic norm from the proof of `uniq_above`.
def fixes (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | ∀ m ∈ M, a m = m}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb m hm
    rw [MulAut.mul_apply, hb m hm, ha m hm]
  inv_mem' := by
    intro a ha m hm
    apply a.injective
    rw [MulAut.apply_inv_self, ha m hm]

def onCosets (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, x⁻¹ * a x ∈ M}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    simpa only [MulAut.mul_apply, mul_assoc, mul_inv_cancel_left] using
      M.mul_mem (hb x) (ha (b x))
  inv_mem' := by
    intro a ha x
    simpa only [MulAut.apply_inv_self, mul_inv_rev, inv_inv] using M.inv_mem (ha (a⁻¹ x))

def shifts (M : Subgroup P) := fixes M ⊓ onCosets M

/-- When `x^p ∈ M`, the powers of lifts are the cyclic norm image translated by `x^p`. -/
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z

variable {M B : Subgroup P}

variable {L J : Subgroup P}

/-! A direct proof of the obstruction bound and the splitting consequence
needed in Lp5b §4. Suppose a central line U = ⟨u⟩ in W acts trivially on F.
Write C for the normalized functions satisfying the cocycle law just along u.
After translation and renormalization, C is a W/U-module whose W-fixed points
are precisely the cocycles. Evaluation at u maps C onto F, and its kernel
contains the normalized functions on W/U. Thus |C| ≥ |F|^|W/U|. On the other
hand C embeds into the functions on W/U with values in its fixed space.

Equality makes this embedding onto. For any other order-p line H, evaluation
at u is onto even on H-fixed points (`lift_fixed`); the cyclic norm is onto
the H-fixed points in the function module. Together these give `norm_surj`
without lifting matrices to characteristic zero. -/
namespace Cyc
variable {p : ℕ} {W F : Type} [Group W] [CommGroup F]

lemma retractEA (hp : p.Prime) (he : ∀ x : F, x ^ p = 1) (A : Subgroup F) :
    ∃ f : F →* A, ∀ a : A, f a = a := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive F) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (he x.toMul))
  let _ : Module (ZMod p) (Additive A) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul
      (show x.toMul ^ p = 1 from Subtype.ext (he _)))
  let i : Additive A →ₗ[ZMod p] Additive F := A.subtype.toAdditive.toZModLinearMap p
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective i
    (LinearMap.ker_eq_bot.mpr (fun x y h =>
      congrArg Additive.ofMul (show x.toMul = y.toMul from Subtype.ext h)))
  exact ⟨MonoidHom.toAdditive.symm r.toAddMonoidHom, fun a =>
    LinearMap.congr_fun hr (Additive.ofMul a)⟩

def fixed (ρ : W →* MulAut F) : Subgroup F where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' := fun g => map_one _
  mul_mem' := fun {x y} hx hy g => by rw [map_mul, hx g, hy g]
  inv_mem' := fun {x} hx g => by rw [map_inv, hx g]

/-- Translate a projection onto the fixed subgroup. Its common kernel has
no nontrivial fixed point, so is trivial by the p-group orbit count. -/
lemma embed [Finite W] [Finite F] (hp : p.Prime) (hW : IsPGroup p W)
    (he : ∀ x : F, x ^ p = 1) (ρ : W →* MulAut F) (U : Subgroup W) [U.Normal]
    (hu : ∀ g ∈ U, ρ g = 1) :
    ∃ i : F →* ((W ⧸ U) → fixed ρ), Function.Injective i ∧
      ∀ x g t, i (ρ g x) t = i x (t * QuotientGroup.mk' U g) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := retractEA hp he (fixed ρ)
  let q := QuotientGroup.mk' U
  let σ := QuotientGroup.lift U ρ (show U ≤ ρ.ker from fun g hg => hu g hg)
  let i : F →* ((W ⧸ U) → fixed ρ) :=
    { toFun x t := r (σ t x)
      map_one' := by funext t; simp
      map_mul' := by intro x y; funext t; simp }
  have hi (x g t) : i (ρ g x) t = i x (t * q g) := by
    change r (σ t (σ (q g) x)) = r (σ (t * q g) x)
    rw [map_mul, MulAut.mul_apply]
  refine ⟨i, ?_, hi⟩
  have hk (g : W) (x : i.ker) : ρ g x.val ∈ i.ker := by
    apply MonoidHom.mem_ker.mpr
    funext t
    rw [hi, MonoidHom.mem_ker.mp x.property]
    rfl
  let _ : MulAction W i.ker :=
    { smul := fun g x => ⟨ρ g x.val, hk g x⟩
      one_smul := fun x => Subtype.ext (show ρ 1 x.val = x.val by rw [map_one]; rfl)
      mul_smul := fun a b x => Subtype.ext
        (show ρ (a*b) x.val = ρ a (ρ b x.val) by rw [map_mul]; rfl) }
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra hh
  have hf : IsPGroup p F := fun x => ⟨1, by rw [pow_one, he]⟩
  have hd := (hf.to_subgroup i.ker).card_eq_or_dvd.resolve_left
    (fun h => hh (eq_bot_of_card_eq _ h))
  obtain ⟨x, hx, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point i.ker hd
    (a := 1) (fun g => Subtype.ext (map_one (ρ g)))
  let y : fixed ρ := ⟨x.val, fun g => congrArg Subtype.val (hx g)⟩
  have h : r (σ 1 y.val) = 1 := congrFun (MonoidHom.mem_ker.mp x.property) 1
  rw [map_one, MulAut.one_apply, hr] at h
  exact hne (Subtype.ext (congrArg (fixed ρ).subtype h.symm))

variable (ρ : W →* MulAut F) (u : W)

/-- Normalized representatives of the u-fixed classes of the quotient of
the coinduced module by the diagonal copy of F. -/
def cochains : Subgroup (W → F) where
  carrier := {f | f 1 = 1 ∧ ∀ t, f (t*u) = f t * ρ t (f u)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], fun t => by
      simp only [Pi.mul_apply, ha', hb', map_mul]
      ac_rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by simp [ha], fun t => by simp [ha', mul_comm]⟩

variable {ρ u}

def act (hz : u ∈ center W) (hu : ρ u = 1) (g : W) (f : cochains ρ u) : cochains ρ u :=
  ⟨fun t => f.val (t*g) / ρ t (f.val g), by
    constructor
    · simp
    intro t
    dsimp only
    rw [mul_assoc, ← mem_center_iff.mp hz g, ← mul_assoc, f.property.2,
      f.property.2, map_mul ρ, map_mul ρ, hu, mul_one,
      MulAut.mul_apply, MulAut.one_apply, mul_div_cancel_left, div_mul_eq_mul_div]⟩

lemma act_mul (hz : u ∈ center W) (hu : ρ u = 1) (g h : W) (f : cochains ρ u) :
    act hz hu (g*h) f = act hz hu g (act hz hu h f) := by
  apply Subtype.ext
  funext t
  simp only [act, map_div, map_mul, MulAut.mul_apply, mul_assoc]
  rw [div_div_div_cancel_right]

lemma act_one (hz : u ∈ center W) (hu : ρ u = 1) (f : cochains ρ u) :
    act hz hu 1 f = f := by
  apply Subtype.ext
  funext t
  simp [act, f.property.1]

def action (hz : u ∈ center W) (hu : ρ u = 1) : W →* MulAut (cochains ρ u) where
  toFun g :=
    { toFun := act hz hu g
      invFun := act hz hu g⁻¹
      left_inv := by intro f; rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := by intro f; rw [← act_mul, mul_inv_cancel, act_one]
      map_mul' := by
        intro f k
        apply Subtype.ext
        funext t
        simp only [act, coe_mul, Pi.mul_apply, map_mul, div_mul_div_comm] }
  map_one' := MulEquiv.ext (act_one hz hu)
  map_mul' := fun g h => MulEquiv.ext (act_mul hz hu g h)

lemma action_eval (hz : u ∈ center W) (hu : ρ u = 1) (g : W) (f : cochains ρ u) :
    (action hz hu g f).val u = ρ g (f.val u) := by
  change f.val (u*g) / ρ u (f.val g) = _
  rw [← mem_center_iff.mp hz g, f.property.2, hu, MulAut.one_apply, mul_div_cancel_left]

lemma action_kill (hz : u ∈ center W) (hu : ρ u = 1) : action hz hu u = 1 := by
  apply MulEquiv.ext
  intro f
  apply Subtype.ext
  funext t
  change f.val (t*u) / ρ t (f.val u) = f.val t
  rw [f.property.2, mul_div_cancel_right]

variable {U : Subgroup W}

/-- Take the U-coordinate within each left coset of ⟨x⟩ × U. -/
lemma coord (hz : U ≤ center W) (x : W) (hd : ∀ w ∈ U, w ∈ zpowers x → w = 1) :
    ∃ c : W → U, c 1 = 1 ∧ (∀ t (v : U), c (t*v.val) = c t * v) ∧
      (∀ t, c (t*x) = c t) := by
  have : U.Normal := by
    constructor
    intro a ha g
    rw [mem_center_iff.mp (hz ha) g, mul_inv_cancel_right]
    exact ha
  let K := zpowers x ⊔ U
  let r (t : W) := (QuotientGroup.mk t : W ⧸ K).out
  have ex (t : W) : ∃ v : U, ∃ b ∈ zpowers x, r t * (b*v.val) = t := by
    have hm : (r t)⁻¹ * t ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' _)
    obtain ⟨b, hb, a, ha, he⟩ := mem_sup_of_normal_right.mp hm
    exact ⟨⟨a, ha⟩, b, hb, by rw [he, mul_inv_cancel_left]⟩
  choose c b hb he using ex
  have uniq (t : W) (a : U) (y : W) (hy : y ∈ zpowers x)
      (h : r t * (y*a.val) = t) : c t = a := by
    have h' := mul_left_cancel ((he t).trans h.symm)
    have hh : (c t).val * a.val⁻¹ = (b t)⁻¹ * y := by
      rw [← mul_inv_eq_iff_eq_mul] at h'
      rw [← h', mul_assoc (b t), inv_mul_cancel_left]
    exact Subtype.ext (mul_inv_eq_one.mp (hd _ (U.mul_mem (c t).property (U.inv_mem a.property))
      (hh.symm ▸ (zpowers x).mul_mem ((zpowers x).inv_mem (hb t)) hy)))
  refine ⟨fun t => (c 1)⁻¹ * c t, inv_mul_cancel _, ?_, ?_⟩
  · intro t a
    rw [mul_assoc]
    apply congrArg ((c 1)⁻¹ * ·)
    apply uniq _ _ (b t) (hb t)
    have hr : r (t*a.val) = r t := congrArg Quotient.out
      (QuotientGroup.mk_mul_of_mem t (show a.val ∈ K from mem_sup_right a.property))
    rw [hr, coe_mul, ← mul_assoc (b t), ← mul_assoc, he]
  · intro t
    apply congrArg ((c 1)⁻¹ * ·)
    apply uniq _ _ (b t*x) ((zpowers x).mul_mem (hb t) (mem_zpowers x))
    have hr : r (t*x) = r t := congrArg Quotient.out
      (QuotientGroup.mk_mul_of_mem t (show x ∈ K from mem_sup_left (mem_zpowers x)))
    rw [hr, mul_assoc (b t), mem_center_iff.mp (hz (c t).property) x,
      ← mul_assoc (b t), ← mul_assoc, he]

lemma lift_fixed (hp : p.Prime) (hu : Nat.card U = p) (hz : U ≤ center W)
    (hρ : ∀ g ∈ U, ρ g = 1) (a : U) (ha : a ≠ 1)
    (x : W) (hd : ∀ w ∈ U, w ∈ zpowers x → w = 1)
    (z : F) (hzp : z ^ p = 1) (hx : ρ x z = z) :
    ∃ f : cochains ρ a.val, f.val a.val = z ∧
      action (hz a.property) (hρ _ a.property) x f = f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,h1,hc,hcx⟩ := coord hz x hd
  have hg : ∀ y : U, y ∈ zpowers a := fun _ => mem_zpowers_of_prime_card hu ha
  have ho : orderOf a = p := orderOf_eq_prime (by rw [← hu]; exact pow_card_eq_one') ha
  have hdv : orderOf z ∣ orderOf a := ho.symm ▸ orderOf_dvd_of_pow_eq_one hzp
  let l : U →* F := monoidHomOfForallMemZpowers hg hdv
  have hla : l a = z := monoidHomOfForallMemZpowers_apply_gen hg hdv
  have hlx (v : U) : ρ x (l v) = l v := by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (hg v)
    rw [map_zpow, hla, map_zpow, hx]
  let f (t : W) := ρ t (l (c t))
  have ha' : f a.val = z := by
    have he := hc 1 a
    rw [one_mul, h1, one_mul] at he
    simp [f,he,hla,hρ _ a.property]
  have hfx : f x = 1 := by
    have he := hcx 1
    rw [one_mul, h1] at he
    simp [f, he]
  have hf : f ∈ cochains ρ a.val := by
    refine ⟨by simp [f,h1], fun t => ?_⟩
    rw [ha']
    simp [f, hc, map_mul, hρ _ a.property, hla]
  refine ⟨⟨f,hf⟩,ha',Subtype.ext ?_⟩
  funext t
  change f (t*x) / ρ t (f x) = f t
  rw [hfx, map_one, div_one]
  simp only [f, hcx, map_mul, MulAut.mul_apply, hlx]

def ev (ρ : W →* MulAut F) (u : W) : cochains ρ u →* F where
  toFun f := f.val u
  map_one' := rfl
  map_mul' := fun _ _ => rfl

lemma card_lower [Finite W] [Finite F] [U.Normal] (hp : p.Prime)
    (he : ∀ z : F, z ^ p = 1) (hu : Nat.card U = p) (hz : U ≤ center W)
    (hρ : ∀ g ∈ U, ρ g = 1) (a : U) (ha : a ≠ 1) :
    Nat.card ((W ⧸ U) → F) ≤ Nat.card (cochains ρ a.val) := by
  let e := ev ρ a.val
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨f,hf,_⟩ := lift_fixed hp hu hz hρ a ha 1
      (by intro w _ hw; simpa using hw) z (he z) (by simp)
    exact ⟨f,hf⟩
  let q := QuotientGroup.mk' U
  have hq : q a.val = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
  let j : ((W ⧸ U) → F) → F × e.ker := fun v =>
    (v 1, ⟨⟨fun t => v (q t) / v 1, by
      refine ⟨by simp, ?_⟩
      intro t
      simp [hq]⟩, by
      change v (q a.val) / v 1 = 1
      rw [hq, div_self']⟩)
  have hi : Function.Injective j := by
    intro v w h
    have h1 : v 1 = w 1 := congrArg Prod.fst h
    funext t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U t
    have hg : v (q g) / v 1 = w (q g) / w 1 :=
      congrArg (fun k : F × e.ker => k.2.val.val g) h
    rw [h1] at hg
    exact div_left_injective hg
  refine (Nat.card_le_card_of_injective _ hi).trans_eq ?_
  rw [Nat.card_prod, ← show Nat.card e.range = Nat.card F by
    rw [MonoidHom.range_eq_top.mpr hs, card_top], ← index_ker, index_mul_card]

lemma bound [Finite W] [Finite F] [U.Normal] (hp : p.Prime) (hW : IsPGroup p W)
    (he : ∀ z : F, z ^ p = 1) (hu : Nat.card U = p) (hz : U ≤ center W)
    (hρ : ∀ g ∈ U, ρ g = 1) (a : U) (ha : a ≠ 1) :
    let θ := action (hz a.property) (hρ _ a.property)
    Nat.card F ≤ Nat.card (fixed θ) ∧
    (Nat.card (fixed θ) ≤ Nat.card F →
      ∃ i : cochains ρ a.val →* ((W ⧸ U) → fixed θ), Function.Bijective i ∧
        ∀ f g t, i (θ g f) t = i f (t * QuotientGroup.mk' U g)) := by
  intro θ
  have : Fact p.Prime := ⟨hp⟩
  have hk (g : W) (hg : g ∈ U) : θ g = 1 := by
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hu ha
      (g' := (⟨g, hg⟩ : U)))
    have hn' : a.val ^ n = g := congrArg U.subtype hn
    rw [← hn', map_zpow, show θ a.val = 1 from action_kill _ _, one_zpow]
  have he' (f : cochains ρ a.val) : f ^ p = 1 := Subtype.ext (funext fun t => he (f.val t))
  obtain ⟨i,hi,heq⟩ := embed hp hW he' θ U hk
  have hlow := card_lower hp he hu hz hρ a ha
  have hupp := Nat.card_le_card_of_injective i hi
  have hc := hlow.trans hupp
  rw [Nat.card_fun, Nat.card_fun] at hc
  refine ⟨le_of_not_gt fun h => (Nat.pow_lt_pow_left h (Nat.card_pos (α := W ⧸ U)).ne').not_ge hc,
    fun h => ⟨i, (Nat.bijective_iff_injective_and_card i).mpr ⟨hi, le_antisymm hupp ?_⟩, heq⟩⟩
  refine le_trans ?_ hlow
  rw [Nat.card_fun, Nat.card_fun]
  exact Nat.pow_le_pow_left h _

lemma norm_functions {V A : Type} [Group V] [CommGroup A] [Finite V]
    (y : V) (hy : orderOf y = p) (v : V → A) (hv : ∀ t, v (t*y) = v t) :
    ∃ b : V → A, ∀ t, ∏ n ∈ Finset.range p, b (t * y ^ n) = v t := by
  classical
  let H := zpowers y
  let r (t : V) := (QuotientGroup.mk t : V ⧸ H).out
  refine ⟨fun t => if t = r t then v t else 1, fun t => ?_⟩
  have hr (n : ℕ) : r (t * y ^ n) = r t := congrArg Quotient.out
    (QuotientGroup.mk_mul_of_mem t (H.pow_mem (mem_zpowers y) n))
  have hv' (n : ℕ) : v (t * y ^ n) = v t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hv, ih]
  obtain ⟨w,hw⟩ := QuotientGroup.mk_out_eq_mul H t
  let j := (finEquivZPowers (isOfFinOrder_of_finite y)).symm w
  have hj : t * y ^ j.val = r t :=
    (congrArg (t * ·) (pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite y) w)).trans hw.symm
  rw [Finset.prod_eq_single_of_mem j.val (Finset.mem_range.mpr (hy ▸ j.isLt))]
  · dsimp only
    rw [hr, if_pos hj, hv']
  intro n hn hnj
  dsimp only
  rw [hr, if_neg]
  intro e
  exact hnj (pow_injOn_Iio_orderOf (show n < orderOf y by rw [hy]; exact Finset.mem_range.mp hn)
    j.isLt (mul_left_cancel (e.trans hj.symm)))

lemma norm_surj [Finite W] [Finite F] [U.Normal] (hp : p.Prime) (hW : IsPGroup p W)
    (he : ∀ z : F, z ^ p = 1) (hu : Nat.card U = p) (hz : U ≤ center W)
    (hρ : ∀ g ∈ U, ρ g = 1) (a : U) (ha : a ≠ 1)
    (hcard : Nat.card (fixed (action (hz a.property) (hρ _ a.property))) ≤ Nat.card F)
    (x : W) (hx : x ∉ U) (hxp : x ^ p = 1)
    (z : F) (hfix : ρ x z = z) :
    ∃ m : F, ∏ n ∈ Finset.range p, ρ (x ^ n) m = z := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' U
  have ho : orderOf (q x) = p := orderOf_eq_prime (by rw [← map_pow, hxp, map_one])
    (fun h => hx ((QuotientGroup.eq_one_iff _).mp h))
  have hd (w : W) (hw : w ∈ U) (hw' : w ∈ zpowers x) : w = 1 := by
    have hx1 : x ≠ 1 := fun h => hx (h ▸ U.one_mem)
    have hc : Nat.card (zpowers x) = p := (Nat.card_zpowers _).trans (orderOf_eq_prime hxp hx1)
    by_contra hn
    have e : x ∈ zpowers w := by
      obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hc
        (show (⟨w,hw'⟩ : zpowers x) ≠ 1 from fun h => hn (congrArg (zpowers x).subtype h))
        (g' := ⟨x,mem_zpowers x⟩))
      exact mem_zpowers_iff.mpr ⟨k,congrArg (zpowers x).subtype hk⟩
    exact hx (zpowers_le.mpr hw e)
  let θ := action (hz a.property) (hρ _ a.property)
  obtain ⟨i,hi,hi'⟩ := (bound hp hW he hu hz hρ a ha).2 hcard
  obtain ⟨f,hf,hf'⟩ := lift_fixed hp hu hz hρ a ha x hd z (he z) hfix
  obtain ⟨b,hb⟩ := norm_functions (q x) ho (i f)
    (fun t => (hi' f x t).symm.trans (by rw [hf']))
  obtain ⟨k, rfl⟩ := hi.2 b
  have hnorm : ∏ n ∈ Finset.range p, θ (x ^ n) k = f := by
    apply hi.1
    rw [map_prod]
    funext t
    rw [Finset.prod_apply]
    refine Eq.trans (Finset.prod_congr rfl fun n _ => ?_) (hb t)
    exact (hi' k (x ^ n) t).trans (by rw [map_pow])
  have h := congrArg (ev ρ a.val) hnorm
  rw [map_prod] at h
  refine ⟨k.val a.val, ?_⟩
  refine Eq.trans (Finset.prod_congr rfl fun n _ => (action_eval (hz a.property)
    (hρ _ a.property) (x ^ n) k).symm) (h.trans hf)

end Cyc

lemma cocycle_count [J.Normal] [Finite P] (hn : L.Normal) (hj : L ≤ J)
    {Z : Type} (c : Z → (P ⧸ J) → L) (hi : Function.Injective c)
    (h1 : ∀ z, c z 1 = 1)
    (hm : ∀ z x y, (c z (QuotientGroup.mk' J (x*y)) : P) =
      c z (QuotientGroup.mk' J x) * MulAut.conj x (c z (QuotientGroup.mk' J y))) :
    Nat.card Z ≤ Nat.card ↥(fixes J ⊓ onCosets L) := by
  let q := QuotientGroup.mk' J
  let f (z : Z) : P →* P :=
    { toFun := fun x => c z (q x) * x
      map_one' := by simp [h1]
      map_mul' := by
        intro x y
        rw [show (c z (q (x*y)) : P) = c z (q x) * MulAut.conj x (c z (q y)) from hm z x y,
          MulAut.conj_apply]
        simp only [mul_assoc, inv_mul_cancel_left] }
  have hf (z : Z) (x : P) (hx : x ∈ J) : f z x = x := by
    change (c z (q x) : P) * x = x
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, h1, coe_one, one_mul]
  have hfi (z : Z) : Function.Injective (f z) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have h : x ∈ J := (J.mul_mem_cancel_left (hj (c z (q x)).property)).mp
      (show f z x ∈ J from hx ▸ J.one_mem)
    exact (hf z x h).symm.trans hx
  let a (z : Z) : MulAut P :=
    MulEquiv.ofBijective (f z) ⟨hfi z, Finite.surjective_of_injective (hfi z)⟩
  have hc (z : Z) : a z ∈ fixes J ⊓ onCosets L := by
    refine ⟨hf z, fun x => ?_⟩
    change x⁻¹ * ((c z (q x) : P) * x) ∈ L
    rw [← mul_assoc]
    simpa only [inv_inv] using hn.conj_mem _ (c z (q x)).property x⁻¹
  apply Nat.card_le_card_of_injective (fun z => (⟨a z, hc z⟩ : ↥(fixes J ⊓ onCosets L)))
  intro z w e
  have h : a z = a w := congrArg Subtype.val e
  apply hi
  funext t
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J t
  exact Subtype.ext (mul_right_cancel (show (c z (q x) : P) * x = c w (q x) * x
    from DFunLike.congr_fun h x))

/-- Apply the cochain bound to W = P/J acting on L by conjugation. In the
equality case, translate the norm by x^p to prescribe the power of a lift. -/
lemma central_extension [Finite P] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hl : IsElemAb p L) (hn : L.Normal) (hj : L ≤ J)
    (U : Subgroup (P ⧸ J)) (hu : Nat.card U = p) (hz : U ≤ center (P ⧸ J))
    (ht : U.comap (QuotientGroup.mk' J) ≤ centralizer (L : Set P)) :
    Nat.card L ≤ Nat.card ↥(fixes J ⊓ onCosets L) ∧
      (Nat.card ↥(fixes J ⊓ onCosets L) = Nat.card L →
        ∀ x : P, QuotientGroup.mk' J x ∉ U → x ^ p ∈ L → NormOnto p L x) := by
  let _ : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun x y => Subtype.ext (hl.1 _ x.property _ y.property) }
  have : U.Normal := by
    constructor
    intro a ha g
    rw [mem_center_iff.mp (hz ha) g, mul_inv_cancel_right]
    exact ha
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨a,ha⟩ := exists_ne (1 : U)
  let q := QuotientGroup.mk' J
  have ht' (g : P) (hg : q g ∈ U) : (MulAut.conjNormal g : MulAut L) = 1 := by
    exact MulEquiv.ext fun m => Subtype.ext
      (mul_inv_eq_iff_eq_mul.mpr (ht hg _ m.property).symm)
  let ρ : (P ⧸ J) →* MulAut L := QuotientGroup.lift J MulAut.conjNormal
    (fun g hg => ht' g ((QuotientGroup.le_comap_mk' J U) hg))
  have hρ (g : P ⧸ J) (hg : g ∈ U) : ρ g = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J g
    exact ht' x hg
  have he (z : L) : z ^ p = 1 := Subtype.ext (hl.2 _ z.property)
  let θ := Cyc.action (hz a.property) (hρ _ a.property)
  have hcount : Nat.card (Cyc.fixed θ) ≤ Nat.card ↥(fixes J ⊓ onCosets L) := by
    refine cocycle_count hn hj (fun f : Cyc.fixed θ => f.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun f => f.val.property.1) ?_
    intro f x y
    have hf : f.val.val (q x * q y) / ρ (q x) (f.val.val (q y)) = f.val.val (q x) :=
      congrFun (congrArg (Cyc.cochains ρ a.val).subtype (f.property (q y))) (q x)
    rw [map_mul]
    exact congrArg L.subtype (div_eq_iff_eq_mul.mp hf)
  refine ⟨(Cyc.bound hp (hP.to_quotient J) he hu hz hρ a ha).1.trans hcount, ?_⟩
  intro hc x hx hxp z hzL hzx
  let v : L := ⟨(x^p)⁻¹ * z, L.mul_mem (L.inv_mem hxp) hzL⟩
  have hv : ρ (q x)⁻¹ v = v := by
    have hh : ρ (q x) v = v := by
      apply Subtype.ext
      change x * ((x^p)⁻¹ * z) * x⁻¹ = (x^p)⁻¹ * z
      exact mul_inv_eq_iff_eq_mul.mpr
        (((Commute.refl x).pow_right p).inv_right.mul_right hzx).eq
    rw [map_inv, ← show ρ (q x) v = v from hh, MulAut.inv_apply_self, hh]
  have hxq : (q x)⁻¹ ^ p = 1 := by
    rw [inv_pow, ← map_pow, show q (x^p) = 1 from (QuotientGroup.eq_one_iff _).mpr (hj hxp),
      inv_one]
  obtain ⟨m,hm⟩ := Cyc.norm_surj hp (hP.to_quotient J) he hu hz hρ a ha (hcount.trans hc.le)
    (q x)⁻¹ (fun h => hx (U.inv_mem_iff.mp h)) hxq v hv
  have product (k : ℕ) : (x * m.val)^k =
      x^k * ((∏ i ∈ Finset.range k, ρ ((q x)⁻¹ ^ i) m : L) : P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hconj : (ρ ((q x)⁻¹ ^ k) m : P) = (x^k)⁻¹ * m.val * x^k := by
        rw [← map_inv, ← map_pow, inv_pow]
        change (x^k)⁻¹ * m.val * ((x^k)⁻¹)⁻¹ = _
        rw [inv_inv]
      rw [pow_succ' (x*m.val), ih, pow_succ' x, Finset.prod_range_succ, mul_comm
        (∏ i ∈ Finset.range k, ρ ((q x)⁻¹ ^ i) m), coe_mul, hconj]
      simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨m.val,m.property,?_⟩
  rw [product, hm]
  exact mul_inv_cancel_left (x^p) z

lemma rank_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {N : Subgroup P}
    (he : IsElemAb p N) : Nat.card N ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
    refine ⟨Nat.log p (Nat.card P), ?_⟩
    rintro k ⟨H, _, hk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
  obtain ⟨k, hk⟩ := (hP.to_subgroup N).exists_card_eq
  have hle : k ≤ eaRank p P := le_csSup hb ⟨N, he, hk⟩
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le hle

lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hM : IsMaximum p M)
    {x : P} (hx : x ^ p = 1) (hc : x ∈ centralizer (M : Set P)) : x ∈ M := by
  have hcomm (a : P) (ha : a ∈ M) (b : P) (hb : b ∈ zpowers x) : Commute a b := by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hb
    exact (show Commute a x from mem_centralizer_iff.mp hc a ha).zpow_right n
  let N : Subgroup P :=
    { carrier := {y | ∃ a ∈ M, ∃ b ∈ zpowers x, a * b = y}
      one_mem' := ⟨1, M.one_mem, 1, one_mem _, one_mul _⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hcc, d, hd, rfl⟩
        refine ⟨_, M.mul_mem ha hcc, _, (zpowers x).mul_mem hb hd, ?_⟩
        rw [mul_assoc, ← mul_assoc c, (hcomm c hcc b hb).eq, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨_, M.inv_mem ha, _, (zpowers x).inv_mem hb, by
          rw [← mul_inv_rev, (hcomm a ha b hb).eq]⟩ }
  have he : IsElemAb p N := by
    constructor
    · intro y hy z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨c, hcc, d, hd, rfl⟩ := hz
      have hbd : Commute b d := by
        obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hb
        obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hd
        exact zpow_mul_comm x i j
      exact ((show Commute a c from hM.1.1 a ha c hcc).mul_right
        (hcomm a ha d hd)).mul_left ((hcomm c hcc b hb).symm.mul_right hbd)
    · intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      rw [(hcomm a ha b hb).mul_pow, hM.1.2 a ha, one_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_of_mem_zpowers hb).trans (orderOf_dvd_of_pow_eq_one hx))
  have hMN : M ≤ N := fun a ha => ⟨a, ha, 1, one_mem _, mul_one _⟩
  have heq : M = N := eq_of_le_of_card_ge hMN (by rw [hM.2]; exact rank_bound hp hP he)
  exact heq.ge (show x ∈ N from ⟨1, M.one_mem, x, mem_zpowers x, one_mul _⟩)

lemma shift_elem (hM : IsElemAb p M) : IsElemAb p (shifts M) := by
  have act (a : MulAut P) (ha : a ∈ shifts M) (x : P) (m : P) (hm : m ∈ M) :
      a (x * m) = a x * m := by rw [map_mul, ha.1 m hm]
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    have h (d e : MulAut P) (hd : d ∈ shifts M) (he : e ∈ shifts M) :
        (d * e) x = x * ((x⁻¹ * d x) * (x⁻¹ * e x)) := by
      rw [← mul_assoc, mul_inv_cancel_left, ← act d hd x _ (he.2 x), mul_inv_cancel_left]
      rfl
    rw [h a b ha hb, h b a hb ha, hM.1 _ (ha.2 x) _ (hb.2 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have iter (n : ℕ) : (a ^ n) x = x * (x⁻¹ * a x) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, act a ha x _ (M.pow_mem (ha.2 x) n),
          pow_succ', ← mul_assoc, mul_inv_cancel_left]
    rw [iter, hM.2 _ (ha.2 x), mul_one, MulAut.one_apply]

lemma comap_card [Finite P] (M : Subgroup P) [M.Normal] (H : Subgroup (P ⧸ M)) :
    Nat.card (H.comap (QuotientGroup.mk' M)) = Nat.card H * Nat.card M := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < H.index from Nat.card_pos (α := (P ⧸ M) ⧸ H))
  rw [← mul_assoc, H.index_mul_card, ← M.card_eq_card_quotient_mul_card_subgroup,
    ← H.index_comap_of_surjective (QuotientGroup.mk'_surjective M), index_mul_card]

lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal] (hne : C ≠ ⊥) :
    ∃ U : Subgroup P, U ≤ C ∧ Nat.card U = p ∧ U ≤ center P := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := (hP.to_subgroup C).card_eq_or_dvd.resolve_left
    (fun h => hne (eq_bot_of_card_eq C h))
  obtain ⟨z, hz, hne'⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point C
      hd (a := 1) (fun g => smul_one g)
  have hz1 : z.val ≠ 1 := fun he => hne' (Subtype.ext he.symm)
  have hzc : z.val ∈ center P := by
    change z.val ∈ (center P : Set P)
    rw [← ConjAct.fixedPoints_eq_center]
    exact fun g => congrArg Subtype.val (hz g)
  let n := orderOf z.val / p
  have ho : orderOf (z.val ^ n) = p :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne' (hP.dvd_orderOf hz1)
  exact ⟨zpowers (z.val ^ n), zpowers_le.mpr (C.pow_mem z.property n),
    (Nat.card_zpowers _).trans ho, zpowers_le.mpr ((center P).pow_mem hzc n)⟩

lemma big_line [Finite P] [M.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hC : M < centralizer (M : Set P)) :
    ∃ U : Subgroup (P ⧸ M), Nat.card U = p ∧ U ≤ center (P ⧸ M) ∧
      U.comap (QuotientGroup.mk' M) ≤ centralizer (M : Set P) := by
  let C := centralizer (M : Set P)
  let q := QuotientGroup.mk' M
  have he : (C.map q).comap q = C := (QuotientGroup.comap_map_mk' M C).trans
    (sup_eq_right.mpr hC.le)
  have hne : C.map q ≠ ⊥ := by
    intro h
    apply hC.not_ge
    intro x hx
    have hxq : q x ∈ C.map q := ⟨x, hx, rfl⟩
    rw [h] at hxq
    exact (QuotientGroup.eq_one_iff x).mp (mem_bot.mp hxq)
  obtain ⟨U, hUC, hu, hz⟩ := central_line hp (hP.to_quotient M) hne
  exact ⟨U, hu, hz, (comap_mono hUC).trans he.le⟩

lemma shift_card [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    Nat.card (shifts M) = Nat.card M := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hz, ht⟩ := big_line hp hE.1 hC
  refine le_antisymm ?_ ((central_extension hp hE.1 hM.1.1 hM.2 le_rfl U hu hz ht).1)
  rw [hM.1.2, ← hE.2.2.2]
  exact rank_bound hp hE.2.1 (shift_elem hM.1.1)

lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]

lemma inner_cosets [M.Normal] (x : P) :
    MulAut.conj x ∈ onCosets M ↔ QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have aux (y : P) : y⁻¹ * MulAut.conj x y ∈ M ↔ q y * q x = q x * q y := by
    rw [← QuotientGroup.eq_one_iff]
    change q (y⁻¹ * MulAut.conj x y) = 1 ↔ _
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul, eq_comm]
  constructor
  · intro h
    apply mem_center_iff.mpr
    intro w
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M w
    exact (aux y).mp (h y)
  · exact fun h y => (aux y).mpr (mem_center_iff.mp h (q y))

lemma central_of_conj_one {x : P} (hx : MulAut.conj x = 1) : x ∈ center P :=
  mem_center_iff.mpr fun y => (mul_inv_eq_iff_eq_mul.mp
    (show x * y * x⁻¹ = y from DFunLike.congr_fun hx y)).symm

/-- `Hom(P/M, Z(P))` (as central endomorphisms killing `M`) commuting with `β` (Lp5b §7). -/
def FixHom (M : Subgroup P) (β : MulAut P) : Set (P →* P) :=
  {f | (∀ g, f g ∈ center P) ∧ (∀ m ∈ M, f m = 1) ∧ ∀ g, β (f g) = f (β g)}

/-- The shift `g ↦ g · f(g)` by a central endomorphism with `f ∘ f = 1`. -/
def shearAut (f : P →* P) (h : ∀ x, f x ∈ center P) (hk : ∀ x, f (f x) = 1) : MulAut P where
  toFun x := x * f x
  invFun x := x / f x
  left_inv := by intro x; simp [hk]
  right_inv := by intro x; simp [hk]
  map_mul' := by
    intro x y
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y, mul_assoc]

theorem elemAb_map' {Q : Type} [Group Q] (e : P ≃* Q) {H : Subgroup P} (h : IsElemAb p H) :
    IsElemAb p (H.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]

/-- A unique normal maximum is characteristic. -/
theorem char_of_unique {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (α : MulAut P) (x : P) :
    α x ∈ M ↔ x ∈ M := by
  have hB : IsNormalMax p (M.map α.toMonoidHom) := by
    refine ⟨⟨elemAb_map' α hM.1.1, ?_⟩, hM.2.map _ α.surjective⟩
    rw [Subgroup.card_map_of_injective α.injective]
    exact hM.1.2
  have he := hu _ hB
  constructor
  · intro h
    rw [← he] at h
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp h
    have : y = x := α.injective (by simpa using hxy)
    exact this ▸ hy
  · intro h
    rw [← he]
    exact Subgroup.mem_map.mpr ⟨x, h, rfl⟩

theorem shifts_normal {M : Subgroup P} (hch : ∀ (α : MulAut P) (x : P), α x ∈ M ↔ x ∈ M) :
    (shifts M).Normal := by
  constructor
  rintro a ⟨ha1, ha2⟩ b
  refine ⟨fun m hm => ?_, fun g => ?_⟩
  · have hm' : b⁻¹ m ∈ M := (hch b (b⁻¹ m)).mp (by simpa using hm)
    show b (a (b⁻¹ m)) = m
    rw [ha1 _ hm', MulAut.apply_inv_self]
  · have h2 := (hch b _).mpr (ha2 (b⁻¹ g))
    simpa [MulAut.mul_apply, map_mul, map_inv] using h2


theorem card_range_mul_ker {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv.symm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- Order count for `E = I_P ⊔ D` with `D ⊴ Aut P`:
`|Aut P : E| · |P| · |D| = |Aut P| · |{x | c_x ∈ D}|` (the map `P → Aut P / D`). -/
theorem index_count (D : Subgroup (MulAut P)) [D.Normal] :
    ((MulAut.conj : P →* MulAut P).range ⊔ D).index * Nat.card P * Nat.card D =
      Nat.card (MulAut P) * Nat.card (D.comap (MulAut.conj : P →* MulAut P)) := by
  set ψ := (QuotientGroup.mk' D).comp (MulAut.conj : P →* MulAut P) with hψ
  have h1 : (MulAut.conj : P →* MulAut P).range ⊔ D = ψ.range.comap (QuotientGroup.mk' D) := by
    rw [hψ, MonoidHom.range_comp, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have h2 : ((MulAut.conj : P →* MulAut P).range ⊔ D).index = ψ.range.index := by
    rw [h1, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
  have h3 : D.comap (MulAut.conj : P →* MulAut P) = ψ.ker := by
    rw [hψ, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have h4 := card_range_mul_ker ψ
  have h5 := ψ.range.card_mul_index
  have h6 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  rw [h2, h3, ← h4, h6, ← h5]
  ring

/-- Elements of `I_P ⊔ D_M` act trivially on `Hom(P/M, Z(P))`. -/
theorem equiv_of_mem_sup {M : Subgroup P} (hZM : center P ≤ M) (f : P →* P)
    (hf1 : ∀ g, f g ∈ center P) (hf2 : ∀ m ∈ M, f m = 1) {γ : MulAut P}
    (hγ : γ ∈ (MulAut.conj : P →* MulAut P).range ⊔ shifts M) (g : P) : γ (f g) = f (γ g) := by
  let St : Subgroup (MulAut P) :=
    { carrier := {γ | ∀ g, γ (f g) = f (γ g)}
      mul_mem' := by
        intro a b ha hb g
        simp only [Set.mem_setOf_eq, MulAut.mul_apply] at *
        rw [hb g, ha (b g)]
      one_mem' := by intro g; rfl
      inv_mem' := by
        intro a ha g
        simp only [Set.mem_setOf_eq] at *
        have := ha (a⁻¹ g)
        rw [MulAut.apply_inv_self] at this
        rw [← this, MulAut.inv_apply_self] }
  have h1 : (MulAut.conj : P →* MulAut P).range ≤ St := by
    rintro _ ⟨x, rfl⟩ g
    show x * f g * x⁻¹ = f (x * g * x⁻¹)
    have hc1 := mem_center_iff.mp (hf1 g) x
    have hc2 := mem_center_iff.mp (hf1 g) (f x)
    rw [map_mul, map_mul, map_inv, hc1, mul_inv_cancel_right, hc2, mul_inv_cancel_right]
  have h2 : shifts M ≤ St := by
    rintro d ⟨hd1, hd2⟩ g
    have e1 : d (f g) = f g := hd1 _ (hZM (hf1 g))
    have e2 : f (d g) = f g := by
      have : d g = g * (g⁻¹ * d g) := by group
      rw [this, map_mul, hf2 _ (hd2 g), mul_one]
    show d (f g) = f (d g)
    rw [e1, e2]
  have := (sup_le h1 h2) hγ
  exact this g

/-- A lift in the inner kernel has central p-th power. Outside the central line,
the cyclic norm would therefore give a lift of order p centralizing M, impossible. -/
lemma J_card [Finite P] (hp : p.Prime) (hE : Edge p P) (hz : ZElem p P)
    {M : Subgroup P} (hM : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    Nat.card ((shifts M).comap (MulAut.conj : P →* MulAut P)) = p * Nat.card M := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hU, ht⟩ := big_line hp hE.1 hc
  have hk : (shifts M).comap (MulAut.conj : P →* MulAut P) = U.comap (QuotientGroup.mk' M) := by
    ext x
    constructor
    · intro hx
      have ha : MulAut.conj x ∈ shifts M := hx
      have hxc := (inner_fixes x).mp ha.1
      have hxp : x ^ p ∈ center P := central_of_conj_one (by
        rw [map_pow]; exact (shift_elem hM.1.1).2 _ ha)
      have hxm := max_contains hp hE.1 hM.1 (hz _ hxp)
        (mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hxp y)
      by_contra hout
      have hn := (central_extension hp hE.1 hM.1.1 hM.2 le_rfl U hu hU ht).2
        (shift_card hp hE hM hc) x hout hxm
      obtain ⟨m,hm,he⟩ := hn 1 M.one_mem (Commute.one_right x)
      have hxm' := max_contains hp hE.1 hM.1 he (mul_mem hxc (hc.le hm))
      exact hout (QuotientGroup.le_comap_mk' M U ((M.mul_mem_cancel_right hm).mp hxm'))
    · intro hx
      exact ⟨(inner_fixes x).mpr (ht hx), (inner_cosets x).mpr (hU hx)⟩
  rw [hk, comap_card, hu]

/-- **[D11] Classical.** A subgroup of index `p` in a finite `p`-group is normal with cyclic
quotient: some `β` generates `X` modulo `E`, and `β^p ∈ E`. Difficulty: easy. -/
theorem index_p_gen {X : Type} [Group X] [Finite X] (hp : p.Prime) (hX : IsPGroup p X)
    (E : Subgroup X) (hE : E.index = p) :
    ∃ β : X, β ^ p ∈ E ∧ ∀ α : X, ∃ k : ℕ, (β ^ k)⁻¹ * α ∈ E := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hX
  have hdvd : p ∣ Nat.card X := by rw [← hE]; exact E.index_dvd_card
  have hmin : (Nat.card X).minFac = p := by
    have h1 : Nat.card X ≠ 1 := by
      intro h
      rw [h] at hdvd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
    have hmp := Nat.minFac_prime h1
    have : (Nat.card X).minFac ∣ p := by
      have h2 : (Nat.card X).minFac ∣ p ^ n := by rw [← hn]; exact Nat.minFac_dvd _
      exact hmp.dvd_of_dvd_pow h2
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp this
  haveI hEn : E.Normal := Subgroup.normal_of_index_eq_minFac_card (hE.trans hmin.symm)
  have hcardQ : Nat.card (X ⧸ E) = p := hE
  haveI : IsCyclic (X ⧸ E) := isCyclic_of_prime_card hcardQ
  obtain ⟨q, hq⟩ := IsCyclic.exists_monoid_generator (α := X ⧸ E)
  obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨β, ?_, fun α => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcardQ, pow_card_eq_one']
  · obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hq (α : X ⧸ E))
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow, hk]

/-- **[D12] Lp5b §6 "`W` cannot be cyclic".** If `M ⊴ P` with `Z(P) ≤ M < C_P(M)` in a finite
`p`-group, then `P/M` is not cyclic (a lift of the order-`p` subgroup of `C_P(M)/M`, chosen as a
power of a lift of a generator, would be central). Difficulty: easy-medium. -/
theorem W_noncyclic [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P} (hMn : M.Normal)
    (hZM : center P ≤ M) (hc : M < centralizer (M : Set P)) : ¬ IsCyclic (P ⧸ M) := by
  intro hcyc
  obtain ⟨c, hcC, hcM⟩ := SetLike.exists_of_lt hc
  obtain ⟨q, hq⟩ := IsCyclic.exists_monoid_generator (α := P ⧸ M)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hdec : ∀ x : P, ∃ j : ℕ, (g ^ j)⁻¹ * x ∈ M := fun x => by
    obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp (hq (x : P ⧸ M))
    exact ⟨j, by rw [← QuotientGroup.eq, QuotientGroup.mk_pow, hj]⟩
  obtain ⟨j, hj⟩ := hdec c
  have hgC : g ^ j ∈ centralizer (M : Set P) := by
    have := mul_mem hcC (hc.le (inv_mem hj))
    convert this using 1
    group
  have hgM : g ^ j ∉ M := fun h => hcM (by
    have := mul_mem h hj
    convert this using 1
    group)
  apply hgM
  apply hZM
  rw [mem_center_iff]
  intro x
  obtain ⟨i, hi⟩ := hdec x
  have h1 : Commute (g ^ i) (g ^ j) := Commute.pow_pow_self g i j
  have h2 : ((g ^ i)⁻¹ * x) * g ^ j = g ^ j * ((g ^ i)⁻¹ * x) := mem_centralizer_iff.mp hgC _ hi
  calc x * g ^ j = g ^ i * (((g ^ i)⁻¹ * x) * g ^ j) := by group
    _ = g ^ i * (g ^ j * ((g ^ i)⁻¹ * x)) := by rw [h2]
    _ = (g ^ i * g ^ j) * ((g ^ i)⁻¹ * x) := by group
    _ = (g ^ j * g ^ i) * ((g ^ i)⁻¹ * x) := by rw [h1.eq]
    _ = g ^ j * x := by group

/-- A two-dimensional piece suffices. If the action is nontrivial, a fixed
vector in the image of the difference operator supplies a chain of length two. -/
lemma plane {E : Type} [CommGroup E] [Finite E] [Fact p.Prime]
    (he : ∀ z : E, z ^ p = 1) (hne : ¬ IsCyclic E)
    (T : MulAut E) {n : ℕ} (ht : T ^ (p ^ n) = 1) :
    ∃ u v : E, u ≠ 1 ∧ T u = u ∧ v ∉ zpowers u ∧ (T v = v ∨ T v = v * u) := by
  by_cases hid : ∀ x, T x = x
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp fun h =>
      hne isCyclic_of_subsingleton
    obtain ⟨u, hu⟩ := exists_ne (1 : E)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ zpowers u := by
      by_contra! hall
      exact hne ⟨u, hall⟩
    exact ⟨u, v, hu, hid u, hv, Or.inl (hid v)⟩
  push Not at hid
  obtain ⟨a, ha⟩ := hid
  let d := T.toMonoidHom / MonoidHom.id E
  have hd (x : E) : d x = T x / x := rfl
  have hne' : d.range ≠ ⊥ := by
    intro h
    have hx : d a ∈ d.range := ⟨a,rfl⟩
    rw [h, mem_bot, hd, div_eq_one] at hx
    exact ha hx
  let f : d.range → d.range := fun x => ⟨T x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨T y, by rw [← hy, hd, hd, map_div]⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (T.injective (congrArg Subtype.val h))
  let σ := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  have hσ : σ ^ (p ^ n) = 1 := by
    have aux (k : ℕ) (x : d.range) : ((σ ^ k) x).val = (T ^ k) x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ' T, Equiv.Perm.mul_apply, MulAut.mul_apply]
        exact congrArg T ih
    exact Equiv.ext fun x => Subtype.ext ((aux _ x).trans (by rw [ht]; rfl))
  let _ := Fintype.ofFinite d.range
  have hE : IsPGroup p E := fun x => ⟨1, by rw [pow_one, he]⟩
  have hcard := (hE.to_subgroup d.range).card_eq_or_dvd.resolve_left
    (fun h => hne' (eq_bot_of_card_eq _ h))
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨u,hu,hu1⟩ := Equiv.Perm.exists_fixed_point_of_prime' hcard hσ
    (a := 1) (Subtype.ext (map_one T))
  have hfix : T u.val = u.val := congrArg Subtype.val hu
  obtain ⟨v,hv⟩ := u.property
  rw [hd, div_eq_iff_eq_mul, mul_comm] at hv
  refine ⟨u.val, v, fun h => hu1 (Subtype.ext h), hfix, ?_, Or.inr hv⟩
  intro h
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp h
  have hv' : T v = v := by rw [← hi, map_zpow, hfix]
  exact hu1 (Subtype.ext (mul_left_cancel (hv.symm.trans (hv'.trans (mul_one _).symm))))

abbrev Line (p : ℕ) := Multiplicative (ZMod p)

def vanishing (M : Subgroup P) (E : Type) [CommGroup E] : Subgroup (P →* E) where
  carrier := {f | ∀ m ∈ M, f m = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by intro f g hf hg x hx; rw [MonoidHom.mul_apply, hf x hx, hg x hx, one_mul]
  inv_mem' := by intro f hf x hx; rw [MonoidHom.inv_apply, hf x hx, inv_one]

theorem mr_coatom_hom [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsCoatom M) {Z : Type} [Group Z] (hZ : Nat.card Z = p) :
    ∃ f : P →* Z, ∀ x, f x = 1 ↔ x ∈ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hN : M.Normal := (Group.normalizerCondition_of_isNilpotent).normal_of_coatom M hM
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  have hnt : Nontrivial (P ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h)
  obtain ⟨n, hn, hc⟩ := hQ.nontrivial_iff_card.mp hnt
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let H := (zpowers g).comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun he => ?_)
    · change (QuotientGroup.mk' M x) ∈ zpowers g
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
      have hxH : x ∈ H := by
        change (QuotientGroup.mk' M x) ∈ zpowers g
        rw [QuotientGroup.mk'_apply, hx]
        exact mem_zpowers g
      rw [← he] at hxH
      have h1 : g = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxH
      rw [h1, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
  have hHtop : H = ⊤ := hM.2 H hMH
  have hall : ∀ q : P ⧸ M, q ∈ zpowers g := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : x ∈ H := hHtop ▸ mem_top x
    exact hx
  have hcard : Nat.card (P ⧸ M) = p := (orderOf_eq_card_of_forall_mem_zpowers hall).symm.trans hg
  let e := mulEquivOfPrimeCardEq hcard hZ
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun x => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x

theorem mr_center_map (α : MulAut P) {z : P} (hz : z ∈ center P) : α z ∈ center P := by
  rw [mem_center_iff] at hz ⊢
  intro g
  have : g = α (α.symm g) := (MulEquiv.apply_symm_apply α g).symm
  rw [this, ← map_mul, ← map_mul, hz]

lemma character_onto [Fact p.Prime] {G : Type} [Group G] {f : G →* Line p}
    (h : f ≠ 1) : Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 1 := by
    by_contra! hh
    exact h (MonoidHom.ext hh)
  intro y
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (show Nat.card (Line p) = p from Nat.card_zmod _) hx (g' := y))
  exact ⟨x ^ m, by rw [map_zpow, hm]⟩

lemma dual_noncyclic [Finite P] [Fact p.Prime] (hP : IsPGroup p P)
    (M : Subgroup P) [M.Normal] (hn : ¬ IsCyclic (P ⧸ M)) :
    ¬ IsCyclic (vanishing M (Line p)) := by
  intro hcy
  obtain ⟨f, hf⟩ := IsCyclic.exists_generator (α := vanishing M (Line p))
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  have hx : ∃ x : P, ∀ y : P, f.val y ∈ zpowers (f.val x) := by
    by_cases h : ∀ x, f.val x = 1
    · exact ⟨1, fun y => (h y).symm ▸ one_mem _⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    exact ⟨x, fun _ => mem_zpowers_of_prime_card hc hx⟩
  obtain ⟨x,hx⟩ := hx
  let q := QuotientGroup.mk' M
  have hn' : zpowers (q x) ≠ ⊤ := fun h =>
    hn ⟨q x, fun y => (h ▸ mem_top y : y ∈ zpowers (q x))⟩
  obtain ⟨K,hK,hxK⟩ := (eq_top_or_exists_le_coatom (zpowers (q x))).resolve_left hn'
  obtain ⟨g,hg⟩ := mr_coatom_hom (hP.to_quotient M) hK hc
  let v : vanishing M (Line p) := ⟨g.comp q, fun m hm => by
    change g (QuotientGroup.mk m) = 1
    rw [(QuotientGroup.eq_one_iff m).mpr hm, map_one]⟩
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (hf v)
  have hv (y : P) : f.val y ^ i = g (q y) :=
    congrArg (fun h : vanishing M (Line p) => h.val y) hi
  have hx1 := (hv x).trans ((hg _).mpr (hxK (mem_zpowers _)))
  apply hK.1
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M w
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (hx y)
  apply (hg _).mp
  change g (q y) = 1
  rw [← hv, ← hj, ← zpow_mul, mul_comm, zpow_mul, hx1, one_zpow]

local instance centerComm (P : Type) [Group P] : CommGroup (center P) :=
  { (inferInstance : Group (center P)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x.val) }

def onCenter (β : MulAut P) : MulAut (center P) where
  toFun x := ⟨β x, mr_center_map β x.property⟩
  invFun x := ⟨β.symm x, mr_center_map β.symm x.property⟩
  left_inv x := Subtype.ext (β.symm_apply_apply x)
  right_inv x := Subtype.ext (β.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul β x.val y.val)

def onDual (M : Subgroup P) (β : MulAut P) (hb : ∀ x, β x ∈ M ↔ x ∈ M) (p : ℕ) :
    MulAut (vanishing M (Line p)) where
  toFun f := ⟨f.val.comp β.toMonoidHom, fun x hx => f.property _ ((hb x).mpr hx)⟩
  invFun f := ⟨f.val.comp β.symm.toMonoidHom,
    fun x hx => f.property _ ((hb _).mp (by simpa using hx))⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (β.apply_symm_apply x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (β.symm_apply_apply x))
  map_mul' _ _ := rfl

def maps (M : Subgroup P) (β : MulAut P) : Subgroup (P →* center P) where
  carrier := {f | (∀ m ∈ M, f m = 1) ∧ ∀ x, onCenter β (f x) = f (β x)}
  one_mem' := ⟨fun _ _ => rfl, fun _ => map_one _⟩
  mul_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun x hx => by rw [MonoidHom.mul_apply,hf _ hx,hg _ hx,one_mul],
      fun x => by rw [MonoidHom.mul_apply,map_mul,hf',hg',MonoidHom.mul_apply]⟩
  inv_mem' := by
    rintro f ⟨hf,hf'⟩
    exact ⟨fun x hx => by rw [MonoidHom.inv_apply,hf _ hx,inv_one],
      fun x => by rw [MonoidHom.inv_apply,map_inv,hf',MonoidHom.inv_apply]⟩

section Tensors
variable [Fact p.Prime]

def scalar (hz : ZElem p P) (z : center P) : Line p →* center P where
  toFun i := z ^ i.toAdd.val
  map_one' := by change z ^ (0 : ZMod p).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' i j := by
    change z ^ (i.toAdd + j.toAdd).val = z ^ i.toAdd.val * z ^ j.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) (Subtype.ext (hz z z.property))

lemma scalar_unit (hz : ZElem p P) (z : center P) :
    scalar hz z (Multiplicative.ofAdd 1) = z := by
  change z ^ (1 : ZMod p).val = z
  rw [ZMod.val_one, pow_one]

lemma scalar_inj (hz : ZElem p P) {z : center P} (hn : z ≠ 1) :
    Function.Injective (scalar hz z) := by
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  by_contra h
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card
    (show Nat.card (Line p) = p from Nat.card_zmod _) h (g' := Multiplicative.ofAdd 1))
  apply hn
  calc
    z = scalar hz z (Multiplicative.ofAdd 1) := (scalar_unit hz z).symm
    _ = 1 := by rw [← hi, map_zpow, hy, one_zpow]

lemma scalar_act (hz : ZElem p P) (β : MulAut P) (z : center P) (i : Line p) :
    onCenter β (scalar hz z i) = scalar hz (onCenter β z) i :=
  map_pow _ _ _

lemma scalar_mul (hz : ZElem p P) (z w : center P) (i : Line p) :
    scalar hz (z*w) i = scalar hz z i * scalar hz w i :=
  mul_pow z w i.toAdd.val

lemma maps_large [Finite P] (hz : ZElem p P) {M : Subgroup P} {β : MulAut P}
    {a : P →* center P} (ha : a ∈ maps M β) (ha1 : a ≠ 1)
    {b : P →* center P} (hb : b ∈ maps M β) (hb' : b ∉ zpowers a) :
    p < Nat.card (maps M β) := by
  have : Finite (P →* center P) :=
    Finite.of_injective (fun f : P →* center P => (f : P → center P)) DFunLike.coe_injective
  have hap : a ^ p = 1 := MonoidHom.ext fun x => by
    rw [MonoidHom.pow_apply]
    exact Subtype.ext (hz _ (a x).property)
  by_contra! h
  have he := eq_of_le_of_card_ge (zpowers_le.mpr ha)
    (by rw [Nat.card_zpowers, orderOf_eq_prime hap ha1]; exact h)
  exact hb' (he.ge hb)

/-- The fixed rank-one tensor and one more independent fixed tensor. When both
planes have a nontrivial action, the two cross terms have identical differences. -/
lemma tensor_bound [Finite P] (hz : ZElem p P) {M : Subgroup P} (β : MulAut P)
    (hβM : ∀ x, β x ∈ M ↔ x ∈ M)
    (f g : vanishing M (Line p)) (hf : f ≠ 1) (hf' : onDual M β hβM p f = f)
    (hg : g ∉ zpowers f)
    (hg' : onDual M β hβM p g = g ∨ onDual M β hβM p g = g * f)
    (z w : center P) (hz1 : z ≠ 1) (hz' : onCenter β z = z)
    (hw : w ∉ zpowers z) (hw' : onCenter β w = w ∨ onCenter β w = w * z) :
    p < Nat.card (maps M β) := by
  have hfx (x : P) : f.val (β x) = f.val x :=
    congrArg (fun l : vanishing M (Line p) => l.val x) hf'
  obtain ⟨x,hx⟩ := character_onto (show f.val ≠ 1 from fun h => hf (Subtype.ext h))
    (Multiplicative.ofAdd 1)
  let a := (scalar hz z).comp f.val
  have ha : a ∈ maps M β := by
    refine ⟨fun m hm => ?_, fun y => ?_⟩
    · rw [MonoidHom.comp_apply, f.property _ hm, map_one]
    · rw [MonoidHom.comp_apply, scalar_act, hz', MonoidHom.comp_apply, hfx]
  have hax : a x = z := by rw [MonoidHom.comp_apply,hx,scalar_unit]
  have ha1 : a ≠ 1 := fun h => hz1 (hax.symm.trans (DFunLike.congr_fun h x))
  have notpow (b : P →* center P) (he : ∃ t ∈ zpowers z, b x = w * t) :
      b ∉ zpowers a := by
    obtain ⟨t,ht,he⟩ := he
    intro hb
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hb
    rw [← hi, MonoidHom.zpow_apply, hax] at he
    exact hw (((zpowers z).mul_mem_cancel_right ht).mp
      (he ▸ (zpowers z).zpow_mem (mem_zpowers _) i))
  rcases hg' with h | h
  · let b := (scalar hz z).comp g.val
    have hb : b ∈ maps M β := by
      refine ⟨fun m hm => ?_, fun y => ?_⟩
      · rw [MonoidHom.comp_apply, g.property _ hm, map_one]
      · have hgy : g.val (β y) = g.val y :=
          congrArg (fun l : vanishing M (Line p) => l.val y) h
        rw [MonoidHom.comp_apply, scalar_act, hz', MonoidHom.comp_apply, hgy]
    apply maps_large hz ha ha1 hb
    intro hb'
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hb'
    apply hg
    refine mem_zpowers_iff.mpr ⟨i, Subtype.ext (MonoidHom.ext fun y => ?_)⟩
    change (f.val ^ i) y = g.val y
    apply scalar_inj hz hz1
    rw [MonoidHom.zpow_apply, map_zpow]
    exact (MonoidHom.zpow_apply a i y).symm.trans (DFunLike.congr_fun hi y)
  rcases hw' with k | k
  · let b := (scalar hz w).comp f.val
    have hb : b ∈ maps M β := by
      refine ⟨fun m hm => ?_, fun y => ?_⟩
      · rw [MonoidHom.comp_apply, f.property _ hm, map_one]
      · rw [MonoidHom.comp_apply, scalar_act, k, MonoidHom.comp_apply, hfx]
    exact maps_large hz ha ha1 hb (notpow b ⟨1, one_mem _, by
      rw [MonoidHom.comp_apply,hx,scalar_unit,mul_one]⟩)
  let b := (scalar hz w).comp f.val * (scalar hz z).comp g.val
  have hb : b ∈ maps M β := by
    refine ⟨fun m hm => ?_, fun y => ?_⟩
    · simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, f.property _ hm,
        g.property _ hm, map_one, one_mul]
    · have hgy : g.val (β y) = g.val y * f.val y :=
        congrArg (fun l : vanishing M (Line p) => l.val y) h
      simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, scalar_act,
        k, hz', scalar_mul, hfx, hgy]
      ac_rfl
  apply maps_large hz ha ha1 hb
  refine notpow b ⟨scalar hz z (g.val x), (zpowers z).pow_mem (mem_zpowers _) (g.val x).toAdd.val, ?_⟩
  simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, hx, scalar_unit]

end Tensors

/-- Lp5b §7, in the only range needed: both factors have dimension at least two. -/
theorem jordan_count [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hz : ZElem p P) (hr : p < Nat.card (center P)) {M : Subgroup P} (hMn : M.Normal)
    (hW : ¬ IsCyclic (P ⧸ M)) (β : MulAut P) (hβM : ∀ x, β x ∈ M ↔ x ∈ M) :
    p < Nat.card (FixHom M β) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (P →* Line p) :=
    Finite.of_injective (fun f : P →* Line p => (f : P → Line p)) DFunLike.coe_injective
  have : Finite (P →* P) :=
    Finite.of_injective (fun f : P →* P => (f : P → P)) DFunLike.coe_injective
  obtain ⟨n,hn⟩ := hA β
  have hd : (onDual M β hβM p) ^ (p ^ n) = 1 := by
    have act (k : ℕ) (l : vanishing M (Line p)) (y : P) :
        ((onDual M β hβM p ^ k) l).val y = l.val ((β ^ k) y) := by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ β, MulAut.mul_apply, MulAut.mul_apply]
        exact ih (β y)
    exact MulEquiv.ext fun l => Subtype.ext (MonoidHom.ext fun y =>
      (act _ l y).trans (by rw [hn]; rfl))
  have hc : (onCenter β) ^ (p ^ n) = 1 := by
    have act (k : ℕ) (z : center P) : ((onCenter β ^ k) z).val = (β ^ k) z.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ' β, MulAut.mul_apply, MulAut.mul_apply]
        exact congrArg β ih
    exact MulEquiv.ext fun z => Subtype.ext ((act _ z).trans (by rw [hn]; rfl))
  have ed (l : vanishing M (Line p)) : l ^ p = 1 := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    change (l.val ^ p) y = 1
    rw [MonoidHom.pow_apply]
    have hc' : Nat.card (Line p) = p := Nat.card_zmod _
    simpa only [hc'] using (show l.val y ^ Nat.card (Line p) = 1 from pow_card_eq_one')
  have ez (z : center P) : z ^ p = 1 := Subtype.ext (hz z z.property)
  have hnz : ¬ IsCyclic (center P) := by
    intro h
    obtain ⟨z,hz'⟩ := IsCyclic.exists_generator (α := center P)
    exact hr.not_ge ((orderOf_eq_card_of_forall_mem_zpowers hz') ▸
      Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (ez z)))
  obtain ⟨f,g,hf,hf',hg,hg'⟩ := plane ed (dual_noncyclic hP M hW) _ hd
  obtain ⟨z,w,hz1,hz',hw,hw'⟩ := plane ez hnz _ hc
  have h := tensor_bound hz β hβM f g hf hf' hg hg' z w hz1 hz' hw hw'
  let i : maps M β → FixHom M β := fun a => ⟨(center P).subtype.comp a.val,
    fun x => (a.val x).property, fun m hm => congrArg Subtype.val (a.property.1 m hm),
    fun x => congrArg Subtype.val (a.property.2 x)⟩
  exact lt_of_lt_of_le h (Nat.card_le_card_of_injective i fun _ _ he =>
    Subtype.ext (MonoidHom.ext fun x => Subtype.ext
      (congrArg (fun u : FixHom M β => u.val x) he)))

end Jordan

variable {p : ℕ} {P : Type} [Group P]

open Jordan in
theorem jordan_center [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P))
    (hcard : Nat.card (MulAut P) = Nat.card P) : p < Nat.card (center (MulAut P)) := by
  have hch := char_of_unique hM hu
  haveI hDn : (shifts M).Normal := shifts_normal hch
  have hDcard := shift_card hp hE hM hc
  have hJ := J_card hp hE hz hM hc
  have hZM : center P ≤ M := fun x hx => max_contains hp hE.1 hM.1 (hz x hx)
    (mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hx y)
  have hcnt := index_count (P := P) (shifts M)
  rw [hJ, hDcard] at hcnt
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hcnt' : ((MulAut.conj : P →* MulAut P).range ⊔ shifts M).index * Nat.card P =
      Nat.card (MulAut P) * p := by
    apply Nat.eq_of_mul_eq_mul_right hMpos
    rw [hcnt]
    ring
  rw [hcard, mul_comm (Nat.card P)] at hcnt'
  have hidx : ((MulAut.conj : P →* MulAut P).range ⊔ shifts M).index = p :=
    Nat.eq_of_mul_eq_mul_right hPpos hcnt'
  obtain ⟨β, -, hβ⟩ := index_p_gen hp hE.2.1 _ hidx
  -- every `β`-equivariant `f` is `Aut P`-equivariant
  have hpow : ∀ f : P →* P, (∀ g, β (f g) = f (β g)) → ∀ k : ℕ, ∀ g, (β ^ k) (f g) = f ((β ^ k) g) := by
    intro f hf k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [pow_succ, MulAut.mul_apply, MulAut.mul_apply, hf, ih]
  have hall : ∀ f ∈ FixHom M β, ∀ α : MulAut P, ∀ g, α (f g) = f (α g) := by
    rintro f ⟨hf1, hf2, hf3⟩ α g
    obtain ⟨k, hk⟩ := hβ α
    obtain ⟨γ, hγE, rfl⟩ : ∃ γ ∈ (MulAut.conj : P →* MulAut P).range ⊔ shifts M, α = β ^ k * γ :=
      ⟨_, hk, by group⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, equiv_of_mem_sup hZM f hf1 hf2 hγE, hpow f hf3 k]
  have hW := W_noncyclic hp hE.1 hM.2 hZM hc
  have hjc := jordan_count hp hE.1 hE.2.1 hz hr hM.2 hW β (hch β)
  -- the shifts by `A`-fixed homomorphisms are central in `A`
  have hkk : ∀ f ∈ FixHom M β, ∀ x, f (f x) = 1 := fun f hf x => hf.2.1 _ (hZM (hf.1 x))
  let Φ : FixHom M β → center (MulAut P) := fun f =>
    ⟨shearAut f.1 f.2.1 (hkk f.1 f.2), mem_center_iff.mpr fun α => by
      ext g
      show α (g * f.1 g) = α g * f.1 (α g)
      rw [map_mul, hall f.1 f.2 α g]⟩
  have hinj : Function.Injective Φ := by
    intro f₁ f₂ h
    have h' := congrArg (fun z : center (MulAut P) => (z : MulAut P)) h
    apply Subtype.ext
    ext x
    have := DFunLike.congr_fun h' x
    exact mul_left_cancel (this : x * f₁.1 x = x * f₂.1 x)
  have hle := Nat.card_le_card_of_injective Φ hinj
  exact lt_of_lt_of_le hjc hle

end PG

end MO27861Skel
