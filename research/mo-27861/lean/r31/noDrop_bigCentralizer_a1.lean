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

variable {p : ℕ} {P : Type} [Group P]

/-! The cyclic cochain argument from `Proved_uniq_above`, used here both for
the shift count and for the coinduced description at equality. -/
namespace Line31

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

/-- When `x^p ∈ M`, the powers of lifts are the cyclic norm image translated by `x^p`. -/
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z

variable {M : Subgroup P}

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

end Line31

namespace BigOrder31

abbrev inner (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

theorem conjKernel (G : Type) [Group G] :
    (MulAut.conj : G →* MulAut G).ker = center G := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h y
    exact (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · intro h
    exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm

theorem innerNormal (G : Type) [Group G] : (inner G).Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ a
  refine ⟨a x, ?_⟩
  apply MulEquiv.ext
  intro y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

theorem rangeCount {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact (card_eq_card_quotient_mul_card_subgroup f.ker).symm

theorem innerCount (G : Type) [Group G] :
    Nat.card (inner G) * Nat.card (center G) = Nat.card G := by
  rw [← conjKernel]
  exact rangeCount _

theorem imageCount {G H : Type} [Group G] [Group H] (f : G →* H) {M : Subgroup G}
    (hle : f.ker ≤ M) : Nat.card (M.map f) * Nat.card f.ker = Nat.card M := by
  have h := rangeCount (f.comp M.subtype)
  have hr : (f.comp M.subtype).range = M.map f := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have hk : (f.comp M.subtype).ker = f.ker.subgroupOf M := rfl
  rw [hr, hk, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at h
  exact h

/-- Product order formula with the intersection expressed upstairs, before conjugation. -/
theorem productCount [Finite P] {D : Subgroup (MulAut P)} (hn : D.Normal)
    {M : Subgroup P} (hd : Nat.card D = Nat.card M) {t : ℕ}
    (hk : Nat.card (D.comap MulAut.conj) = t * Nat.card M) :
    Nat.card (MulAut P) * t = (inner P ⊔ D).index * Nat.card P := by
  have h : (D.comap MulAut.conj).index * (inner P ⊔ D).index = D.index := by
    rw [index_comap, ← relIndex_sup_right (inner P) D]
    exact relIndex_mul_index le_sup_right
  calc
    _ = (D.comap MulAut.conj).index * (inner P ⊔ D).index * Nat.card M * t := by
      rw [h, ← hd, index_mul_card]
    _ = (inner P ⊔ D).index * ((D.comap MulAut.conj).index * (t * Nat.card M)) := by ring
    _ = _ := by rw [← hk, index_mul_card]

theorem characteristicMax [Finite P] {M : Subgroup P} (hm : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) : M.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro a
  apply hu
  refine ⟨⟨?_, (card_map_of_injective a.injective).trans hm.1.2⟩,
    hm.2.map _ a.surjective⟩
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_mul, ← map_mul, hm.1.1.1 _ hx _ hy]
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow, hm.1.1.2 _ hx, map_one]

theorem elemBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsElemAb p M) : Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
    refine ⟨Nat.log p (Nat.card P), ?_⟩
    rintro k ⟨H, _, hk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
  obtain ⟨k, hk⟩ := (hg.to_subgroup M).exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (le_csSup hb ⟨M,hm,hk⟩)

theorem elemJoin {M L : Subgroup P} (hm : IsElemAb p M) (hl : IsElemAb p L)
    (hc : ∀ x ∈ M, ∀ y ∈ L, Commute x y) :
    IsElemAb p (M ⊔ L) := by
  have h : ∀ x y, Commute (M.subtype x) (L.subtype y) :=
    fun x y => hc _ x.property _ y.property
  have hr := MonoidHom.noncommCoprod_range M.subtype L.subtype h
  rw [range_subtype,range_subtype] at hr
  rw [← hr]
  constructor
  · rintro _ ⟨⟨m,l⟩,rfl⟩ _ ⟨⟨n,k⟩,rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (Subtype.ext (hm.1 _ m.property _ n.property))
      (Subtype.ext (hl.1 _ l.property _ k.property))
  · rintro _ ⟨⟨m,l⟩,rfl⟩
    rw [← map_pow]
    have e : (m,l) ^ p = (1 : M × L) := Prod.ext (Subtype.ext (hm.2 _ m.property))
      (Subtype.ext (hl.2 _ l.property))
    rw [e,map_one]

theorem centerInMax [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsMaximum p M) : center P ≤ M := by
  have h : IsElemAb p (center P) :=
    ⟨fun x _ y hy => mem_center_iff.mp hy x, hz⟩
  have he := elemJoin hm.1 h (fun x _ y hy => mem_center_iff.mp hy x)
  have hs : M = M ⊔ center P := eq_of_le_of_card_ge le_sup_left
    ((elemBound hp hg he).trans hm.2.ge)
  exact le_sup_right.trans hs.ge

/-- Shifts fixing K and inducing the identity modulo L, where L ≤ K. -/
def shifts (K L : Subgroup P) (hle : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ ∀ y : P, a y * y⁻¹ ∈ L}
  one_mem' := ⟨fun _ _ => rfl, fun y => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], ?_⟩
    intro y
    have h := ha.1 _ (hle (hb.2 y))
    rw [map_mul, map_inv] at h
    rw [MulAut.mul_apply, ← inv_mul_cancel_left (a y) y⁻¹, ← mul_assoc, h]
    exact L.mul_mem (hb.2 y) (ha.2 y)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => by
      exact (congrArg (fun y => a⁻¹ y) (ha.1 x hx)).symm.trans (MulAut.inv_apply_self _ a x), ?_⟩
    intro y
    simpa using L.inv_mem (ha.2 (a⁻¹ y))

abbrev full (M : Subgroup P) := shifts M M le_rfl
abbrev upstairs (M : Subgroup P) := (full M).comap MulAut.conj

theorem shiftAct {K L : Subgroup P} {hle : L ≤ K} {a b : MulAut P}
    (ha : a ∈ shifts K L hle) (hb : b ∈ shifts K L hle) (y : P) :
    (a * b) y * y⁻¹ = (b y * y⁻¹) * (a y * y⁻¹) := by
  have h := ha.1 _ (hle (hb.2 y))
  rw [map_mul, map_inv] at h
  rw [MulAut.mul_apply, ← h]
  group

theorem shiftsElem {K L : Subgroup P} (hle : L ≤ K) (hl : IsElemAb p L) :
    IsElemAb p (shifts K L hle) := by
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [shiftAct ha hb, shiftAct hb ha, hl.1 _ (hb.2 x) _ (ha.2 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have act (n : ℕ) : (a ^ n) x * x⁻¹ = (a x * x⁻¹) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', shiftAct ha ((shifts K L hle).pow_mem ha n), ih, pow_succ]
    exact mul_inv_eq_one.mp ((act p).trans (hl.2 _ (ha.2 x)))

theorem fullNormal {M : Subgroup P} (hc : M.Characteristic) : (full M).Normal := by
  have h : ∀ a : MulAut P, ∀ x ∈ M, a x ∈ M :=
    fun a _ hx => characteristic_iff_le_comap.mp hc a hx
  constructor
  intro b hb a
  constructor
  · intro x hx
    rw [MulAut.mul_apply, MulAut.mul_apply, hb.1 _ (h a⁻¹ x hx), MulAut.apply_inv_self]
  · intro x
    simpa only [map_mul, map_inv, MulAut.apply_inv_self, MulAut.mul_apply] using
      h a _ (hb.2 (a⁻¹ x))

theorem innerMax {M : Subgroup P} (hm : IsNormalMax p M) : M ≤ upstairs M := by
  intro m h
  refine ⟨fun x hx => mul_inv_eq_iff_eq_mul.mpr (hm.1.1.1 m h x hx), ?_⟩
  intro y
  rw [MulAut.conj_apply, mul_assoc m y, mul_assoc m]
  exact M.mul_mem h (hm.2.conj_mem _ (M.inv_mem h) y)

theorem upstairsLe (M : Subgroup P) : upstairs M ≤ centralizer (M : Set P) := by
  intro x hx
  exact mem_centralizer_iff.mpr fun y hy =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from hx.1 y hy)).symm

/-- A nontrivial normal subgroup of a finite p-group meets the centre. -/
theorem normalMeets [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (N : Subgroup P)
    [N.Normal] (hn : N ≠ ⊥) : ∃ z ∈ N, z ∈ center P ∧ z ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn',he⟩ := (hg.to_subgroup N).nontrivial_iff_card.mp
    (N.nontrivial_iff_ne_bot.mpr hn)
  let _ := MulDistribMulAction.compHom N (MulAut.conjNormal : P →* MulAut N)
  obtain ⟨z,hz,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point N
    (by rw [he]; exact dvd_pow_self _ hn'.ne')
    (a := 1) (MulAction.mem_fixedPoints.mpr fun _ => smul_one _)
  refine ⟨z,z.property,mem_center_iff.mpr fun x => ?_, fun h => hne (Subtype.ext h.symm)⟩
  exact mul_inv_eq_iff_eq_mul.mp (show x * (z : P) * x⁻¹ = z from
    congrArg Subtype.val (MulAction.mem_fixedPoints.mp hz x))

theorem bigKernel [Finite P] (hp : p.Prime) (hg : IsPGroup p P) {M : Subgroup P}
    (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    M < upstairs M := by
  have : M.Normal := hm.2
  let q := QuotientGroup.mk' M
  let C := centralizer (M : Set P)
  have : (C.map q).Normal := (normal_centralizer (H := M)).map q
    (QuotientGroup.mk'_surjective M)
  have hn : C.map q ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, show q.ker = M from QuotientGroup.ker_mk' M]
    exact hc.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩,hz,hne⟩ := normalMeets hp (hg.to_quotient M) _ hn
  refine lt_of_le_of_ne (innerMax hm) fun he => hne ((QuotientGroup.eq_one_iff x).mpr ?_)
  rw [he]
  refine ⟨fun y hy => mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hx y hy).symm, ?_⟩
  intro y
  apply (QuotientGroup.eq_one_iff _).mp
  change q (MulAut.conj x y * y⁻¹) = 1
  rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
    ← mem_center_iff.mp hz (q y), mul_inv_cancel_right, mul_inv_cancel]

theorem fullEq {M : Subgroup P} (hn : M.Normal) :
    full M = Line31.fixes M ⊓ Line31.onCosets M := by
  ext a
  constructor
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
      hn.conj_mem _ (h.2 x) x⁻¹
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
      hn.conj_mem _ (h.2 x) x

/-- Lp5b §4 (4): shifts from W into M reach rank a by (3) at a central
line of C/M; only the lower bound is needed. -/
theorem fullLower [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    Nat.card M ≤ Nat.card (full M) := by
  have : M.Normal := hm.2
  obtain ⟨U, hu, hz, ht⟩ := Line31.big_line hp hg hc
  rw [fullEq hm.2]
  exact (Line31.central_extension hp hg hm.1.1 hm.2 le_rfl U hu hz ht).1

/-- Lp5b §4 after (4). An exponent-p section of C/M in the centre of W has
at most one line: a second line would act both freely and trivially on M. -/
theorem centralSectionBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M N : Subgroup P} (hm : IsNormalMax p M) (heq : Nat.card (full M) = Nat.card M)
    (hle : M ≤ N)
    (hc : N ≤ centralizer (M : Set P)) (hpow : ∀ x ∈ N, x ^ p ∈ M) :
    Nat.card N ≤ p * Nat.card M := by
  have : M.Normal := hm.2
  rcases hle.eq_or_lt with e|hlt
  · rw [← e]
    exact Nat.le_mul_of_pos_left _ hp.pos
  obtain ⟨U, hu, hz, ht⟩ := Line31.big_line hp hg (hlt.trans_le hc)
  rw [fullEq hm.2] at heq
  have hn := (Line31.central_extension hp hg hm.1.1 hm.2 le_rfl U hu hz ht).2 heq
  have hsub : N ≤ U.comap (QuotientGroup.mk' M) := by
    intro x hx
    by_contra h
    obtain ⟨m,hm',he⟩ := hn x h (hpow x hx) 1 M.one_mem (Commute.one_right x)
    have hxm := Line31.max_contains hp hg hm.1 he
      ((centralizer (M : Set P)).mul_mem (hc hx) (hc (hle hm')))
    exact h (QuotientGroup.le_comap_mk' M U ((M.mul_mem_cancel_right hm').mp hxm))
  exact (Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
    (Subgroup.inclusion_injective hsub)).trans_eq
      (by rw [Line31.comap_card,hu])

theorem bigData [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsNormalMax p M) (hchar : M.Characteristic)
    (hc : M < centralizer (M : Set P)) :
    IsNormalMax p (full M) ∧ Nat.card (upstairs M) = p * Nat.card M ∧
      Nat.card (MulAut P) * p = (inner P ⊔ full M).index * Nat.card P := by
  have : Fact p.Prime := ⟨hp⟩
  have hdel : IsElemAb p (full M) := shiftsElem le_rfl hm.1.1
  have hcard : Nat.card (full M) = Nat.card M := le_antisymm
    (by rw [hm.1.2, ← he.2.2.2]; exact elemBound hp he.2.1 hdel) (fullLower hp he.1 hm hc)
  have hn := fullNormal hchar
  have hlt := bigKernel hp he.1 hm hc
  have hupper : Nat.card (upstairs M) ≤ p * Nat.card M := by
    apply centralSectionBound hp he.1 hm hcard hlt.le (upstairsLe M)
    intro x hx
    apply centerInMax hp he.1 hz hm.1
    rw [← conjKernel, MonoidHom.mem_ker, map_pow]
    exact hdel.2 _ hx
  have heq : Nat.card (upstairs M) = p * Nat.card M := by
    obtain ⟨i,hi⟩ := (he.1.to_subgroup M).exists_card_eq
    obtain ⟨j,hj⟩ := (he.1.to_subgroup (upstairs M)).exists_card_eq
    have hij : i < j := by
      by_contra! h
      exact hlt.ne (eq_of_le_of_card_ge hlt.le (by
        rw [hi,hj]; exact Nat.pow_le_pow_right hp.pos h))
    apply le_antisymm hupper
    rw [hi,hj,← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hij
  exact ⟨⟨⟨hdel, by rw [hcard,hm.1.2,he.2.2.2]⟩,hn⟩, heq, productCount hn hcard heq⟩

theorem quotientNoncyclic {M : Subgroup P} [M.Normal] (hz : center P ≤ M)
    (hc : M < centralizer (M : Set P)) : ¬ IsCyclic (P ⧸ M) := by
  intro h
  let q := QuotientGroup.mk' M
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ M)
  obtain ⟨y,rfl⟩ := (QuotientGroup.mk'_surjective M) w
  have express (g : P) : ∃ n : ℤ, (y ^ n)⁻¹ * g ∈ M := by
    obtain ⟨n,hn⟩ := hw (q g)
    exact ⟨n, QuotientGroup.eq.mp ((map_zpow q y n).trans hn)⟩
  obtain ⟨x,hx,hne⟩ := SetLike.exists_of_lt hc
  obtain ⟨n,hn⟩ := express x
  have hy : y ^ n ∈ centralizer (M : Set P) := by
    simpa using (centralizer (M : Set P)).mul_mem hx
      ((centralizer (M : Set P)).inv_mem (hc.le hn))
  have hz' : y ^ n ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    obtain ⟨k,hk⟩ := express g
    have h1 : Commute (y ^ k) (y ^ n) := (Commute.refl y).zpow_zpow k n
    have h2 : Commute ((y ^ k)⁻¹ * g) (y ^ n) := mem_centralizer_iff.mp hy _ hk
    simpa using (h1.mul_left h2).eq
  exact hne (by simpa using M.mul_mem (hz hz') hn)

theorem primeCoatom [Finite P] (hp : p.Prime) {H : Subgroup P}
    (hi : H.index = p) : IsCoatom H := by
  refine ⟨fun h => hp.ne_one (hi.symm.trans (index_eq_one.mpr h)), ?_⟩
  intro K h
  rcases (Nat.dvd_prime hp).mp ((index_dvd_of_le h.le).trans (dvd_of_eq hi)) with h1|h2
  · exact index_eq_one.mp h1
  have e : Nat.card H = Nat.card K := by
    apply Nat.mul_left_cancel hp.pos
    calc
      _ = Nat.card P := by rw [← hi, index_mul_card]
      _ = _ := by rw [← h2, index_mul_card]
  exact (h.ne (eq_of_le_of_card_ge h.le e.ge)).elim

section Translations
variable {M : Subgroup P} [M.Normal]

def translateSub {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P)
    (f : (P ⧸ M) →* R) : MulAut P :=
  let t := R.subtype.comp (f.comp (QuotientGroup.mk' M))
  have tk (x : P) : t (t x) = 1 := by
    have ht : QuotientGroup.mk' M (t x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hz (f (QuotientGroup.mk' M x)).property)
    change R.subtype (f (QuotientGroup.mk' M (t x))) = 1
    rw [ht, map_one, map_one]
  { toFun := fun x => x * t x
    invFun := fun x => x / t x
    left_inv := by intro x; simp [tk]
    right_inv := by intro x; simp [tk]
    map_mul' := by
      intro x y
      have hx : t x ∈ center P := hr (f (QuotientGroup.mk' M x)).property
      rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp hx y, mul_assoc] }

theorem translateSub_inj {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Function.Injective (translateSub hz hr) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M w
  exact Subtype.ext (mul_left_cancel (a := x) (DFunLike.congr_fun e x))

abbrev translate (hz : center P ≤ M) := translateSub hz le_rfl

theorem translate_inj (hz : center P ≤ M) : Function.Injective (translate hz) :=
  translateSub_inj hz le_rfl

theorem translationCount [Finite P] {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Nat.card ((P ⧸ M) →* R) ≤ Nat.card (shifts M R hz) := by
  have hmem (f : (P ⧸ M) →* R) : translateSub hz hr f ∈ shifts M R hz := by
    constructor
    · intro x h
      change x * (f (QuotientGroup.mk' M x) : P) = x
      rw [show QuotientGroup.mk' M x = 1 from (QuotientGroup.eq_one_iff x).mpr h, map_one]
      exact mul_one _
    · intro x
      change x * (f (QuotientGroup.mk' M x) : P) * x⁻¹ ∈ R
      rw [mem_center_iff.mp (hr (f _).property),mul_inv_cancel_right]
      exact (f _).property
  exact Nat.card_le_card_of_injective (fun f => ⟨translateSub hz hr f,hmem f⟩)
    fun _ _ e => translateSub_inj hz hr (congrArg Subtype.val e)

theorem translate_base (hz : center P ≤ M) (f : (P ⧸ M) →* center P) :
    inner P ⊔ full M ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
  let q := QuotientGroup.mk' M
  have test (a : MulAut P) (ha : ∀ x : P, (f (q (a x)) : P) = a (f (q x))) :
      a ∈ centralizer ({translate hz f} : Set (MulAut P)) := by
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (q (a x)) : P) = a (x * (f (q x) : P))
    rw [map_mul, ha]
  apply sup_le
  · rintro _ ⟨g,rfl⟩
    apply test
    intro x
    have hf : f (q (MulAut.conj g x)) = f (q x) := by
      have e : f (q g) * f (q x) = f (q x) * f (q g) :=
        Subtype.ext (mem_center_iff.mp (f (q x)).property _)
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul, map_mul,
        map_inv, e, mul_inv_cancel_right]
    rw [hf, MulAut.conj_apply, mem_center_iff.mp (f (q x)).property g, mul_inv_cancel_right]
  · intro a ha
    apply test
    intro x
    have he : q (a x) = q x := QuotientGroup.eq_iff_div_mem.mpr
      (by rw [div_eq_mul_inv]; exact ha.2 x)
    rw [he, ha.1 _ (hz (f (q x)).property)]

theorem translate_central (hz : center P ≤ M) (f : (P ⧸ M) →* center P)
    (a : MulAut P) (hgen : (inner P ⊔ full M) ⊔ zpowers a = ⊤)
    (ha : ∀ x : P, (f (QuotientGroup.mk' M (a x)) : P) = a (f (QuotientGroup.mk' M x))) :
    translate hz f ∈ center (MulAut P) := by
  have h : (⊤ : Subgroup (MulAut P)) ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
    rw [← hgen]
    refine sup_le (translate_base hz f) (zpowers_le.mpr (mem_centralizer_iff.mpr ?_))
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (QuotientGroup.mk' M (a x)) : P) =
      a (x * (f (QuotientGroup.mk' M x) : P))
    rw [map_mul,ha]
  exact mem_center_iff.mpr fun b =>
    (mem_centralizer_iff.mp (h (mem_top b)) _ rfl).symm

end Translations

section Jordan
variable {X Y : Type} [Group X] [Group Y]

local instance finiteHom [Finite X] [Finite Y] : Finite (X →* Y) :=
  Finite.of_injective (fun f : X →* Y => (f : X → Y)) DFunLike.coe_injective

theorem primeQuotientMax [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    {H : Subgroup X} (hc : IsCoatom H) : H.Normal ∧ H.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent X := hg.isNilpotent
  have hn := normalizer_eq_top_iff.mp
    (hc.2 _ (Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hc.1)))
  refine ⟨hn, ?_⟩
  have : Nontrivial (X ⧸ H) := not_subsingleton_iff_nontrivial.mp fun h =>
    hc.1 (QuotientGroup.subgroup_eq_top_of_subsingleton H h)
  obtain ⟨k,hk,he⟩ := (hg.to_quotient H).nontrivial_iff_card.mp this
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := X ⧸ H) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  let q := QuotientGroup.mk' H
  have hq := QuotientGroup.mk'_surjective H
  have hkq : q.ker = H := QuotientGroup.ker_mk' H
  have hgt : H < (zpowers x).comap q := by
    refine lt_of_le_of_ne (hkq.ge.trans (ker_le_comap q _)) fun h => ?_
    obtain ⟨y,hy⟩ := hq x
    have hy' : y ∈ H := h.ge (show q y ∈ zpowers x by rw [show q y = x from hy]; exact mem_zpowers _)
    have he' : x = 1 := hy.symm.trans ((QuotientGroup.eq_one_iff _).mpr hy')
    exact (orderOf_eq_prime_iff.mp hx).2 he'
  have htop : zpowers x = ⊤ := comap_injective hq ((hc.2 _ hgt).trans (comap_top q).symm)
  rw [index_eq_card,← card_top,← htop,Nat.card_zpowers,hx]

theorem basisElementary [Finite X] (hp : p.Prime) (hg : IsPGroup p X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hall (z : X) (hz : ∀ (H : Subgroup X), IsCoatom H → z ∈ H) : z ∈ frattini X := by
    change z ∈ ⨅ H ∈ {H : Subgroup X | IsCoatom H}, H
    simp only [Subgroup.mem_iInf,Set.mem_ofPred_eq]
    exact hz
  constructor
  · intro a _ b _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) b
    rw [← map_mul,← map_mul]
    apply QuotientGroup.eq.mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    have : IsCyclic (X ⧸ H) := isCyclic_of_prime_card (H.index_eq_card.symm.trans hi)
    apply QuotientGroup.eq.mp
    let r := QuotientGroup.mk' H
    change r (x*y) = r (y*x)
    rw [map_mul,map_mul]
    obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ H)
    obtain ⟨i,hi⟩ := hg (r x)
    obtain ⟨j,hj⟩ := hg (r y)
    rw [← hi,← hj]
    exact (Commute.refl g).zpow_zpow i j
  · intro a _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (x ^ p) = 1
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans
      (dvd_of_eq (H.index_eq_card.symm.trans hi)))

/-- Burnside's basis theorem: a noncyclic p-group has an elementary Frattini
quotient with at least two generators. -/
theorem basisQuotient [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    (hn : ¬ IsCyclic X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) ∧ p < Nat.card (X ⧸ frattini X) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨basisElementary hp hg, ?_⟩
  by_contra! h
  have hcy : IsCyclic (X ⧸ frattini X) := by
    rcases subsingleton_or_nontrivial (X ⧸ frattini X) with h0|h0
    · exact isCyclic_of_subsingleton
    obtain ⟨n,hn,he⟩ := (hg.to_quotient (frattini X)).nontrivial_iff_card.mp h0
    exact isCyclic_of_prime_card (le_antisymm h (by rw [he]; exact Nat.le_self_pow hn.ne' p))
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ frattini X)
  let q := QuotientGroup.mk' (frattini X)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) w
  apply hn
  refine _root_.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,frattini_nongenerating ?_⟩
  apply (Subgroup.eq_top_iff' _).mpr
  intro y
  obtain ⟨n,hn⟩ := hw (q y)
  have hm : (x ^ n)⁻¹ * y ∈ frattini X := QuotientGroup.eq.mp ((map_zpow q x n).trans hn)
  simpa using mul_mem_sup (show x ^ n ∈ zpowers x from mem_zpowers_iff.mpr ⟨n,rfl⟩) hm

section Linearize

theorem torsionAdd (hx : IsElemAb p (⊤ : Subgroup X)) (x : Additive X) : p • x = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul,hx.2 _ (Subgroup.mem_top _)]
  rfl

theorem manyHomComm {X Y : Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
    [hp : Fact p.Prime] [Module (ZMod p) (Additive X)] [Module (ZMod p) (Additive Y)]
    {k : ℕ} (hd : p ^ k ≤ Nat.card X) : Nat.card Y ^ k ≤ Nat.card (X →* Y) := by
  have : Module.Finite (ZMod p) (Additive X) := Module.Finite.of_finite
  have h := Nat.card_congr (Module.finBasis (ZMod p) (Additive X)).equivFun.toEquiv
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at h
  rw [Nat.card_congr (Additive.ofMul (α := X)),h] at hd
  have hk := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hd
  let e : (X →* Y) ≃ (Fin (Module.finrank (ZMod p) (Additive X)) → Additive Y) :=
    MonoidHom.toAdditive.trans ((AddMonoidHom.toZModLinearMapEquiv p).toEquiv.trans
      ((Module.finBasis (ZMod p) (Additive X)).constr (ZMod p)).symm.toEquiv)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_congr (Additive.ofMul (α := Y))]
  exact Nat.pow_le_pow_right Nat.card_pos hk

abbrev commOfElementary (hx : IsElemAb p (⊤ : Subgroup X)) : CommGroup X :=
  { ‹Group X› with mul_comm := fun x y => hx.1 x (Subgroup.mem_top _) y (Subgroup.mem_top _) }

theorem manyHom [Finite X] [Finite Y] (hp : p.Prime)
    (hx : IsElemAb p (⊤ : Subgroup X)) (hy : IsElemAb p (⊤ : Subgroup Y))
    {k : ℕ} (hd : p ^ k ≤ Nat.card X) : Nat.card Y ^ k ≤ Nat.card (X →* Y) := by
  let gx := commOfElementary hx
  let gy := commOfElementary hy
  have : Fact p.Prime := ⟨hp⟩
  let mx : Module (ZMod p) (Additive X) := AddCommGroup.zmodModule (torsionAdd hx)
  let my : Module (ZMod p) (Additive Y) := AddCommGroup.zmodModule (torsionAdd hy)
  exact manyHomComm hd

end Linearize

theorem quotientHomInj (N : Subgroup X) [N.Normal] :
    Function.Injective (fun f : (X ⧸ N) →* Y => f.comp (QuotientGroup.mk' N)) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N w
  exact DFunLike.congr_fun e x

theorem centerElementary (hz : ZElem p P) : IsElemAb p (⊤ : Subgroup (center P)) :=
  ⟨fun x _ y _ => Subtype.ext (mem_center_iff.mp y.property x),
    fun x _ => Subtype.ext (hz _ x.property)⟩

theorem allShifts [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : ZElem p P)
    {M : Subgroup P} [M.Normal] (hzM : center P ≤ M) (hc : M < centralizer (M : Set P))
    (ht : inner P ⊔ full M = ⊤) : Nat.card (center P) ^ 2 ≤ Nat.card (center (MulAut P)) := by
  obtain ⟨hx,hd⟩ := basisQuotient hp (hg.to_quotient M) (quotientNoncyclic hzM hc)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := ((hg.to_quotient M).to_quotient (frattini (P ⧸ M))).exists_card_eq
  have h := manyHom hp hx (centerElementary hz) (k := 2) (by
    rw [hi] at hd ⊢
    have hi' : 1 < i := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hd)
    exact Nat.pow_le_pow_right hp.pos hi')
  let lift : ((P ⧸ M) →* center P) → center (MulAut P) := fun f =>
    ⟨translate hzM f, translate_central hzM f 1 (by simp [ht]) (fun _ => rfl)⟩
  exact h.trans ((Nat.card_le_card_of_injective _ (quotientHomInj (Y := center P)
    (frattini (P ⧸ M)))).trans (Nat.card_le_card_of_injective lift fun _ _ e =>
      translate_inj hzM (congrArg Subtype.val e)))

end Jordan

section Budget

theorem primeCentralCount [Finite P] (hp : p.Prime) (hz : ZElem p P)
    {J : Subgroup P} [J.Normal] (hi : J.index = p) (hzj : center P ≤ J) :
    Nat.card (center P) ≤ Nat.card (shifts J (center P) hzj) := by
  have : Fact p.Prime := ⟨hp⟩
  have hj : Nat.card (P ⧸ J) = p := J.index_eq_card.symm.trans hi
  have : IsCyclic (P ⧸ J) := isCyclic_of_prime_card hj
  have hx : IsElemAb p (⊤ : Subgroup (P ⧸ J)) := by
    refine ⟨fun x _ y _ => ?_,fun x _ => ?_⟩
    · obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ J)
      obtain ⟨m,rfl⟩ := hg x
      obtain ⟨n,rfl⟩ := hg y
      exact (Commute.refl g).zpow_zpow m n
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (dvd_of_eq hj))
  have h := manyHom hp hx (centerElementary hz) (k := 1) (by rw [pow_one,hj])
  rw [pow_one] at h
  exact h.trans (translationCount hzj le_rfl)

theorem disjointProduct [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {B C : Subgroup P} (hb : IsElemAb p B) (hc : IsElemAb p C)
    (hcomm : ∀ x ∈ B, ∀ y ∈ C, Commute x y) (hd : Disjoint B C) :
    Nat.card B * Nat.card C ≤ p ^ eaRank p P := by
  let f : B × C → (B ⊔ C : Subgroup P) :=
    fun z => ⟨z.1 * z.2, mul_mem_sup z.1.property z.2.property⟩
  have hi : Function.Injective f := fun _ _ e =>
    mul_injective_of_disjoint hd (congrArg Subtype.val e)
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective f hi).trans (elemBound hp hg (elemJoin hb hc hcomm))

end Budget

theorem separateLinear {X : Type} [CommGroup X] [Finite X] [Fact p.Prime]
    [Module (ZMod p) (Additive X)] {x : X} (hx : x ≠ 1) :
    ∃ f : X →* Multiplicative (ZMod p), f x ≠ 1 := by
  have : Module.Finite (ZMod p) (Additive X) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive X)
  by_contra! h
  apply hx
  apply Additive.ofMul.injective
  apply b.ext_elem
  intro i
  change b.coord i (Additive.ofMul x) = b.coord i 0
  rw [map_zero]
  exact congrArg Multiplicative.toAdd (h (AddMonoidHom.toMultiplicativeRight
    (b.coord i).toAddMonoidHom))

theorem elementaryKernel [Finite P] (hp : p.Prime) {J : Subgroup P} [J.Normal]
    (hq : IsElemAb p (⊤ : Subgroup (P ⧸ J))) : frattini P ≤ J := by
  have : Fact p.Prime := ⟨hp⟩
  let gx := commOfElementary hq
  let mx : Module (ZMod p) (Additive (P ⧸ J)) := AddCommGroup.zmodModule (torsionAdd hq)
  intro x hx
  by_contra hn
  let q := QuotientGroup.mk' J
  obtain ⟨f,hf⟩ := separateLinear (p := p) (x := q x) fun e => hn ((QuotientGroup.eq_one_iff _).mp e)
  let g := f.comp q
  have hne : g.ker ≠ ⊤ := fun h => hf (MonoidHom.mem_ker.mp
    (show x ∈ g.ker by rw [h]; exact mem_top _))
  have hd : g.ker.index ∣ p := by
    rw [index_ker]
    exact g.range.card_subgroup_dvd_card.trans (dvd_of_eq
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)))
  have hi := ((Nat.dvd_prime hp).mp hd).resolve_left fun e => hne (index_eq_one.mp e)
  exact hf (MonoidHom.mem_ker.mp (frattini_le_coatom (primeCoatom hp hi) hx))

theorem elementarySupplement {M J : Subgroup P} (hj : J.Normal) (hm : IsElemAb p M)
    (ht : J ⊔ M = ⊤) : IsElemAb p (⊤ : Subgroup (P ⧸ J)) := by
  let q := QuotientGroup.mk' J
  have reps (w : P ⧸ J) : ∃ m ∈ M, q m = w := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J w
    obtain ⟨y,hy,m,hmem,rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ J ⊔ M by rw [ht]; exact mem_top _)
    exact ⟨m,hmem,by rw [map_mul,(show QuotientGroup.mk' J y = 1 from
      (QuotientGroup.eq_one_iff _).mpr hy), one_mul]⟩
  constructor
  · intro a _ b _
    obtain ⟨x,hx,rfl⟩ := reps a
    obtain ⟨y,hy,rfl⟩ := reps b
    rw [← map_mul,← map_mul,hm.1 x hx y hy]
  · intro a _
    obtain ⟨x,hx,rfl⟩ := reps a
    rw [← map_pow,hm.2 _ hx,map_one]

theorem innerImageCount (M : Subgroup P) :
    Nat.card (M.map MulAut.conj) * Nat.card (M ⊓ center P : Subgroup P) = Nat.card M := by
  let f := MulAut.conj.comp M.subtype
  have hr : f.range = M.map MulAut.conj := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have hk : f.ker = (M ⊓ center P).subgroupOf M := by
    ext x
    rw [mem_subgroupOf,mem_inf,← conjKernel]
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  have e := rangeCount f
  rw [hr,hk,Nat.card_congr (subgroupOfEquivOfLe (inf_le_left (a := M) (b := center P))).toEquiv] at e
  exact e

/-- A maximum can supplement a normal subgroup only in codimension at most one:
the quotient is elementary, so this follows from (2) at the same group. -/
theorem maximumSupplement [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) {M J : Subgroup P} (hm : IsNormalMax p M) (hj : J.Normal)
    (ht : J ⊔ M = ⊤) : J.index ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : M.Normal := hm.2
  by_contra! hi
  have hn : M ≠ ⊥ := by
    intro h
    rw [h,sup_bot_eq] at ht
    exact hi.not_ge ((index_eq_one.mpr ht).le.trans hp.one_lt.le)
  obtain ⟨z,hz,hzc,hne⟩ := normalMeets hp he.1 M hn
  let R := M ⊓ center P
  have : Nontrivial R := ⟨⟨⟨z,hz,hzc⟩,1,fun e => hne (congrArg Subtype.val e)⟩⟩
  have hr := Finite.one_lt_card (α := R)
  have hq := elementarySupplement hj hm.1.1 ht
  have hrj : R ≤ J := fun x h =>
    elementaryKernel hp hq (hs x h.2 (hm.1.1.2 x h.1))
  have her : IsElemAb p R := ⟨fun x hx y hy => hm.1.1.1 _ hx.1 _ hy.1,
    fun x hx => hm.1.1.2 _ hx.1⟩
  have her' : IsElemAb p (⊤ : Subgroup R) :=
    ⟨fun x _ y _ => Subtype.ext (her.1 _ x.property _ y.property),
      fun x _ => Subtype.ext (her.2 _ x.property)⟩
  have hi' : p ^ 2 ≤ Nat.card (P ⧸ J) := by
    obtain ⟨n,hn⟩ := he.1.index J
    rw [← index_eq_card,hn]
    rw [hn] at hi
    exact Nat.pow_le_pow_right hp.pos
      (show 1 < n from (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hi))
  let B := M.map MulAut.conj
  let C := shifts J R hrj
  have hb : IsElemAb p B := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [← map_mul,← map_mul,hm.1.1.1 x hx y hy]
    · rintro _ ⟨x,hx,rfl⟩
      rw [← map_pow,hm.1.1.2 _ hx,map_one]
  have hc : Nat.card R ^ 2 ≤ Nat.card C :=
    (manyHom hp hq her' hi').trans (translationCount hrj inf_le_right)
  have comm : ∀ a ∈ B, ∀ b ∈ C, Commute a b := by
    rintro _ ⟨x,hx,rfl⟩ b hb
    apply MulEquiv.ext
    intro y
    rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,
      map_mul,map_mul,map_inv]
    have hz := mem_center_iff.mp (hb.2 x).2 (x * b y * x⁻¹)
    calc
      _ = (b x * x⁻¹) * (x * b y * x⁻¹) * (b x * x⁻¹)⁻¹ := by
        rw [← hz, mul_inv_cancel_right]
      _ = _ := by group
  have disj : Disjoint B C := by
    apply disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    apply MulEquiv.ext
    intro y
    obtain ⟨j,hj',m,hm',rfl⟩ := mem_sup_of_normal_left.mp
      (show y ∈ J ⊔ M by rw [ht]; exact mem_top _)
    rw [map_mul,h.1 _ hj',MulAut.conj_apply,hm.1.1.1 _ hx _ hm',mul_inv_cancel_right,
      MulAut.one_apply]
  have h := (Nat.mul_le_mul_left (Nat.card B) hc).trans
    (disjointProduct hp he.2.1 hb (shiftsElem hrj her) comm disj)
  rw [he.2.2.2,← hm.1.2,← innerImageCount M] at h
  have hle : Nat.card R ^ 2 ≤ Nat.card R := Nat.le_of_mul_le_mul_left h
    (Nat.card_pos (α := B))
  exact (Nat.pow_lt_pow_right hr (show 1 < 2 by decide)).not_ge (by simpa using hle)

section Extension

/-- Adjoin to the cocycles into F all the central translations along G/J.
This is the extending-character argument of rev1, retaining the actual fixed
space of F rather than bounding H¹ for the larger module D ∩ J. -/
theorem shiftBudget [Finite P] (hp : p.Prime) (he : Edge p P) (hs : SLeFrat p P)
    (hz : ZElem p P) {D J F : Subgroup P} (hd : IsNormalMax p D) (hj : J.Normal)
    (hne : J ≠ ⊤) (ht : J ⊔ D = ⊤) (hf : F ≤ D) (hfj : F ≤ J) :
    Nat.card (center P) * Nat.card (shifts D F hf) ≤ Nat.card D := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : J.index = p := by
    have hu := maximumSupplement hp he hs hd hj ht
    obtain ⟨n,hn⟩ := he.1.index J
    have hn' : n ≠ 0 := fun h => hne (index_eq_one.mp (by rw [hn,h,pow_zero]))
    exact le_antisymm hu (hn.symm ▸ Nat.le_self_pow hn' p)
  have hzj : center P ≤ J := fun z h =>
    frattini_le_coatom (primeCoatom hp hi) (hs z h (hz z h))
  have hzd := centerInMax hp he.1 hz hd.1
  let B := shifts J (center P) hzj
  let C := shifts D F hf
  have hb : IsElemAb p B :=
    shiftsElem hzj ⟨fun x _ y hy => mem_center_iff.mp hy x,hz⟩
  have hc : IsElemAb p C := shiftsElem hf
    ⟨fun x hx y hy => hd.1.1.1 _ (hf hx) _ (hf hy),fun x hx => hd.1.1.2 _ (hf hx)⟩
  have hcomm : ∀ a ∈ B, ∀ b ∈ C, Commute a b := by
    intro a ha b hb
    apply MulEquiv.ext
    intro x
    have h1 := ha.1 _ (hfj (hb.2 x))
    have h2 := hb.1 _ (hzd (ha.2 x))
    rw [map_mul,map_inv] at h1 h2
    rw [MulAut.mul_apply,MulAut.mul_apply]
    have ha' : a (b x) = b x * x⁻¹ * a x := mul_inv_eq_iff_eq_mul.mp h1
    have hb' : b (a x) = a x * x⁻¹ * b x := mul_inv_eq_iff_eq_mul.mp h2
    rw [ha',hb']
    calc
      _ = b x * (a x * x⁻¹) := by
        have hx := mem_center_iff.mp (ha.2 x) x⁻¹
        have eq : x⁻¹ * a x = a x * x⁻¹ := by
          apply mul_right_cancel (b := x⁻¹)
          rw [mul_assoc, hx]
        rw [mul_assoc,eq]
      _ = _ := mem_center_iff.mp (ha.2 x) _
  have hdis : Disjoint B C := by
    apply disjoint_def.mpr
    intro a ha hb
    apply MulEquiv.ext
    intro x
    obtain ⟨y,hy,z,hz',rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ J ⊔ D by rw [ht]; exact mem_top _)
    rw [map_mul,ha.1 y hy,hb.1 z hz',MulAut.one_apply]
  rw [hd.1.2,← he.2.2.2]
  exact (Nat.mul_le_mul_right _ (primeCentralCount hp hz hi hzj)).trans
    (disjointProduct hp he.2.1 hb hc hcomm hdis)

end Extension

section Cochains

variable {V : Type} [Group V]

/-- Unnormalized inhomogeneous 2-cocycles for the action on L by conjugation
through q. We test the identity on lifts, so no coset section is needed. -/
abbrev two (q : P →* V) (L : Subgroup P) :=
  {c : V → V → L // ∀ x y z : P,
    (c (q x) (q y) : P) * c (q (x*y)) (q z) =
      (x * (c (q y) (q z) : P) * x⁻¹) * c (q x) (q (y*z))}

abbrev one (q : P →* V) (L : Subgroup P) :=
  {c : V → L // ∀ x y : P,
    (c (q (x*y)) : P) = (c (q x) : P) * (x * (c (q y) : P) * x⁻¹)}

namespace Balance
open Line31.Cyc

variable {W F Z : Type} [Group W] [CommGroup F]
  {π : W →* V} {ρ : W →* MulAut F} {u : W}

/-- Take columns of a two-cocycle after dividing out its value along the
identity. The columns form a crossed homomorphism into the cyclic cochains. -/
lemma columns (hπ : Function.Surjective π) (hu : π u = 1) (hz : u ∈ center W)
    (hr : ρ u = 1) (b : V → V → F)
    (hb : ∀ x y z : W, b (π x) (π y) * b (π (x*y)) (π z) =
      ρ x (b (π y) (π z)) * b (π x) (π (y*z))) :
    ∃ k : V → cochains ρ u,
      (∀ j t, (k j).val t = b (π t) j / ρ t (b 1 1)) ∧
      (∀ j, (k j).val u = 1) ∧
      ∀ g h : W, k (π (g*h)) = k (π g) * action hz hr g (k (π h)) := by
  have h1 (j : V) : b 1 j = b 1 1 := by
    obtain ⟨x,rfl⟩ := hπ j
    have he := hb 1 1 x
    simp only [map_one, one_mul, MulAut.one_apply] at he
    exact (mul_right_cancel he).symm
  let k (j : V) : cochains ρ u :=
    ⟨fun t => b (π t) j / ρ t (b 1 1), by
      constructor
      · simp [h1]
      intro t
      simp [hu, hr, h1]⟩
  refine ⟨k, fun _ _ => rfl, fun j => ?_, ?_⟩
  · change b (π u) j / ρ u (b 1 1) = 1
    rw [hu, hr, MulAut.one_apply, h1, div_self']
  intro g h
  apply Subtype.ext
  funext t
  change b (π t) (π (g*h)) / ρ t (b 1 1) =
    b (π t) (π g) / ρ t (b 1 1) *
      (b (π (t*g)) (π h) / ρ (t*g) (b 1 1) /
        ρ t (b (π g) (π h) / ρ g (b 1 1)))
  rw [map_div, map_mul ρ, MulAut.mul_apply, div_div_div_cancel_right, div_mul_div_comm,
    hb, mul_comm (ρ t (b (π g) (π h))), mul_div_mul_right_eq_div]

/-- An explicit primitive in the coinduced module: its coordinate at the
identity can be chosen freely and the others follow by translation. -/
lemma primitive (hπ : Function.Surjective π) (hz : u ∈ center W) (hr : ρ u = 1)
    (k : V → cochains ρ u)
    (hk : ∀ g h : W, k (π (g*h)) = k (π g) * action hz hr g (k (π h)))
    {D : Type} [CommGroup D] (i : cochains ρ u →* ((W ⧸ π.ker) → D))
    (hi : Function.Bijective i)
    (hi' : ∀ f g t, i (action hz hr g f) t = i f (t * QuotientGroup.mk' π.ker g))
    (d : D) :
    ∃ f : cochains ρ u, i f 1 = d ∧ ∀ g, action hz hr g f = f * k (π g) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let q := QuotientGroup.mk' π.ker
  have h1 : k (π 1) = 1 := by
    have he := hk 1 1
    rw [one_mul, map_one (action hz hr), MulAut.one_apply] at he
    exact (mul_left_cancel ((mul_one _).trans he)).symm
  obtain ⟨f,hf⟩ := hi.2 (fun t => d * i (k (e t)) 1)
  refine ⟨f, ?_, fun g => hi.1 ?_⟩
  · rw [hf]
    change d * i (k (e 1)) 1 = d
    rw [map_one e, ← map_one π, h1, map_one, Pi.one_apply, mul_one]
  funext t
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective π.ker t
  rw [hi', map_mul i, Pi.mul_apply, hf, ← map_mul (QuotientGroup.mk' π.ker)]
  change d * i (k (π (x*g))) 1 = d * i (k (π x)) 1 * i (k (π g)) (q x)
  rw [hk, map_mul i, Pi.mul_apply, hi', one_mul, mul_assoc]

/-- Count primitives with fixed evaluation at u. For each two-cocycle one
coordinate is free; evaluation of every primitive belongs to the fixed space.
Translating by a lift of an arbitrary vector accounts for this restriction. -/
lemma upper [Finite W] [Finite V] [Finite F] (hp : p.Prime) (hw : IsPGroup p W)
    (he : ∀ z : F, z ^ p = 1) (hπ : Function.Surjective π) (hu : Nat.card π.ker = p)
    (hz : π.ker ≤ center W) (hr : ∀ g ∈ π.ker, ρ g = 1) (a : π.ker) (ha : a ≠ 1)
    (hfix : Nat.card (fixed (action (hz a.property) (hr _ a.property))) ≤ Nat.card F)
    (b : Z → V → V → F) (hinj : Function.Injective b)
    (hb : ∀ z (x y t : W), b z (π x) (π y) * b z (π (x*y)) (π t) =
      ρ x (b z (π y) (π t)) * b z (π x) (π (y*t))) :
    Nat.card Z * Nat.card F ≤ Nat.card F ^ Nat.card V * Nat.card (fixed ρ) := by
  let θ := action (hz a.property) (hr _ a.property)
  obtain ⟨hlo,hs⟩ := bound hp hw he hu hz hr a ha
  obtain ⟨i,hi,hi'⟩ := hs hfix
  have hcard : Nat.card (fixed θ) = Nat.card F := le_antisymm hfix hlo
  have hc : Nat.card (cochains ρ a.val) = Nat.card F ^ Nat.card V := by
    rw [Nat.card_congr (Equiv.ofBijective i hi), Nat.card_fun,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv, hcard]
  choose k hk hk1 hk2 using fun z => columns hπ (MonoidHom.mem_ker.mp a.property)
    (hz a.property) (hr _ a.property) (b z) (hb z)
  choose f hf hf' using fun (z : Z) (d : fixed θ) =>
    primitive hπ (hz a.property) (hr _ a.property) (k z) (hk2 z) i hi hi' d
  have hval (z : Z) (d : fixed θ) : (f z d).val a.val ∈ fixed ρ := by
    intro g
    rw [← action_eval (hz a.property) (hr _ a.property) g, hf', coe_mul,
      Pi.mul_apply, hk1, mul_one]
  choose lift hl _ using fun m : F =>
    lift_fixed hp hu hz hr a ha 1 (by intro w _ h; simpa using h) m (he m) (by simp)
  let j : (Z × fixed θ) × F → (cochains ρ a.val × fixed ρ) × F :=
    fun ⟨⟨z,d⟩,m⟩ => ((f z d * lift m, ⟨(f z d).val a.val, hval z d⟩), b z 1 1)
  have hj : Function.Injective j := by
    rintro ⟨⟨z,d⟩,m⟩ ⟨⟨w,e⟩,n⟩ h
    have hmul : f z d * lift m = f w e * lift n :=
      congrArg (fun v => v.1.1) h
    have hev : (f z d).val a.val = (f w e).val a.val :=
      congrArg (fun v => v.1.2.val) h
    have hc0 : b z 1 1 = b w 1 1 := congrArg Prod.snd h
    have hmn : m = n := by
      have hv := congrArg (ev ρ a.val) hmul
      rw [map_mul, map_mul] at hv
      change (f z d).val a.val * (lift m).val a.val =
        (f w e).val a.val * (lift n).val a.val at hv
      rw [hl, hl, hev] at hv
      exact mul_left_cancel hv
    subst n
    have hfe := mul_right_cancel hmul
    have hde : d = e := (hf z d).symm.trans ((congrArg (fun l => i l 1) hfe).trans (hf w e))
    have hzw : z = w := by
      apply hinj
      funext r s
      obtain ⟨x,rfl⟩ := hπ r
      obtain ⟨g,rfl⟩ := hπ s
      have hke : k z (π g) = k w (π g) := by
        apply mul_left_cancel (a := f z d)
        rw [← hf', hfe, hf']
      have hh := congrArg (fun l : cochains ρ a.val => l.val x) hke
      rw [hk, hk, hc0] at hh
      exact div_left_injective hh
    rw [hzw, hde]
  have h := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, hcard, hc] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

end Balance

/-- The upper-bound direction of §4 (4), for V = P/N and central line N/M. -/
theorem balancedTwo [Finite P] [Finite V] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsNormalMax p M)
    (heq : Nat.card (full M) = Nat.card M)
    (q : P →* V) (hq : Function.Surjective q) (hle : M ≤ q.ker)
    (hc : q.ker ≤ centralizer (M : Set P)) (hi : Nat.card q.ker = p * Nat.card M)
    (hcent : ∀ x ∈ q.ker, ∀ y : P, x * y * x⁻¹ * y⁻¹ ∈ M) :
    Nat.card (two q M) * Nat.card M ≤ Nat.card M ^ Nat.card V * Nat.card (center P) := by
  have : M.Normal := hm.2
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun x y => Subtype.ext (hm.1.1.1 _ x.property _ y.property) }
  let r := QuotientGroup.mk' M
  let π := QuotientGroup.lift M q hle
  have hπ : Function.Surjective π := fun v => by
    obtain ⟨x,hx⟩ := hq v
    exact ⟨r x,hx⟩
  have hu : Nat.card π.ker = p := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := M))
    rw [← Line31.comap_card]
    exact hi
  have hz : π.ker ≤ center (P ⧸ M) := by
    intro g h
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M g
    apply mem_center_iff.mpr
    intro t
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M t
    have eq : r (x*y*x⁻¹*y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hcent x h y)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at eq
    exact eq.symm
  have ht (g : P) (h : g ∈ q.ker) : (MulAut.conjNormal g : MulAut M) = 1 :=
    MulEquiv.ext fun m => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (hc h _ m.property).symm)
  let ρ : (P ⧸ M) →* MulAut M := QuotientGroup.lift M MulAut.conjNormal
    (fun g h => ht g (hle h))
  have hr (g : P ⧸ M) (h : g ∈ π.ker) : ρ g = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M g
    exact ht x h
  have : Nontrivial π.ker := Finite.one_lt_card_iff_nontrivial.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨a,ha⟩ := exists_ne (1 : π.ker)
  let θ := Line31.Cyc.action (hz a.property) (hr _ a.property)
  have hfix : Nat.card (Line31.Cyc.fixed θ) ≤ Nat.card M := by
    rw [fullEq hm.2] at heq
    refine le_trans ?_ heq.le
    refine Line31.cocycle_count hm.2 le_rfl (fun f : Line31.Cyc.fixed θ => f.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun f => f.val.property.1) ?_
    intro f x y
    have hf : f.val.val (r x * r y) / ρ (r x) (f.val.val (r y)) = f.val.val (r x) :=
      congrFun (congrArg (Line31.Cyc.cochains ρ a.val).subtype (f.property (r y))) (r x)
    rw [map_mul]
    exact congrArg M.subtype (div_eq_iff_eq_mul.mp hf)
  have hb (z : two q M) (x y t : P ⧸ M) :
      z.val (π x) (π y) * z.val (π (x*y)) (π t) =
        ρ x (z.val (π y) (π t)) * z.val (π x) (π (y*t)) := by
    obtain ⟨i,rfl⟩ := QuotientGroup.mk'_surjective M x
    obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective M t
    rw [← map_mul, ← map_mul]
    exact Subtype.ext (z.property i j l)
  have hf : Nat.card (Line31.Cyc.fixed ρ) ≤ Nat.card (center P) := by
    let incl : Line31.Cyc.fixed ρ → center P := fun m =>
      ⟨m.val.val, mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp
        (show x * m.val.val * x⁻¹ = m.val.val from congrArg M.subtype (m.property (r x)))⟩
    exact Nat.card_le_card_of_injective incl fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (center P).subtype e))
  exact (Balance.upper hp (hg.to_quotient M) (fun z => Subtype.ext (hm.1.1.2 _ z.property))
    hπ hu hz hr a ha hfix (fun z : two q M => z.val) (fun _ _ e => Subtype.ext e) hb).trans
      (Nat.mul_le_mul_left _ hf)

abbrev trivialCocycles (V B : Type) [Group V] [AddCommGroup B] :=
  {u : V → V → B // ∀ x y z : V, u x y + u (x*y) z = u y z + u x (y*z)}

/-- Integral proof of e ≥ d. The universal coboundary `e_x + e_y - e_(xy)`
spans a full-rank lattice: its sum over y is `|V| e_x`. Independent values on
a lattice basis therefore give at least `|B|^|V|` distinct 2-cocycles. -/
theorem trivialCount (V B : Type) [Group V] [AddCommGroup B] [Finite V] [Finite B] :
    Nat.card B ^ Nat.card V ≤ Nat.card (trivialCocycles V B) := by
  classical
  let _ := Fintype.ofFinite V
  let e (x : V) : V → ℤ := Pi.single x 1
  let d (x y : V) := e x + e y - e (x*y)
  let W := Submodule.span ℤ (Set.range (fun z : V × V => d z.1 z.2))
  have hd (x y : V) : d x y ∈ W := Submodule.subset_span ⟨(x,y),rfl⟩
  let D (x y : V) : W := ⟨d x y,hd x y⟩
  have hD (x y z : V) : D x y + D (x*y) z = D y z + D x (y*z) := by
    apply Subtype.ext
    change d x y + d (x*y) z = d y z + d x (y*z)
    simp only [d,mul_assoc]
    abel
  have he (x : V) : (Fintype.card V : ℤ) • e x ∈ W := by
    have h : ∑ y : V, d x y ∈ W := W.sum_mem (fun y _ => hd x y)
    have hs : (∑ y : V, e (x*y)) = ∑ y : V, e y := Equiv.sum_comp (Equiv.mulLeft x) e
    simp only [d,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,add_sub_cancel_right,
      Finset.sum_const,Finset.card_univ] at h
    simpa using h
  have hall (u : V → ℤ) : (Fintype.card V : ℤ) • u ∈ W := by
    have h : ∑ x : V, (u x) • ((Fintype.card V : ℤ) • e x) ∈ W :=
      W.sum_mem (fun x _ => W.smul_mem _ (he x))
    have eq : (∑ x : V, (u x) • ((Fintype.card V : ℤ) • e x)) = (Fintype.card V : ℤ) • u := by
      funext i
      simp [e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite,mul_comm]
    exact eq ▸ h
  let j : (V → ℤ) →ₗ[ℤ] W :=
    LinearMap.codRestrict W ((Fintype.card V : ℤ) • LinearMap.id) hall
  have hj : Function.Injective j := fun _ _ h =>
    smul_right_injective (V → ℤ) (show (Fintype.card V : ℤ) ≠ 0 by positivity)
      (congrArg Subtype.val h)
  have bound := LinearMap.finrank_le_finrank_of_injective hj
  rw [Module.finrank_pi] at bound
  let phi : (W →ₗ[ℤ] B) → trivialCocycles V B := fun f =>
    ⟨fun x y => f (D x y),fun x y z => by rw [← map_add,hD,map_add]⟩
  have inj : Function.Injective phi := by
    intro f g h
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hv
      exact congrArg (fun u : trivialCocycles V B => u.val x y) h
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add x y hx hy ih1 ih2 =>
      change f (⟨x,hx⟩ + ⟨y,hy⟩) = g (⟨x,hx⟩ + ⟨y,hy⟩)
      rw [map_add,map_add,ih1,ih2]
    | smul a x hx ih =>
      change f (a • (⟨x,hx⟩ : W)) = g (a • (⟨x,hx⟩ : W))
      rw [map_smul,map_smul,ih]
  apply le_trans _ (Nat.card_le_card_of_injective phi inj)
  let b := Module.finBasis ℤ W
  have hcard := Nat.card_congr (b.constr (M' := B) ℤ).toEquiv
  rw [← hcard,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := V)]
  exact Nat.pow_le_pow_right Nat.card_pos bound

theorem trivialTwo [Finite P] [Finite V]
    (hz : ZElem p P) (q : P →* V) :
    Nat.card (center P) ^ Nat.card V ≤ Nat.card (two q (center P)) := by
  let _ := commOfElementary (centerElementary hz)
  let g : trivialCocycles V (Additive (center P)) → two q (center P) := fun u =>
    ⟨fun x y => Additive.toMul (u.val x y),fun x y z => by
      rw [map_mul,map_mul,mem_center_iff.mp (Additive.toMul (u.val (q y) (q z))).property,
        mul_inv_cancel_right]
      exact congrArg (fun w => (Additive.toMul w : center P).val) (u.property (q x) (q y) (q z))⟩
  have hi : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    funext i j
    exact Additive.toMul.injective (congrArg (fun w : two q (center P) => w.val i j) h)
  rw [Nat.card_congr (Additive.ofMul (α := center P))]
  exact (trivialCount V _).trans (Nat.card_le_card_of_injective _ hi)

theorem actionEq {M : Subgroup P} {q : P →* V}
    (hc : q.ker ≤ centralizer (M : Set P)) {x y m : P} (hm : m ∈ M)
    (he : q x = q y) : x * m * x⁻¹ = y * m * y⁻¹ := by
  have hk : y⁻¹ * x ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  have h := mem_centralizer_iff.mp (hc hk) m hm
  calc
    _ = y * (y⁻¹ * x * m) * x⁻¹ := by group
    _ = _ := by rw [← h]; group

theorem boundary (q : P →* V) (hq : Function.Surjective q) {M : Subgroup P}
    (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hc : q.ker ≤ centralizer (M : Set P)) :
    ∃ d : (V → M) →* (V → V → M), ∀ (u : V → M) (x y : P),
      (d u (q x) (q y) : P) =
        u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ := by
  choose s hs using hq
  let t (i : V) : MulAut M := MulAut.conjNormal (s i)
  let d (u : V → M) (i j : V) := u i * t i (u j) * (u (i*j))⁻¹
  have hcomm (a b : M) : a*b=b*a := Subtype.ext (hab _ a.property _ b.property)
  have hm (u v : V → M) : d (u*v) = d u * d v := by
    funext i j
    simp only [d,Pi.mul_apply,map_mul,mul_inv_rev]
    have : Std.Commutative (fun a b : M => a*b) := ⟨hcomm⟩
    ac_rfl
  refine ⟨{toFun := d, map_one' := by ext i j; simp [d], map_mul' := hm},?_⟩
  intro u x y
  change (u (q x) : P) * (s (q x) * (u (q y) : P) * (s (q x))⁻¹) *
    (u (q x * q y) : P)⁻¹ = _
  rw [actionEq hc (u _).property (hs (q x)), map_mul]

theorem boundaryCount [Finite P] [Finite V] (q : P →* V) (hq : Function.Surjective q)
    {M : Subgroup P} (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hc : q.ker ≤ centralizer (M : Set P)) :
    ∃ B : Subgroup (V → V → M),
      Nat.card M ^ Nat.card V = Nat.card B * Nat.card (one q M) ∧
      ∀ b : B, ∃ u : V → M, ∀ x y : P, (b.val (q x) (q y) : P) =
        u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ := by
  obtain ⟨d,hd⟩ := boundary q hq hn hab hc
  have hk : Nat.card d.ker = Nat.card (one q M) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro u
    change d u = 1 ↔ _
    constructor
    · intro e x y
      have h := hd u x y
      rw [e] at h
      exact (mul_inv_eq_one.mp h.symm).symm
    · intro e
      funext i j
      obtain ⟨x,rfl⟩ := hq i
      obtain ⟨y,rfl⟩ := hq j
      apply Subtype.ext
      rw [hd,e x y,mul_inv_cancel]
      rfl
  refine ⟨d.range,?_,?_⟩
  · rw [← hk,rangeCount,Nat.card_fun]
  · rintro ⟨_,u,rfl⟩
    exact ⟨u,hd u⟩

theorem liftedBoundary (q : P →* V) (hq : Function.Surjective q)
    {M : Subgroup P} (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hc : q.ker ≤ centralizer (M : Set P)) (u : V → M) :
    ∃ c : two q M, ∀ x y : P, (c.val (q x) (q y) : P) =
      u (q x) * (x * (u (q y) : P) * x⁻¹) * (u (q (x*y)) : P)⁻¹ := by
  obtain ⟨d,hd⟩ := boundary q hq hn hab hc
  refine ⟨⟨d u, ?_⟩,hd u⟩
  intro x y z
  rw [hd u x y,hd u (x*y) z,hd u x (y*z),← mul_assoc (x * _ * x⁻¹),
    ← mul_assoc (x * _ * x⁻¹),
    hab _ (hn.conj_mem _ (d u (q y) (q z)).property x) _ (u _).property,hd u y z,mul_assoc x y z]
  group

theorem multiplyTwo {q : P →* V} {M S : Subgroup P} (hn : M.Normal)
    (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x) (hk : S ≤ M) (c : two q M) (b : two q S) :
    ∃ e : two q M, ∀ i j, (e.val i j : P) = c.val i j * (b.val i j : P) := by
  let e (i j : V) : M := ⟨(c.val i j : P) * (b.val i j : P),M.mul_mem (c.val i j).property
    (hk (b.val i j).property)⟩
  refine ⟨⟨e,?_⟩,fun _ _ => rfl⟩
  intro x y z
  simp only [e]
  rw [mul_assoc (c.val (q x) (q y) : P),← mul_assoc (b.val (q x) (q y) : P),
    hab _ (hk (b.val _ _).property) _ (c.val _ _).property,
    mul_assoc (c.val (q (x*y)) (q z) : P),← mul_assoc,c.property,b.property]
  have h := hab _ (c.val (q x) (q (y*z))).property _
    (hn.conj_mem _ (hk (b.val (q y) (q z)).property) x)
  rw [mul_assoc (x * _ * x⁻¹),← mul_assoc (c.val (q x) (q (y*z)) : P),h]
  group

/-- The kernel/image count in the coefficient sequence ker f → M → f(M).
Lift a 1-cochain with values in f(M) to M, and take its coboundary modulo
2-cocycles in ker f. The kernel consists of crossed homomorphisms. -/
theorem cochainProjection [Finite P] [Finite V] {A : Type} [Group A] [Finite A]
    (f : P →* A) (r : A →* V) (hq : Function.Surjective (r.comp f))
    {M : Subgroup P} (hn : M.Normal) (hab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hk : f.ker ≤ M) (hc : (r.comp f).ker ≤ centralizer (M : Set P))
    (ha : r.ker ≤ centralizer (M.map f : Set A)) :
    Nat.card (M.map f) ^ Nat.card V * Nat.card (two (r.comp f) f.ker) ≤
      Nat.card (two (r.comp f) M) * Nat.card (one r (M.map f)) := by
  let q := r.comp f
  let F := M.map f
  have hr : Function.Surjective r := fun i => by
    obtain ⟨x,hx⟩ := hq i
    exact ⟨f x,hx⟩
  have hfn : F.Normal := by
    constructor
    rintro _ ⟨m,hm,rfl⟩ a
    obtain ⟨x,hx⟩ := hq (r a)
    rw [← actionEq ha (mem_map_of_mem f hm) (show r (f x) = r a from hx)]
    exact ⟨x*m*x⁻¹, hn.conj_mem _ hm x, by rw [map_mul,map_mul,map_inv]⟩
  have hfab : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_mul,← map_mul,hab _ hx _ hy]
  obtain ⟨B,hB,hrep⟩ := boundaryCount r hr hfn hfab ha
  have lift (b : B) : ∃ c : two q M, ∀ i j, f (c.val i j) = b.val i j := by
    obtain ⟨u,hu⟩ := hrep b
    choose m hm he using fun i => mem_map.mp (u i).property
    let w : V → M := fun i => ⟨m i,hm i⟩
    obtain ⟨c,hc'⟩ := liftedBoundary q hq hn hab hc w
    refine ⟨c,?_⟩
    intro i j
    obtain ⟨x,hx⟩ := hq i
    obtain ⟨y,hy⟩ := hq j
    rw [← show q x = i from hx,← show q y = j from hy,hc']
    simp only [map_mul,map_inv,w,he,q,MonoidHom.comp_apply,hu]
  choose lift hl using lift
  choose combine he using fun (b : B) (u : two q f.ker) => multiplyTwo hn hab hk (lift b) u
  let g : B × two q f.ker → two q M := fun z => combine z.1 z.2
  have hi : Function.Injective g := by
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    have eq (i j : V) : (lift b).val i j * (u.val i j : P) =
        (lift c).val i j * (v.val i j : P) := by
      rw [← he,← he]
      exact congrArg (fun z : two q M => (z.val i j : P)) h
    have bc : b = c := by
      apply Subtype.ext
      funext i j
      apply Subtype.ext
      have e := congrArg f (eq i j)
      rw [map_mul,map_mul,hl,hl,MonoidHom.mem_ker.mp (u.val i j).property,
        MonoidHom.mem_ker.mp (v.val i j).property,mul_one,mul_one] at e
      exact e
    subst c
    have uv : u = v := Subtype.ext (funext fun i => funext fun j =>
      Subtype.ext (mul_left_cancel (eq i j)))
    rw [uv]
  have h := Nat.card_le_card_of_injective g hi
  rw [Nat.card_prod] at h
  rw [hB,mul_right_comm]
  exact Nat.mul_le_mul_right _ h

theorem shiftInjection [Finite P] {D F : Subgroup P} [D.Normal] (hf : F ≤ D) :
    Nat.card (one (QuotientGroup.mk' D) F) ≤ Nat.card (shifts D F hf) := by
  let q := QuotientGroup.mk' D
  have ht (f : one q F) (x : P) : q (f.val (q x)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hf (f.val _).property)
  let sh (f : one q F) : MulAut P :=
    { toFun := fun x => (f.val (q x) : P) * x
      invFun := fun x => (f.val (q x) : P)⁻¹ * x
      left_inv := by intro x; simp only [map_mul,ht,one_mul,inv_mul_cancel_left]
      right_inv := by intro x; simp only [map_mul,map_inv,ht,inv_one,one_mul,mul_inv_cancel_left]
      map_mul' := by
        intro x y
        rw [f.property]
        group }
  have hmem (f : one q F) : sh f ∈ shifts D F hf := by
    constructor
    · intro x hx
      have h1 : (f.val (q 1) : P) = 1 := by
        have h : (f.val (q 1) : P) = (f.val (q 1) : P) * (f.val (q 1) : P) := by
          simpa only [one_mul,inv_one,mul_one] using f.property 1 1
        exact mul_left_cancel ((mul_one _).trans h) |>.symm
      change (f.val (q x) : P) * x = x
      rw [show q x = q 1 by rw [map_one]; exact (QuotientGroup.eq_one_iff _).mpr hx,h1,one_mul]
    · intro x
      change (f.val (q x) : P) * x * x⁻¹ ∈ F
      rw [mul_inv_cancel_right]
      exact (f.val _).property
  apply Nat.card_le_card_of_injective (fun f => ⟨sh f,hmem f⟩)
  intro f g e
  apply Subtype.ext
  funext w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D w
  have h : sh f = sh g := congrArg Subtype.val e
  exact Subtype.ext (mul_right_cancel (b := x) (DFunLike.congr_fun h x))

/-- Cancellation in the two exact sequences. With F = M/S this reads
|Z¹(V,F)| ≥ |F|, i.e. dim H¹(V,F) ≥ dim F^V. -/
theorem cancelCochains {s m f t u v w : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hms : f * s = m) (hu : u * m ≤ m ^ t * s) (hv : s ^ t ≤ v)
    (hw : f ^ t * v ≤ u * w) : f ≤ w := by
  have h1 : m ^ t ≤ u * w := by
    calc
      _ = f ^ t * s ^ t := by rw [← hms,mul_pow]
      _ ≤ _ := (Nat.mul_le_mul_left _ hv).trans hw
  have h2 : m ^ t * m ≤ m ^ t * (s * w) := by
    calc
      _ ≤ u * w * m := Nat.mul_le_mul_right _ h1
      _ = u * m * w := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu
  have h3 := Nat.le_of_mul_le_mul_left h2 (pow_pos hm t)
  rw [← hms,mul_comm s] at h3
  exact Nat.le_of_mul_le_mul_right h3 hs

theorem ontoQuotient {A : Type} [Group A] (f : P →* A) {D : Subgroup A}
    [D.Normal] (ht : f.range ⊔ D = ⊤) :
    Function.Surjective ((QuotientGroup.mk' D).comp f) := by
  intro w
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D w
  obtain ⟨_,⟨x,rfl⟩,d,hd,rfl⟩ := mem_sup_of_normal_right.mp
    (show a ∈ f.range ⊔ D by rw [ht]; exact mem_top _)
  exact ⟨x, QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hd)⟩

theorem cocycleLower [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsNormalMax p M)
    (hd : IsNormalMax p (full M)) (hi : Nat.card (upstairs M) = p * Nat.card M)
    (ht : inner P ⊔ full M = ⊤) (hf : M.map MulAut.conj ≤ full M) :
    Nat.card (M.map MulAut.conj) ≤ Nat.card (shifts (full M) (M.map MulAut.conj) hf) := by
  have : (full M).Normal := hd.2
  let r := QuotientGroup.mk' (full M)
  let q := r.comp (MulAut.conj : P →* MulAut P)
  have hq : Function.Surjective q := ontoQuotient MulAut.conj ht
  have hk : q.ker = upstairs M := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hc : q.ker ≤ centralizer (M : Set P) := hk.le.trans (upstairsLe M)
  have hle : center P ≤ M := centerInMax hp he.1 hz hm.1
  have hker : (MulAut.conj : P →* MulAut P).ker ≤ M := (conjKernel P).le.trans hle
  have hcount := imageCount MulAut.conj hker
  rw [conjKernel] at hcount
  have heq : Nat.card (full M) = Nat.card M := by rw [hd.1.2,he.2.2.2,hm.1.2]
  have hu := balancedTwo hp he.1 hm heq q hq ((innerMax hm).trans hk.ge) hc (hk ▸ hi)
    (fun x hx => (show x ∈ upstairs M from hk.le hx).2)
  have ha : r.ker ≤ centralizer (M.map MulAut.conj : Set (MulAut P)) := by
    rw [show r.ker = full M from QuotientGroup.ker_mk' _]
    exact fun x hx => mem_centralizer_iff.mpr fun y hy => hd.1.1.1 _ (hf hy) _ hx
  have hw := cochainProjection MulAut.conj r hq hm.2 hm.1.1.1 hker hc ha
  rw [conjKernel] at hw
  exact (cancelCochains Nat.card_pos Nat.card_pos hcount hu
    (trivialTwo hz q) hw).trans (shiftInjection hf)

end Cochains

theorem dropIndex [Finite P] (hp : p.Prime) (hg : IsPGroup p (MulAut P))
    {D : Subgroup (MulAut P)} (hr : p < Nat.card (center P))
    (h : Nat.card (MulAut P) * p = (inner P ⊔ D).index * Nat.card P)
    (hdrop : Nat.card (MulAut P) < Nat.card P) :
    inner P ⊔ D = ⊤ ∧ inner P ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : (inner P ⊔ D).index < p := Nat.lt_of_mul_lt_mul_right (a := Nat.card P) (by
    rw [← h,mul_comm p]; exact Nat.mul_lt_mul_of_pos_right hdrop hp.pos)
  obtain ⟨n,hn⟩ := hg.index (inner P ⊔ D)
  have h0 : n = 0 := by
    by_contra hne
    exact hi.not_ge (by rw [hn]; exact Nat.le_self_pow hne p)
  rw [h0,pow_zero] at hn
  refine ⟨index_eq_one.mp hn,fun he => ?_⟩
  rw [hn,one_mul] at h
  have e := innerCount P
  rw [he,card_top] at e
  exact hr.ne (Nat.mul_left_cancel (Nat.card_pos (α := MulAut P)) (h.trans e.symm))

end BigOrder31

open BigOrder31

theorem noDrop_bigCentralizer [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (_hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P)) :
    Nat.card P ≤ Nat.card (MulAut P) := by
  have : M.Normal := hM.2
  obtain ⟨hd,hi,hprod⟩ := bigData hp hE hz hM (characteristicMax hM hu) hc
  by_contra! hdrop
  obtain ⟨ht,hproper⟩ := dropIndex hp hE.2.1 hr hprod hdrop
  have hzM := centerInMax hp hE.1 hz hM.1
  have hf : M.map MulAut.conj ≤ full M := map_le_iff_le_comap.mpr (innerMax hM)
  have h1 := allShifts hp hE.1 hz hzM hc ht
  have h2 := cocycleLower hp hE hz hM hd hi ht hf
  have h3 := shiftBudget hp hEA hSA hzA hd (innerNormal P) hproper ht hf
    (map_le_range MulAut.conj M)
  have h4 := imageCount MulAut.conj ((conjKernel P).le.trans hzM)
  rw [conjKernel,mul_comm] at h4
  have h5 := (Nat.mul_le_mul h1 h2).trans h3
  rw [hd.1.2,hE.2.2.2,← hM.1.2,← h4] at h5
  have h6 := Nat.le_of_mul_le_mul_right h5 (Nat.card_pos (α := M.map MulAut.conj))
  have hz1 := hp.one_lt.trans hr
  exact (Nat.pow_lt_pow_right hz1 (show 1 < 2 by decide)).not_ge (by simpa using h6)

end PG
end MO27861Skel
