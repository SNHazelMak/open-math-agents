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

namespace Above30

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

def fixedPart (M : Subgroup P) (x : P) : Subgroup M :=
  (centralizer ({x} : Set P)).subgroupOf M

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

lemma norm_mul (hM : IsElemAb p M) (hn : M.Normal) (x : P) (n : ℕ)
    {a b : P} (ha : a ∈ M) (hb : b ∈ M) :
    (x ^ n)⁻¹ * (x * (a * b)) ^ n =
      ((x ^ n)⁻¹ * (x * a) ^ n) * ((x ^ n)⁻¹ * (x * b) ^ n) := by
  have aux (k : ℕ) (u : P) :
      (x ^ (k+1))⁻¹ * (x*u) ^ (k+1) =
        MulAut.conj ((x ^ k)⁻¹) u * ((x ^ k)⁻¹ * (x*u)^k) := by
    rw [pow_succ', pow_succ' (x*u), MulAut.conj_apply, inv_inv, mul_inv_rev,
      mul_assoc, mul_assoc x u, inv_mul_cancel_left, mul_assoc _ (x^k),
      mul_inv_cancel_left, mul_assoc]
  have mem (k : ℕ) : (x ^ k)⁻¹ * (x * a) ^ k ∈ M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [aux]
      exact M.mul_mem (hn.conj_mem a ha _) ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aux, aux n a, aux n b, ih, map_mul, mul_assoc, ← mul_assoc _ ((x ^ n)⁻¹ * (x*a)^n),
      hM.1 _ (show MulAut.conj ((x ^ n)⁻¹) b ∈ M from hn.conj_mem b hb _) _ (mem n)]
    simp only [mul_assoc]

/-- Vanishing of cyclic H¹ for a free module: two lifts killed by p differ by a
principal cocycle (kernel of norm = image of x-1). -/
lemma norm_conjugacy [Finite P] (_hp : p.Prime) (hM : IsElemAb p M) (hn : M.Normal)
    {x : P} (hx : x ^ p = 1) (hf : NormOnto p M x)
    {y : P} (hy : y ^ p = 1) (hxy : x⁻¹ * y ∈ M) :
    ∃ m ∈ M, MulAut.conj m x = y := by
  let N : M →* P :=
    { toFun := fun m => (x * m.val) ^ p
      map_one' := by simp [hx]
      map_mul' := fun a b => by
        simpa only [hx, inv_one, one_mul, coe_mul] using norm_mul hM hn x p a.property b.property }
  let F : M →* M :=
    { toFun := fun m => ⟨x⁻¹ * MulAut.conj m.val x, by
        rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
        simpa only [inv_inv] using M.mul_mem (hn.conj_mem _ m.property x⁻¹)
          (M.inv_mem m.property)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        change x⁻¹ * MulAut.conj (a.val * b.val) x =
          (x⁻¹ * MulAut.conj a.val x) * (x⁻¹ * MulAut.conj b.val x)
        have hm : x⁻¹ * MulAut.conj b.val x ∈ M := by
          rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
          simpa only [inv_inv] using M.mul_mem (hn.conj_mem _ b.property x⁻¹)
            (M.inv_mem b.property)
        rw [map_mul, MulAut.mul_apply, mul_assoc,
          ← show MulAut.conj a.val (x⁻¹ * MulAut.conj b.val x) =
            x⁻¹ * MulAut.conj b.val x from
              mul_inv_eq_iff_eq_mul.mpr (hM.1 _ a.property _ hm),
          ← map_mul, mul_inv_cancel_left] }
  have sub : F.range ≤ N.ker := by
    rintro _ ⟨m, rfl⟩
    change (x * (x⁻¹ * MulAut.conj m.val x)) ^ p = 1
    rw [mul_inv_cancel_left, ← map_pow, hx, map_one]
  have le : Nat.card F.ker ≤ Nat.card N.range := by
    let j (m : F.ker) : N.range := ⟨m.val.val, by
      have he : x⁻¹ * MulAut.conj m.val.val x = 1 := congrArg Subtype.val
        (MonoidHom.mem_ker.mp m.property)
      rw [inv_mul_eq_one, eq_comm, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
      obtain ⟨a, ha, h⟩ := hf _ m.val.property he.symm
      exact ⟨⟨a, ha⟩, h⟩⟩
    exact Nat.card_le_card_of_injective j fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : N.range => z.val) e))
  have eq : F.range = N.ker := by
    apply eq_of_le_of_card_ge sub
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := F.ker))
    exact (Nat.mul_le_mul_right (Nat.card N.ker) le).trans (by
      rw [← index_ker, index_mul_card, Nat.mul_comm, ← index_ker, index_mul_card])
  have hy' : (⟨_, hxy⟩ : M) ∈ F.range := by
    rw [eq]
    change (x * (x⁻¹ * y)) ^ p = 1
    rw [mul_inv_cancel_left, hy]
  obtain ⟨m, hm⟩ := hy'
  exact ⟨_, m.property, mul_left_cancel (show x⁻¹ * MulAut.conj m.val x = x⁻¹ * y
    from congrArg Subtype.val hm)⟩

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

lemma shift_max [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    IsMaximum p (shifts M) :=
  ⟨shift_elem hM.1.1, by rw [shift_card hp hE hM hC, hM.1.2, hE.2.2.2]⟩

lemma free_off_line [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    ∃ T : Subgroup P, M ≤ T ∧ Nat.card T = p * Nat.card M ∧ T ≤ centralizer (M : Set P) ∧
      ∀ x : P, x ∉ T → x ^ p ∈ M → NormOnto p M x := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hz, ht⟩ := big_line hp hE.1 hC
  exact ⟨U.comap (QuotientGroup.mk' M), QuotientGroup.le_comap_mk' M _,
    by rw [comap_card, hu], ht,
    (central_extension hp hE.1 hM.1.1 hM.2 le_rfl U hu hz ht).2 (shift_card hp hE hM hC)⟩

lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]

lemma inner_comm {x : P} {a : MulAut P} (hz : x⁻¹ * a x ∈ center P) :
    a * MulAut.conj x = MulAut.conj x * a := by
  apply MulEquiv.ext
  intro y
  have h : a x * a y = x * a y * (x⁻¹ * a x) := by
    rw [mul_assoc, mem_center_iff.mp hz (a y), ← mul_assoc, mul_inv_cancel_left]
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  rw [h, mul_assoc, mul_assoc (x⁻¹), mul_inv_cancel, mul_one]

lemma top_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {N : Subgroup P} [N.Normal] [B.Normal] (hb : B < N) :
    ∃ (J : Subgroup P) (_ : J.Normal) (U : Subgroup (P ⧸ J)),
      B ≤ J ∧ Nat.card U = p ∧ U ≤ center (P ⧸ J) ∧ U.comap (QuotientGroup.mk' J) = N := by
  let s := {K : Subgroup P | K.Normal ∧ B ≤ K ∧ K < N}
  obtain ⟨J, ⟨hj, hbj, hjn⟩, hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨B, inferInstance, le_rfl, hb⟩
  let q := QuotientGroup.mk' J
  have : (N.map q).Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective J)
  have hne : N.map q ≠ ⊥ := by
    intro h
    apply hjn.not_ge
    intro x hx
    exact (QuotientGroup.eq_one_iff x).mp (mem_bot.mp (h ▸
      (show q x ∈ N.map q from mem_map_of_mem q hx)))
  obtain ⟨U, hu, hc, hz⟩ := central_line hp (hP.to_quotient J) hne
  have : U.Normal := by
    constructor
    intro u h g
    rw [mem_center_iff.mp (hz h) g, mul_inv_cancel_right]
    exact h
  have hle : U.comap q ≤ N := (comap_mono hu).trans
    ((QuotientGroup.comap_map_mk' J N).trans (sup_eq_right.mpr hjn.le)).le
  refine ⟨J, hj, U, hbj, hc, hz, hle.eq_or_lt.resolve_right ?_⟩
  intro hlt
  have hju : J ≤ U.comap q := QuotientGroup.le_comap_mk' J U
  have hle' : U.comap q ≤ J := hmax ⟨inferInstance, hbj.trans hju, hlt⟩ hju
  have he : U = ⊥ := by
    apply eq_bot_iff.mpr
    intro u h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J u
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hle' h))
  exact hp.ne_one (by rw [← hc, he, card_bot])

lemma central_power_lift [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    ∃ t ∈ centralizer (M : Set P), t ∉ M ∧ t ^ p ∈ M ∧ t ^ p ∈ center P := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hz, ht⟩ := big_line hp hP hC
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨u, hne⟩ := exists_ne (1 : U)
  obtain ⟨t, he⟩ := QuotientGroup.mk'_surjective M u.val
  let q := QuotientGroup.mk' M
  have htu : q t ∈ U := he.symm ▸ u.property
  have htc := ht (show t ∈ U.comap q from htu)
  have htp : t ^ p ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (t^p) = 1
    rw [map_pow, show q t = u.val from he, ← hu]
    exact congrArg Subtype.val (show u ^ Nat.card U = 1 from pow_card_eq_one')
  refine ⟨t, htc, fun h => hne (Subtype.ext (he.symm.trans ((QuotientGroup.eq_one_iff _).mpr h))),
    htp, mem_center_iff.mpr ?_⟩
  intro g
  let m := t⁻¹ * MulAut.conj g t
  have hm : m ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (t⁻¹ * (g * t * g⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, mem_center_iff.mp (hz htu) (q g),
      mul_inv_cancel_right, inv_mul_cancel]
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj g (t ^ p) = t ^ p
  rw [map_pow, show MulAut.conj g t = t * m from (mul_inv_cancel_left t _).symm,
    (show Commute t m from (htc m hm).symm).mul_pow, hM.1.1.2 _ hm, mul_one]

/-- Multiplying D by the inner automorphisms from M costs at most |M ∩ B|
in the kernel, since D fixes B. -/
lemma compare_shifts [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hM : IsMaximum p M) (hB : IsMaximum p B)
    (D : Subgroup (MulAut P)) (hd : IsElemAb p D) (hb : D ≤ fixes B)
    (hc : ∀ m ∈ M, ∀ d ∈ D, Commute (MulAut.conj m) d) :
    Nat.card D ≤ Nat.card ↥(M ⊓ B) := by
  let f := (MulAut.conj.comp M.subtype).noncommCoprod D.subtype
    (fun m d => hc _ m.property _ d.property)
  have he : IsElemAb p f.range := by
    constructor
    · rintro _ ⟨⟨m, d⟩, rfl⟩ _ ⟨⟨n, e⟩, rfl⟩
      rw [← map_mul, ← map_mul]
      exact congrArg f (Prod.ext (Subtype.ext (hM.1.1 _ m.property _ n.property))
        (Subtype.ext (hd.1 _ d.property _ e.property)))
    · rintro _ ⟨⟨m, d⟩, rfl⟩
      have ha : (m, d) ^ p = 1 :=
        Prod.ext (Subtype.ext (hM.1.2 _ m.property)) (Subtype.ext (hd.2 _ d.property))
      rw [← map_pow, ha, map_one]
  have hr : Nat.card f.range ≤ Nat.card M := by
    rw [hM.2, ← hE.2.2.2]
    exact rank_bound hp hE.2.1 he
  have eq (k : f.ker) : k.val.2.val = (MulAut.conj k.val.1.val)⁻¹ :=
    (mul_eq_one_iff_inv_eq.mp (show MulAut.conj k.val.1.val * k.val.2.val = 1
      from k.property)).symm
  let i (k : f.ker) : ↥(M ⊓ B) := ⟨k.val.1.val, k.val.1.property, by
    have h : MulAut.conj k.val.1.val ∈ D := by
      rw [← inv_inv (MulAut.conj k.val.1.val), ← eq k]
      exact D.inv_mem k.val.2.property
    exact max_contains hp hE.1 hB (hM.1.2 _ k.val.1.property)
      ((inner_fixes _).mp (hb h))⟩
  have hi : Function.Injective i := by
    intro a b h
    have hab : a.val.1.val = b.val.1.val := congrArg (fun z : ↥(M ⊓ B) => z.val) h
    refine Subtype.ext (Prod.ext (Subtype.ext hab) (Subtype.ext ?_))
    rw [eq, eq, hab]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := M))
  refine le_trans ?_ (Nat.mul_le_mul hr (Nat.card_le_card_of_injective i hi))
  rw [← index_ker, index_mul_card, Nat.card_prod]

lemma commute_on_line [J.Normal] {U : Subgroup (P ⧸ J)}
    (hz : U ≤ center (P ⧸ J))
    (ht : U.comap (QuotientGroup.mk' J) ≤ centralizer (L : Set P))
    {m : P} (hm : m ∈ U.comap (QuotientGroup.mk' J))
    {d : MulAut P} (hd : d ∈ fixes J ⊓ onCosets L) :
    Commute (MulAut.conj m) d := by
  let q := QuotientGroup.mk' J
  have hmq : q m ∈ center (P ⧸ J) := hz hm
  apply MulEquiv.ext
  intro g
  have hj : g⁻¹ * MulAut.conj m g ∈ J := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g⁻¹ * (m * g * m⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, ← mem_center_iff.mp hmq,
      mul_inv_cancel_right, inv_mul_cancel]
  have hf : MulAut.conj m (g⁻¹ * d g) = g⁻¹ * d g :=
    mul_inv_eq_iff_eq_mul.mpr (ht hm _ (hd.2 g)).symm
  have hk := hd.1 _ hj
  rw [map_mul, map_inv] at hk hf
  rw [MulAut.mul_apply, MulAut.mul_apply]
  calc
    _ = MulAut.conj m g * (g⁻¹ * d g) := by rw [← hf, mul_inv_cancel_left]
    _ = g * (g⁻¹ * MulAut.conj m g) * (g⁻¹ * d g) := by rw [mul_inv_cancel_left]
    _ = g * (g⁻¹ * d g) * (g⁻¹ * MulAut.conj m g) := by
      rw [mul_assoc g, mul_assoc g, show g⁻¹ * MulAut.conj m g * (g⁻¹ * d g) =
          (g⁻¹ * d g) * (g⁻¹ * MulAut.conj m g) from
        (ht (QuotientGroup.le_comap_mk' J U hj) _ (hd.2 g)).symm]
    _ = _ := by rw [mul_inv_cancel_left, ← hk, mul_inv_cancel_left]

/-- A second normal maximum would make the intersection free on the
centralizing lift. This is impossible since the lift acts trivially there. -/
lemma large_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (_hS : SLeFrat p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hB : IsNormalMax p B) :
    B = M := by
  by_contra hne
  have : M.Normal := hM.2
  have : B.Normal := hB.2
  have hb : B < M ⊔ B := lt_of_le_of_ne le_sup_right fun he =>
    hne (eq_of_le_of_card_ge (show M ≤ B from le_sup_left.trans he.ge)
      (hB.1.2.trans hM.1.2.symm).le).symm
  obtain ⟨J, hj, U, hbj, hu, hz, hn⟩ := top_line hp hE.1 hb
  let L := M ⊓ B
  have hl : IsElemAb p L :=
    ⟨fun x hx y hy => hM.1.1.1 _ hx.1 _ hy.1, fun x hx => hM.1.1.2 x hx.1⟩
  have hlj : L ≤ J := inf_le_right.trans hbj
  have ht : U.comap (QuotientGroup.mk' J) ≤ centralizer (L : Set P) := by
    rw [hn]
    exact sup_le (fun _ hx _ hy => hM.1.1.1 _ hy.1 _ hx)
      (fun _ hx _ hy => hB.1.1.1 _ hy.2 _ hx)
  let D := fixes J ⊓ onCosets L
  have hd : IsElemAb p D := by
    have hs : D ≤ shifts L := fun _ h => ⟨fun _ hx => h.1 _ (hlj hx), h.2⟩
    exact ⟨fun _ ha _ hb' => (shift_elem hl).1 _ (hs ha) _ (hs hb'),
      fun _ ha => (shift_elem hl).2 _ (hs ha)⟩
  have hc : Nat.card D = Nat.card L := by
    refine le_antisymm (compare_shifts hp hE hM.1 hB.1 D hd
      (fun _ ha _ hx => ha.1 _ (hbj hx)) ?_)
      ((central_extension hp hE.1 hl inferInstance hlj U hu hz ht).1)
    exact fun _ hm _ ha => commute_on_line hz ht (hn.ge (mem_sup_left hm)) ha
  obtain ⟨t, htc, htm, htp, htz⟩ := central_power_lift hp hE.1 hM hC
  have htl : t ^ p ∈ L := ⟨htp, max_contains hp hE.1 hB.1 (hM.1.1.2 _ htp)
    (fun _ _ => mem_center_iff.mp htz _)⟩
  have htu : QuotientGroup.mk' J t ∉ U := by
    intro h
    obtain ⟨m, hm, b, hb', rfl⟩ := mem_sup_of_normal_right.mp (hn.le h)
    have hbc : b ∈ centralizer (M : Set P) :=
      (Subgroup.mul_mem_cancel_left _ (hC.le hm)).mp htc
    exact htm (M.mul_mem hm (max_contains hp hE.1 hM.1 (hB.1.1.2 b hb') hbc))
  obtain ⟨m, hm, he⟩ := (central_extension hp hE.1 hl inferInstance hlj U hu hz ht).2
    hc t htu htl 1 L.one_mem (Commute.one_right _)
  have hx : t * m ∈ centralizer (M : Set P) :=
    (centralizer (M : Set P)).mul_mem htc (hC.le hm.1)
  exact htm ((M.mul_mem_cancel_right hm.1).mp (max_contains hp hE.1 hM.1 he hx))

lemma shift_normal [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    (shifts M).Normal := by
  have hch : M.Characteristic := by
    refine characteristic_iff_map_eq.mpr fun a => large_unique hp hE hS hM hC ?_
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hM.2.map a.toMonoidHom a.surjective⟩
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
      rw [← map_mul, ← map_mul, hM.1.1.1 _ hm _ hn]
    · rintro _ ⟨m, hm, rfl⟩
      rw [← map_pow, hM.1.1.2 _ hm, map_one]
    · rw [card_map_of_injective a.injective, hM.1.2]
  have keep (a : MulAut P) {m : P} (hm : m ∈ M) : a m ∈ M :=
    characteristic_iff_le_comap.mp hch a hm
  constructor
  intro d hd a
  constructor
  · intro m hm
    rw [MulAut.mul_apply, MulAut.mul_apply, hd.1 _ (keep a⁻¹ hm), MulAut.apply_inv_self]
  · intro x
    simpa only [map_mul, map_inv, MulAut.mul_apply, MulAut.apply_inv_self] using
      keep a (hd.2 (a⁻¹ x))

lemma next_max [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    IsNormalMax p (shifts M) ∧ shifts M < centralizer (shifts M : Set (MulAut P)) := by
  have hd : IsNormalMax p (shifts M) :=
    ⟨shift_max hp hE hM hC, shift_normal hp hE hS hM hC⟩
  obtain ⟨B, hB, hBC⟩ := hBA
  exact ⟨hd, by rw [large_unique hp hEA hSA hB hBC hd]; exact hBC⟩

def evaluation (M : Subgroup P) (x : P) : shifts M →* P where
  toFun d := x⁻¹ * d.val x
  map_one' := inv_mul_cancel x
  map_mul' := by
    intro d e
    change x⁻¹ * d.val (e.val x) = (x⁻¹ * d.val x) * (x⁻¹ * e.val x)
    rw [mul_assoc, ← d.property.1 _ (e.property.2 x), ← map_mul, mul_inv_cancel_left]

lemma inner_shift (hM : IsNormalMax p M) {m : P} (hm : m ∈ M) : MulAut.conj m ∈ shifts M := by
  refine ⟨(inner_fixes _).mpr (mem_centralizer_iff.mpr fun z hz => hM.1.1.1 z hz m hm), ?_⟩
  intro x
  rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
  simpa only [inv_inv] using M.mul_mem (hM.2.conj_mem m hm x⁻¹) (M.inv_mem hm)

def inners (hM : IsNormalMax p M) : M →* shifts M :=
  (MulAut.conj.comp M.subtype).codRestrict (shifts M) fun m => inner_shift hM m.property

lemma eval_kernel_card [Finite P] (hp : p.Prime) (hM : IsNormalMax p M)
    (hcard : Nat.card (shifts M) = Nat.card M) {x : P}
    (hx : x ^ p = 1) (hf : NormOnto p M x) :
    Nat.card (evaluation M x).ker = Nat.card (fixedPart M x) := by
  let e := evaluation M x
  let f := e.comp (inners hM)
  have hr : f.range = e.range := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨inners hM m, rfl⟩
    · rintro _ ⟨d, rfl⟩
      have hdp : (d.val x) ^ p = 1 := by rw [← map_pow, hx, map_one]
      obtain ⟨m, hm, he⟩ := norm_conjugacy hp hM.1.1 hM.2 hx hf hdp (d.property.2 x)
      refine ⟨⟨m, hm⟩, ?_⟩
      change x⁻¹ * MulAut.conj m x = x⁻¹ * d.val x
      rw [he]
  have hk : f.ker = fixedPart M x := by
    ext m
    rw [MonoidHom.mem_ker, fixedPart, mem_subgroupOf, mem_centralizer_singleton_iff]
    change x⁻¹ * MulAut.conj (m : P) x = 1 ↔ _
    rw [inv_mul_eq_one, MulAut.conj_apply, eq_comm, mul_inv_eq_iff_eq_mul]
  change Nat.card e.ker = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := e.range))
  calc
    _ = Nat.card (shifts M) := by rw [← index_ker, index_mul_card]
    _ = Nat.card M := hcard
    _ = _ := by rw [← hr, ← hk, ← index_ker, index_mul_card]

lemma central_vector [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    ∃ z ∈ M, z ∈ center P ∧ z ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, _, hy⟩ := SetLike.not_le_iff_exists.mp hC.not_ge
  have : Nontrivial P := ⟨⟨y, 1, fun h => hy (h ▸ M.one_mem)⟩⟩
  have : Nontrivial (center P) := hP.center_nontrivial
  have hd := (hP.to_subgroup (center P)).card_eq_or_dvd.resolve_left
    (ne_of_gt (Finite.one_lt_card (α := center P)))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center P) p hd
  have hzp : (z : P) ^ p = 1 := by rw [← coe_pow, ← hz, pow_orderOf_eq_one, coe_one]
  have hzc : (z : P) ∈ centralizer (M : Set P) :=
    mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp z.property y
  refine ⟨z, max_contains hp hP hM.1 hzp hzc, z.property, fun h => ?_⟩
  have he : z = 1 := Subtype.ext h
  exact hp.ne_one (by rw [← hz, he, orderOf_one])

/-- The norm on the shifts takes values in the principal cocycles. -/
lemma norm_inner (hM : IsNormalMax p M) {x : P} (hx : x ^ p = 1)
    {d : MulAut P} (hd : d ∈ shifts M) :
    ∃ m ∈ M, (MulAut.conj x * d) ^ p = MulAut.conj m := by
  have aux (n : ℕ) : ∃ m ∈ M, (MulAut.conj x * d) ^ n =
      MulAut.conj (x ^ n * m) * d ^ n := by
    induction n with
    | zero => exact ⟨1, M.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨m, hm, he⟩ := ih
      let y := x ^ n * m
      have hy : d * MulAut.conj y = MulAut.conj (d y) * d := by
        apply MulEquiv.ext
        intro t
        simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
      refine ⟨m * (y⁻¹ * d y), M.mul_mem hm (hd.2 y), ?_⟩
      have hy' : x ^ (n + 1) * (m * (y⁻¹ * d y)) = x * d y := by
        rw [pow_succ', mul_assoc, ← mul_assoc (x^n) m, show x^n * m = y from rfl,
          mul_inv_cancel_left]
      rw [pow_succ', he, hy', pow_succ' d, mul_assoc, ← mul_assoc d, hy,
        ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc]
  obtain ⟨m, hm, he⟩ := aux p
  rw [hx, one_mul, (shift_elem hM.1.1).2 d hd, mul_one] at he
  exact ⟨m, hm, he⟩

/-- If the norm were onto at the second level, every shift fixing x would be
inner by an element of the first fixed space. The latter has the same size as
the evaluation kernel, but its map to that kernel kills a central vector. -/
lemma no_second_norm [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hc : Nat.card (shifts M) = Nat.card M)
    {x : P} (hx : x ^ p = 1) (hf : NormOnto p M x) :
    ¬ NormOnto p (shifts M) (MulAut.conj x) := by
  intro h
  let f : fixedPart M x → (evaluation M x).ker := fun m => ⟨inners hM m.val, by
    change x⁻¹ * MulAut.conj m.val.val x = 1
    rw [inv_mul_eq_one, eq_comm, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    exact mem_centralizer_singleton_iff.mp m.property⟩
  have hs : Function.Surjective f := by
    intro d
    have he : x⁻¹ * d.val.val x = 1 := d.property
    have comm : Commute (MulAut.conj x) d.val.val :=
      (inner_comm (a := d.val.val) (by rw [he]; exact one_mem _)).symm
    obtain ⟨b, hb, hb'⟩ := h _ d.val.property comm
    obtain ⟨m, hm, hm'⟩ := norm_inner hM hx hb
    have hmd := hm'.symm.trans hb'
    have hmx : (⟨m, hm⟩ : M) ∈ fixedPart M x := by
      rw [← hmd, inv_mul_eq_one, eq_comm, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
      exact mem_centralizer_singleton_iff.mpr he
    exact ⟨⟨⟨m, hm⟩, hmx⟩, Subtype.ext (Subtype.ext hmd)⟩
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hs, (eval_kernel_card hp hM hc hx hf).symm⟩).1
  obtain ⟨z, hz, hzc, hne⟩ := central_vector hp hP hM hC
  let v : fixedPart M x := ⟨⟨z, hz⟩, mem_centralizer_singleton_iff.mpr
    (mem_center_iff.mp hzc x).symm⟩
  have he : f v = f 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change MulAut.conj z = MulAut.conj (1 : P)
    rw [map_one]
    exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp hzc y).symm
  exact hne (congrArg (fun w : fixedPart M x => w.val.val) (hi he))

lemma impossible_lift [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    {x : P} (hx : x ^ p = 1) (hxM : x ∉ M) (hf : NormOnto p M x) : False := by
  obtain ⟨hD, hDC⟩ := next_max hp hE hEA hS hSA hBA hM hC
  obtain ⟨T, _, _, hTC, hfree⟩ := free_off_line hp hEA hD hDC
  have hxp : MulAut.conj x ^ p = 1 := by rw [← map_pow, hx, map_one]
  have hxt : MulAut.conj x ∉ T := by
    intro ht
    have hd := max_contains hp hE.2.1 hD.1 hxp (hTC ht)
    exact hxM (max_contains hp hE.1 hM.1 hx ((inner_fixes x).mp hd.1))
  have hf' := hfree _ hxt (by rw [hxp]; exact one_mem _)
  exact no_second_norm hp hE.1 hM hC (shift_card hp hE hM hC) hx hf hf'

lemma quotient_card [Finite P] [M.Normal] (h : M ≤ B) (hc : Nat.card B = p * Nat.card M) :
    Nat.card (B.map (QuotientGroup.mk' M)) = p := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M))
  rw [← comap_card, QuotientGroup.comap_map_mk', sup_eq_right.mpr h, hc]

end Above30

open Above30

theorem uniq_above [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P)) :
    UniqAbove p P := by
  intro M hM hC
  have : M.Normal := hM.2
  obtain ⟨T, hMT, hT, _, hfree⟩ := free_off_line hp hE hM hC
  refine ⟨T, ⟨hMT, hT⟩, ?_⟩
  rintro H ⟨hMH, hH⟩
  apply eq_of_le_of_card_ge _ (hT.trans hH.symm).le
  intro x hx
  by_contra hxt
  have hxp : x ^ p ∈ M := by
    let K := H.map (QuotientGroup.mk' M)
    let w : K := ⟨QuotientGroup.mk' M x, ⟨x, hx, rfl⟩⟩
    have hw : w ^ p = 1 := by rw [← quotient_card hMH hH]; exact pow_card_eq_one'
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' M (x ^ p) = 1
    rw [map_pow]
    exact congrArg Subtype.val hw
  obtain ⟨m, hm, hxm⟩ := hfree x hxt hxp 1 M.one_mem (Commute.one_right x)
  have hout : x * m ∉ T := fun h => hxt ((T.mul_mem_cancel_right (hMT hm)).mp h)
  exact impossible_lift hp hE hEA hS hSA hBA hM hC hxm (fun h => hout (hMT h))
    (hfree _ hout (by rw [hxm]; exact M.one_mem))


end PG
end MO27861Skel
