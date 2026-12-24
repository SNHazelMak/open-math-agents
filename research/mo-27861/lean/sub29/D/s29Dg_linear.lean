import Mathlib
namespace MO27861Skel.PG.OrderStep

namespace Blocks

variable {K E F : Type} [Field K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
  (s : Module.End K E) (t : Module.End K F)

/-- Sum of the rank-one operators `t^i v ⊗ l s^(m-i)` along an anti-diagonal. -/
def strip : ℕ → (E →ₗ[K] K) → F → (E →ₗ[K] F)
  | 0, l, v => l.smulRight v
  | m+1, l, v => strip m (l.comp s) v + l.smulRight ((t ^ (m+1)) v)

theorem left (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t (m+1) l v x = strip s t m (l.comp s) v x + l x • (t ^ (m+1)) v := by
  rw [strip, LinearMap.add_apply, LinearMap.smulRight_apply]

theorem right (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t (m+1) l v x = strip s t m l (t v) x + l ((s ^ (m+1)) x) • v := by
  induction m generalizing l with
  | zero => simp [strip, add_comm]
  | succ m ih =>
    rw [left, ih, left s t m, LinearMap.comp_apply, pow_succ' s (m+1),
      Module.End.mul_apply, pow_succ t (m+1), Module.End.mul_apply, add_right_comm]

theorem moveS (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t m l v (s x) = strip s t m (l.comp s) v x := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [left,left,ih,LinearMap.comp_apply]

theorem moveT (m : ℕ) (l : E →ₗ[K] K) (v : F) (x : E) :
    t (strip s t m l v x) = strip s t m l (t v) x := by
  induction m generalizing v with
  | zero => simp [strip]
  | succ m ih => rw [right,right,map_add,ih,map_smul]

theorem compatible (m : ℕ) (hs : s ^ (m+1) = 0) (ht : t ^ (m+1) = 0)
    (l : E →ₗ[K] K) (v : F) (x : E) :
    strip s t m l v (s x) = t (strip s t m l v x) := by
  have h := (left s t m l v x).symm.trans (right s t m l v x)
  simpa only [moveS, moveT, hs, ht, LinearMap.zero_apply, map_zero, zero_smul, smul_zero,
    add_zero] using h

theorem injectV (m : ℕ) (l : E →ₗ[K] K) (h0 : ∀ x, l ((s ^ (m+1)) x) = 0)
    (x : E) (hx : l ((s ^ m) x) ≠ 0) : Function.Injective (strip s t m l) := by
  induction m generalizing l with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hx
    intro v w h
    exact smul_right_injective F hx (DFunLike.congr_fun h x)
  | succ m ih =>
    intro v w h
    have h0' (z : E) : (l.comp s) ((s ^ (m+1)) z) = 0 := by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_succ']
      exact h0 z
    have hx' : (l.comp s) ((s ^ m) x) ≠ 0 := by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_succ']
      exact hx
    have e : t v = t w := by
      apply ih (l.comp s) h0' hx'
      apply LinearMap.ext
      intro y
      have eq := DFunLike.congr_fun h (s y)
      rw [right,right,moveS,moveS,← Module.End.mul_apply,← pow_succ,h0,zero_smul,zero_smul,
        add_zero,add_zero] at eq
      exact eq
    have eq := DFunLike.congr_fun h x
    rw [right,right,e,add_right_inj] at eq
    exact smul_right_injective F hx eq

theorem injectL (m : ℕ) (v : F) (h0 : (t ^ (m+1)) v = 0) (hv : (t ^ m) v ≠ 0) :
    Function.Injective (fun l => strip s t m l v) := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hv
    intro l k h
    exact LinearMap.ext fun x => smul_left_injective K hv (DFunLike.congr_fun h x)
  | succ m ih =>
    intro l k h
    change strip s t (m+1) l v = strip s t (m+1) k v at h
    have e : l.comp s = k.comp s := by
      apply ih (t v) (by rw [← Module.End.mul_apply, ← pow_succ]; exact h0)
        (by rw [← Module.End.mul_apply, ← pow_succ]; exact hv)
      apply LinearMap.ext
      intro y
      have eq := congrArg t (DFunLike.congr_fun h y)
      rw [left,left,map_add,map_add,moveT,moveT,map_smul,map_smul,← Module.End.mul_apply,
        ← pow_succ', h0,smul_zero,smul_zero,add_zero,add_zero] at eq
      exact eq
    apply LinearMap.ext
    intro x
    have eq := DFunLike.congr_fun h x
    rw [left,left,e,add_right_inj] at eq
    exact smul_left_injective K hv eq

variable [Finite E] [Finite F]

abbrev maps := {f : E →ₗ[K] F // ∀ x, f (s x) = t (f x)}

/-- At the largest surviving power one of the two triangular injections applies.
This gives the full min bound without a Jordan normal form theorem. -/
theorem floorBound [Nontrivial E] (k : ℕ) (hs : s ^ k = 0) (ht : t ^ k = 0) :
    min (Nat.card E) (Nat.card F) ≤ Nat.card (maps s t) := by
  have : Module.Finite K E := Module.Finite.of_finite
  have : Finite (E →ₗ[K] F) := Finite.of_injective (fun f : E →ₗ[K] F => (f : E → F))
    DFunLike.coe_injective
  induction k with
  | zero => simp at hs
  | succ m ih =>
    let op (l : E →ₗ[K] K) (v : F) : maps s t := ⟨strip s t m l v,compatible s t m hs ht l v⟩
    by_cases hS : s ^ m = 0
    · by_cases hT : t ^ m = 0
      · exact ih hS hT
      obtain ⟨v,hv⟩ : ∃ v, (t ^ m) v ≠ 0 := by
        by_contra! h
        exact hT (LinearMap.ext h)
      have hi : Function.Injective fun l => op l v := fun _ _ h =>
        injectL s t m v (by rw [ht]; rfl) hv (congrArg Subtype.val h)
      have hcard : Nat.card E = Nat.card (E →ₗ[K] K) :=
        Nat.card_congr (Module.finBasis K E).toDualEquiv.toEquiv
      exact (min_le_left _ _).trans (hcard.le.trans (Nat.card_le_card_of_injective _ hi))
    · obtain ⟨x,hx⟩ : ∃ x, (s ^ m) x ≠ 0 := by
        by_contra! h
        exact hS (LinearMap.ext h)
      obtain ⟨l,hl⟩ : ∃ l : E →ₗ[K] K, l ((s ^ m) x) ≠ 0 := by
        by_contra! h
        let b := Module.finBasis K E
        apply hx
        apply b.ext_elem
        intro i
        rw [map_zero]
        exact h (b.coord i)
      have hi : Function.Injective (op l) := fun _ _ h =>
        injectV s t m l (fun z => by rw [hs,LinearMap.zero_apply,map_zero]) x hl
          (congrArg Subtype.val h)
      exact (min_le_right _ _).trans (Nat.card_le_card_of_injective _ hi)

end Blocks

def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

variable {p : ℕ} {X Y : Type} [Group X] [Group Y]

local instance finiteHom [Finite X] [Finite Y] : Finite (X →* Y) :=
  Finite.of_injective (fun f : X →* Y => (f : X → Y)) DFunLike.coe_injective

abbrev intertwine (a : MulAut X) (b : MulAut Y) :=
  {f : X →* Y // ∀ x : X, f (a x) = b (f x)}

section Linearize

theorem torsionAdd (hx : IsElemAb p (⊤ : Subgroup X)) (x : Additive X) : p • x = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul,hx.2 _ (Subgroup.mem_top _)]
  rfl

theorem unipotent {U : Type} [CommGroup U] [Nontrivial U] [Fact p.Prime]
    [Module (ZMod p) (Additive U)] (a : MulAut U) {n : ℕ} (ha : a ^ p ^ n = 1) :
    ((MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p -
      (1 : Module.End (ZMod p) (Additive U))) ^ p ^ n = 0 := by
  let f : Module.End (ZMod p) (Additive U) :=
    (MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p
  have : CharP (Module.End (ZMod p) (Additive U)) p :=
    (RingHom.charP_iff_charP (algebraMap (ZMod p) _) p).mp inferInstance
  have h (m : ℕ) (x : U) : (f ^ m) (Additive.ofMul x) = Additive.ofMul ((a ^ m) x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',pow_succ',Module.End.mul_apply,ih,MulAut.mul_apply]; rfl
  have hf : f ^ p ^ n = 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := Additive.ofMul.surjective y
    rw [h,ha]
    rfl
  change (f - 1) ^ p ^ n = 0
  rw [sub_pow_char_pow_of_commute p n (Commute.one_right f),hf,one_pow,sub_self]

theorem jordanHomComm {X Y : Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
    [Fact p.Prime] [Module (ZMod p) (Additive X)] [Module (ZMod p) (Additive Y)]
    (a : MulAut X) (b : MulAut Y) {n : ℕ} (ha : a ^ p ^ n = 1) (hb : b ^ p ^ n = 1) :
    min (Nat.card X) (Nat.card Y) ≤ Nat.card (intertwine a b) := by
  have : Nonempty (intertwine a b) := ⟨⟨1,fun x => (map_one b).symm⟩⟩
  rcases subsingleton_or_nontrivial X with h|h
  · apply (min_le_left _ _).trans
    rw [Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩]
    exact Nat.card_pos
  rcases subsingleton_or_nontrivial Y with h|h
  · apply (min_le_right _ _).trans
    rw [Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩]
    exact Nat.card_pos
  let s : Module.End (ZMod p) (Additive X) :=
    (MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap p
  let t : Module.End (ZMod p) (Additive Y) :=
    (MonoidHom.toAdditive b.toMonoidHom).toZModLinearMap p
  have bound := Blocks.floorBound (s - 1) (t - 1) (p ^ n) (unipotent a ha) (unipotent b hb)
  let lift : Blocks.maps (s-1) (t-1) → intertwine a b := fun f =>
    ⟨MonoidHom.toAdditive.symm f.val.toAddMonoidHom, fun x => by
      have h := f.property (Additive.ofMul x)
      rw [LinearMap.sub_apply, LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,
        map_sub,sub_left_inj] at h
      exact congrArg Additive.toMul h⟩
  have hi : Function.Injective lift := by
    intro f g e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrArg Additive.ofMul (DFunLike.congr_fun (congrArg Subtype.val e) x.toMul)
  rw [Nat.card_congr (Additive.ofMul (α := X)),Nat.card_congr (Additive.ofMul (α := Y))]
  exact bound.trans (Nat.card_le_card_of_injective lift hi)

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

theorem jordanHom [Finite X] [Finite Y] (hp : p.Prime)
    (hx : IsElemAb p (⊤ : Subgroup X)) (hy : IsElemAb p (⊤ : Subgroup Y))
    (a : MulAut X) (b : MulAut Y) {n : ℕ} (ha : a ^ p ^ n = 1) (hb : b ^ p ^ n = 1) :
    min (Nat.card X) (Nat.card Y) ≤ Nat.card (intertwine a b) := by
  let gx := commOfElementary hx
  let gy := commOfElementary hy
  have : Fact p.Prime := ⟨hp⟩
  let mx : Module (ZMod p) (Additive X) := AddCommGroup.zmodModule (torsionAdd hx)
  let my : Module (ZMod p) (Additive Y) := AddCommGroup.zmodModule (torsionAdd hy)
  exact jordanHomComm a b ha hb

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

end MO27861Skel.PG.OrderStep
