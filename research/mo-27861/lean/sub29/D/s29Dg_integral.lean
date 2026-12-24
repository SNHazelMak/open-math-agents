import Mathlib
namespace MO27861Skel.PG.OrderStep
open Subgroup
variable {p : ℕ} {P X : Type} [Group P] [Group X]
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1

abbrev commOfElementary (hx : IsElemAb p (⊤ : Subgroup X)) : CommGroup X :=
  { ‹Group X› with mul_comm := fun x y => hx.1 x (Subgroup.mem_top _) y (Subgroup.mem_top _) }

theorem centerElementary (hz : ZElem p P) : IsElemAb p (⊤ : Subgroup (center P)) :=
  ⟨fun x _ y _ => Subtype.ext (mem_center_iff.mp y.property x),
    fun x _ => Subtype.ext (hz _ x.property)⟩

section Cochains

variable {V : Type} [Group V]

/-- Unnormalized inhomogeneous 2-cocycles for the action on L by conjugation
through q. We test the identity on lifts, so no coset section is needed. -/
abbrev two (q : P →* V) (L : Subgroup P) :=
  {c : V → V → L // ∀ x y z : P,
    (c (q x) (q y) : P) * c (q (x*y)) (q z) =
      (x * (c (q y) (q z) : P) * x⁻¹) * c (q x) (q (y*z))}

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
    change f ⟨v,hv⟩ = g ⟨v,hv⟩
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

end Cochains
end MO27861Skel.PG.OrderStep
