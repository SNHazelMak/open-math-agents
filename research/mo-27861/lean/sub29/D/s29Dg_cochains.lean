import Mathlib
namespace MO27861Skel.PG.OrderStep
open Subgroup
variable {p : ℕ} {P : Type} [Group P]
theorem rangeCount {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact (card_eq_card_quotient_mul_card_subgroup f.ker).symm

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

end Cochains
end MO27861Skel.PG.OrderStep
