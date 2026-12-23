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

namespace Direct
open Subgroup
open scoped commutatorElement
variable {K G N X Y : Type} [Group K] [Group G] [Group N] [Group X] [Group Y]

abbrev Level (G : Type) [Group G] (n : ℕ) := (tower G n).1
local instance levelGroup (G : Type) [Group G] (n : ℕ) : Group (Level G n) := (tower G n).2

theorem shift (e : MulAut X ≃* Y) (n : ℕ) :
    Nonempty (Level X (n+1) ≃* Level Y n) := by
  induction n with
  | zero => exact ⟨e⟩
  | succ n ih => exact ⟨MulAut.congr ih.some⟩

def Small (K G : Type) [Group K] [Group G] : Prop :=
  ∃ (f : G →* K) (d : ℕ), ∀ x, f x = 1 → x ∈ Subgroup.upperCentralSeries G d

theorem pull_conj (d : ℕ) (x : X)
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

theorem small_back (h : Small K (MulAut X)) : Small K X := by
  obtain ⟨f,d,hf⟩ := h
  exact ⟨f.comp MulAut.conj,d+1,fun x hx => pull_conj d x (hf _ hx)⟩

theorem product_bound (e : X ≃* K × N) (d : ℕ) (x : X) (hk : (e x).1 = 1)
    (hn : (e x).2 ∈ Subgroup.upperCentralSeries N d) :
    x ∈ Subgroup.upperCentralSeries X d := by
  induction d generalizing x with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, mem_bot] at hn ⊢
    exact e.injective ((Prod.ext hk hn : e x = 1).trans (map_one e).symm)
  | succ d ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    · simp [commutatorElement_def, hk]
    · simpa [commutatorElement_def] using
        Subgroup.mem_upperCentralSeries_succ_iff.mp hn (e y).2

theorem small_product (hn : Group.IsNilpotent N) (e : X ≃* K × N) : Small K X := by
  obtain ⟨d,hd⟩ := hn.nilpotent'
  exact ⟨(MonoidHom.fst K N).comp e.toMonoidHom, d,
    fun x hx => product_bound e d x hx (by rw [hd]; exact mem_top _)⟩

theorem blocks [Finite K] (hk : IsCompleteGroup K) (f : K × X →* K) (d : ℕ)
    (hf : ∀ x, f x = 1 → x ∈ Subgroup.upperCentralSeries (K × X) d) :
    Function.Bijective (fun k : K => f (k,1)) ∧ (∀ x : X, f (1,x) = 1) ∧
    Group.IsNilpotent X := by
  have hzero : ∀ i, Subgroup.upperCentralSeries K i = ⊥ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      ext k
      rw [Subgroup.mem_upperCentralSeries_succ_iff, ← hk.1, Subgroup.mem_center_iff]
      simp only [ih, mem_bot, commutatorElement_eq_one_iff_mul_comm, eq_comm]
  have hi : Function.Injective (fun k : K => f (k,1)) := by
    apply (injective_iff_map_eq_one (f.comp (MonoidHom.inl K X))).mpr
    intro k h
    have hu : k ∈ Subgroup.upperCentralSeries K d :=
      Subgroup.upperCentralSeries.map (f := MonoidHom.fst K X)
        (fun a => ⟨(a,1),rfl⟩) d ⟨(k,1), hf _ h, rfl⟩
    rwa [hzero, mem_bot] at hu
  have hs := Finite.surjective_of_injective hi
  have hz : ∀ x : X, f (1,x) = 1 := by
    intro x
    rw [← mem_bot, ← hk.1, Subgroup.mem_center_iff]
    intro k
    obtain ⟨a,rfl⟩ := hs k
    change f (a,1) * f (1,x) = f (1,x) * f (a,1)
    rw [← map_mul, ← map_mul]
    simp
  refine ⟨⟨hi, hs⟩, hz, ⟨d, eq_top_iff.mpr ?_⟩⟩
  intro x _
  exact Subgroup.upperCentralSeries.map (f := MonoidHom.snd K X)
    (fun a => ⟨(1,a),rfl⟩) d ⟨(1,x), hf _ (hz x), rfl⟩

local instance centerComm (N : Type) [Group N] : CommGroup (center N) where
  mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.mp b.property a)

abbrev Shear (K N : Type) [Group K] [Group N] := K →* center N

theorem pieces [Finite K] [Finite N] [Finite X] (hk : IsCompleteGroup K)
    (hn : Group.IsNilpotent N) (e : K × X ≃* K × N) :
    ∃ (c : K) (u : Shear K N) (v : X ≃* N),
      ∀ k x, e (k,x) = (MulAut.conj c k, (u k : N) * v x) := by
  obtain ⟨d,hd⟩ := hn.nilpotent'
  let f := (MonoidHom.fst K N).comp e.toMonoidHom
  obtain ⟨hb,hz,_⟩ := blocks hk f d
    (fun z h => product_bound e d z h (by rw [hd]; exact mem_top _))
  obtain ⟨c,hc⟩ := hk.2 (MulEquiv.ofBijective (f.comp (MonoidHom.inl K X)) hb)
  let g := (MonoidHom.snd K N).comp e.toMonoidHom
  have hcard : Nat.card X = Nat.card N := by
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_prod] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have hi : Function.Injective (g.comp (MonoidHom.inr K X)) := by
    intro a b h
    have he : e (1,a) = e (1,b) := Prod.ext ((hz a).trans (hz b).symm) h
    exact congrArg Prod.snd (e.injective he)
  let v := MulEquiv.ofBijective (g.comp (MonoidHom.inr K X))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,hcard⟩)
  have hu : ∀ k, g (k,1) ∈ center N := by
    intro k
    rw [Subgroup.mem_center_iff]
    intro n
    obtain ⟨x,rfl⟩ := v.surjective n
    change g (1,x) * g (k,1) = g (k,1) * g (1,x)
    rw [← map_mul, ← map_mul]
    simp
  refine ⟨c, (g.comp (MonoidHom.inl K X)).codRestrict (center N) hu, v, ?_⟩
  intro k x
  have he : (k,x) = ((k,1) : K × X) * (1,x) := by simp
  rw [he, map_mul]
  apply Prod.ext
  · change f (k,1) * f (1,x) = MulAut.conj c k
    rw [hz, mul_one, hc]
    rfl
  · rfl

theorem cancel [Finite K] [Finite N] [Finite X] (hk : IsCompleteGroup K)
    (hn : Group.IsNilpotent N) (e : K × X ≃* K × N) : Nonempty (X ≃* N) := by
  obtain ⟨_,_,v,_⟩ := pieces hk hn e
  exact ⟨v⟩

def action (K N : Type) [Group K] [Group N] : MulAut N →* MulAut (Shear K N) where
  toFun a := (centerCongr a).monoidHomCongrRight
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev Next (K N : Type) [Group K] [Group N] := Shear K N ⋊[action K N] MulAut N

local instance finiteNext [Finite K] [Finite N] : Finite (Next K N) := by
  have : Finite (Shear K N) :=
    Finite.of_injective (fun u : Shear K N => (u : K → center N)) DFunLike.coe_injective
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

def triangle (c : K) (u : Shear K N) (v : MulAut N) : K × N →* K × N where
  toFun z := (MulAut.conj c z.1, (u z.1 : N) * v z.2)
  map_one' := by simp
  map_mul' a b := by
    apply Prod.ext
    · exact map_mul (MulAut.conj c) _ _
    · change (u (a.1*b.1) : N) * v (a.2*b.2) = (u a.1 : N) * v a.2 * ((u b.1 : N) * v b.2)
      rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc, ← mul_assoc (u b.1 : N),
        ← Subgroup.mem_center_iff.mp (u b.1).property (v a.2)]
      simp only [mul_assoc]

theorem triangle_bij [Finite K] [Finite N] (c : K) (u : Shear K N) (v : MulAut N) :
    Function.Bijective (triangle c u v) := by
  suffices hi : Function.Injective (triangle c u v) from ⟨hi,Finite.surjective_of_injective hi⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hab := (MulAut.conj c).injective (show MulAut.conj c a = MulAut.conj c b from congrArg Prod.fst h)
  subst b
  have hxy : (u a : N) * v x = (u a : N) * v y := congrArg Prod.snd h
  rw [v.injective (mul_left_cancel hxy)]

noncomputable def triangular (K N : Type) [Group K] [Group N] [Finite K] [Finite N] :
    K × Next K N →* MulAut (K × N) where
  toFun z := MulEquiv.ofBijective _ (triangle_bij z.1 z.2.left z.2.right)
  map_one' := by
    apply MulEquiv.ext
    rintro ⟨k,x⟩
    change (MulAut.conj (1 : K) k, (↑((1 : Shear K N) k) : N) * x) = (k,x)
    simp
  map_mul' a b := by
    apply MulEquiv.ext
    rintro ⟨k,x⟩
    apply Prod.ext
    · exact DFunLike.congr_fun (map_mul MulAut.conj a.1 b.1) k
    · change (a.2.left k : N) * a.2.right (b.2.left k) * a.2.right (b.2.right x) =
        (a.2.left (MulAut.conj b.1 k) : N) * a.2.right ((b.2.left k : N) * b.2.right x)
      have h : a.2.left (MulAut.conj b.1 k) = a.2.left k := by
        rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm (a.2.left b.1),
          mul_inv_cancel_right]
      rw [h, map_mul, mul_assoc]

theorem formula [Finite K] [Finite N] (hk : IsCompleteGroup K) (hn : Group.IsNilpotent N) :
    Nonempty (MulAut (K × N) ≃* K × Next K N) := by
  refine ⟨(MulEquiv.ofBijective (triangular K N) ⟨?_,?_⟩).symm⟩
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨c,⟨u,v⟩⟩ h
    have he : ∀ k x, (MulAut.conj c k, (u k : N) * v x) = (k,x) :=
      fun k x => DFunLike.congr_fun h (k,x)
    have hc : c = 1 := by
      rw [← mem_bot, ← hk.1, Subgroup.mem_center_iff]
      intro k
      have hh : MulAut.conj c k = k := congrArg Prod.fst (he k 1)
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hh
      exact hh.symm
    have hu : u = 1 := by
      ext k
      simpa using congrArg Prod.snd (he k 1)
    have hv : v = 1 := by
      apply MulEquiv.ext
      intro x
      simpa using congrArg Prod.snd (he 1 x)
    subst c u v
    rfl
  · intro e
    obtain ⟨c,u,v,h⟩ := pieces hk hn e
    exact ⟨(c,⟨u,v⟩), MulEquiv.ext fun z => (h z.1 z.2).symm⟩

theorem inverted {m : ℕ} (ho : Odd m) (hn : Group.IsNilpotent X) (x y : X)
    (hp : x ^ m = 1) (hi : x*y = y*x⁻¹) : x = 1 := by
  obtain ⟨d,hd⟩ := hn.nilpotent'
  have hx : x ∈ Subgroup.upperCentralSeries X d := by rw [hd]; exact mem_top _
  clear hd
  induction d generalizing x with
  | zero => exact hx
  | succ d ih =>
    have hc := Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
    rw [commutatorElement_def, mul_assoc x y, ← hi, ← mul_assoc, mul_inv_cancel_right] at hc
    have hs : x*x = 1 := by
      apply ih _ _ _ hc
      · rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
      · rw [mul_assoc, hi, ← mul_assoc, hi, mul_assoc, mul_inv_rev]
    obtain ⟨a,rfl⟩ := ho
    rwa [pow_succ, pow_mul, sq, hs, one_pow, one_mul] at hp

theorem shear_power (u : Shear K N) : u ^ Nat.card (Abelianization K) = 1 := by
  apply MonoidHom.ext
  intro k
  rw [MonoidHom.pow_apply, ← Abelianization.lift_apply_of u k, ← map_pow,
      pow_card_eq_one', map_one]
  rfl

/- Transport coordinatewise multiplication of a product of residue rings to the
abelianization. Evaluation at its multiplicative unit recovers a prescribed shear. -/
theorem lift_shear [Finite K] (u : Shear K N) : ∃ (b : K →* Shear K N) (k : K), b k = u := by
  obtain ⟨ι,_,n,_,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization K)
  let f := e.toMonoidHom.comp Abelianization.of
  let g := (Abelianization.lift u).comp e.symm.toMonoidHom
  let t (x y : K) : (i : ι) → Multiplicative (ZMod (n i)) :=
    fun i => Multiplicative.ofAdd ((f x i).toAdd * (f y i).toAdd)
  let h (x : K) : Shear K N :=
    { toFun := fun y => g (t x y)
      map_one' := by
        have ht : t x 1 = 1 := by funext i; simp [t]
        rw [ht,map_one]
      map_mul' := by
        intro y z
        have ht : t x (y*z) = t x y * t x z := by funext i; simp [t,mul_add]
        rw [ht,map_mul] }
  let b : K →* Shear K N :=
    { toFun := h
      map_one' := by
        apply MonoidHom.ext
        intro y
        have ht : t 1 y = 1 := by funext i; simp [t]
        change g (t 1 y) = 1
        rw [ht,map_one]
      map_mul' := by
        intro x z
        apply MonoidHom.ext
        intro y
        have ht : t (x*z) y = t x y * t z y := by funext i; simp [t,add_mul]
        change g (t (x*z) y) = g (t x y) * g (t z y)
        rw [ht,map_mul] }
  have hf : Function.Surjective f := e.surjective.comp
    (show Function.Surjective (Abelianization.of : K →* Abelianization K) from
      QuotientGroup.mk_surjective)
  obtain ⟨k,hk⟩ := hf (fun i => Multiplicative.ofAdd 1)
  refine ⟨b,k,MonoidHom.ext fun y => ?_⟩
  have ht : t k y = f y := by funext i; simp [t,hk]
  change g (t k y) = u y
  rw [ht]
  simp [g,f]

def flipShear (K N : Type) [Group K] [Group N] : MulAut (Next K N) where
  toFun z := ⟨z.left⁻¹,z.right⟩
  invFun z := ⟨z.left⁻¹,z.right⟩
  left_inv z := by simp
  right_inv z := by simp
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change (a.left * action K N a.right b.left)⁻¹ =
        a.left⁻¹ * action K N a.right b.left⁻¹
      rw [map_inv, mul_inv_rev, mul_comm]
    · rfl

open SemidirectProduct

theorem inverted_central {m : ℕ} (ho : Odd m) (h : Group.IsNilpotent (Next K X))
    (s : MulAut X) (z : X) (hz : z ^ m = 1) (hi : s z = z⁻¹) : z ∈ center X := by
  have hc : MulAut.conj z * s = s * (MulAut.conj z)⁻¹ := by
    apply MulEquiv.ext
    intro y
    rw [← map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply,
      map_mul, map_mul, map_inv, hi, inv_inv]
    simp [hi]
  have he : (inr (MulAut.conj z) : Next K X) = 1 := by
    apply inverted ho h _ (inr s)
    · rw [← map_pow, ← map_pow, hz, map_one, map_one]
    · rw [← map_inv, ← map_mul, ← map_mul, hc]
  have ht : MulAut.conj z = 1 := congrArg SemidirectProduct.right he
  rw [Subgroup.mem_center_iff]
  intro y
  have hh := DFunLike.congr_fun ht y
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at hh
  exact hh.symm

theorem inverted_shear (ho : Odd (Nat.card (Abelianization K)))
    (h : Group.IsNilpotent (Next K X)) (s : MulAut X) (t : Shear K X)
    (hi : ∀ k, s (t k) = (t k : X)⁻¹) : t = 1 := by
  have ha : action K X s t = t⁻¹ := MonoidHom.ext fun k => Subtype.ext (hi k)
  have he : (inl t : Next K X) = 1 := by
    apply inverted ho h _ (inr s)
    · rw [← map_pow, shear_power, map_one]
    · rw [← map_inv]
      apply SemidirectProduct.ext
      · simp [ha]
      · simp
  exact congrArg SemidirectProduct.left he

/- If a shear survives then inversion first forces it into the centre of the
successor and then inverts a second-level shear. Neither step needs prime
separation, only nilpotence at distance two. -/
theorem untwist [Finite K] (ho : Odd (Nat.card (Abelianization K)))
    (h : Group.IsNilpotent (Next K (Next K N))) : Nonempty (Next K N ≃* MulAut N) := by
  have hz (u : Shear K N) : (inl u : Next K N) ∈ center (Next K N) := by
    apply inverted_central ho h (flipShear K N)
    · rw [← map_pow, shear_power, map_one]
    · rw [← map_inv]
      rfl
  have hu (u : Shear K N) : u = 1 := by
    obtain ⟨b,k,hk⟩ := lift_shear u
    let t : Shear K (Next K N) := (inl.comp b).codRestrict _ (fun a => hz (b a))
    have ht : t = 1 := by
      apply inverted_shear ho h (flipShear K N)
      intro a
      change flipShear K N (inl (b a)) = (inl (b a))⁻¹
      rw [← map_inv]
      rfl
    rw [← hk]
    exact congrArg (fun z : center (Next K N) => z.val.left) (DFunLike.congr_fun ht k)
  refine ⟨MulEquiv.ofBijective rightHom ⟨?_,rightHom_surjective⟩⟩
  intro a b h
  exact SemidirectProduct.ext ((hu a.left).trans (hu b.left).symm) h

theorem level_congr (e : X ≃* Y) (n : ℕ) : Nonempty (Level X n ≃* Level Y n) := by
  induction n with
  | zero => exact ⟨e⟩
  | succ _ ih => exact ⟨MulAut.congr ih.some⟩

theorem small_level (n : ℕ) (h : Small K (Level X n)) : Small K X := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih (small_back h)

def Loop (X : Type) [Group X] (d : ℕ) := Nonempty (Level X (d+1) ≃* X)

theorem loop_step {d : ℕ} (hc : Loop X d) (e : MulAut X ≃* Y) :
    Loop Y d ∧ Nonempty (Level Y d ≃* X) := by
  obtain ⟨r⟩ := hc
  obtain ⟨s⟩ := shift e d
  exact ⟨⟨(MulAut.congr (s.symm.trans r)).trans e⟩,⟨s.symm.trans r⟩⟩

theorem step_nil [Finite K] {d : ℕ} (hk : IsCompleteGroup K)
    (hn : Group.IsNilpotent N) (hc : Loop (K × N) d) (e : MulAut (K × N) ≃* K × X) :
    Loop (K × X) d ∧ Group.IsNilpotent X := by
  obtain ⟨hl,⟨r⟩⟩ := loop_step hc e
  obtain ⟨f,i,hf⟩ := small_level d (small_product hn r)
  exact ⟨hl,(blocks hk f i hf).2.2⟩

theorem ordinary_step [Finite K] [Finite N] {d : ℕ} (hk : IsCompleteGroup K)
    (hn : Group.IsNilpotent N) (ho : Odd (Nat.card (Abelianization K)))
    (hc : Loop (K × N) d) : Nonempty (MulAut (K × N) ≃* K × MulAut N) := by
  obtain ⟨a⟩ := formula hk hn
  obtain ⟨hl,h₁⟩ := step_nil hk hn hc a
  obtain ⟨b⟩ := formula hk h₁
  have h₂ := (step_nil hk h₁ hl b).2
  obtain ⟨e⟩ := untwist ho h₂
  exact ⟨a.trans (MulEquiv.prodCongr (MulEquiv.refl K) e)⟩

theorem paired [Finite K] [Finite N] {d : ℕ} (hk : IsCompleteGroup K)
    (hn : Group.IsNilpotent N) (ho : Odd (Nat.card (Abelianization K)))
    (hc : Loop (K × N) d) (i : ℕ) : Nonempty (Level (K × N) i ≃* K × Level N i) := by
  induction i generalizing N with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ i ih =>
    obtain ⟨e⟩ := ordinary_step hk hn ho hc
    obtain ⟨hl,h₁⟩ := step_nil hk hn hc e
    obtain ⟨r⟩ := ih h₁ hl
    obtain ⟨s⟩ := shift e i
    obtain ⟨t⟩ := shift (MulEquiv.refl (MulAut N)) i
    exact ⟨(s.trans r).trans (MulEquiv.prodCongr (MulEquiv.refl K) t.symm)⟩

theorem level_finite [Finite X] (n : ℕ) : Finite (Level X n) := by
  induction n with
  | zero => exact ‹Finite X›
  | succ n ih =>
    change Finite (MulAut (Level X n))
    infer_instance

theorem reduce [Finite K] [Finite N] (hk : IsCompleteGroup K) (hn : Group.IsNilpotent N)
    (ho : Odd (Nat.card (Abelianization K))) (e : G ≃* K × N) (hc : OnCycle G) :
    OnCycle N := by
  obtain ⟨_,hem,d,hd,⟨r⟩⟩ := hc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨s⟩ := level_congr e (d+1)
    have hl : Loop (K × N) d := ⟨s.symm.trans (r.trans e)⟩
    obtain ⟨a⟩ := ordinary_step hk hn ho hl
    obtain ⟨b⟩ := paired hk hn ho hl (d+1)
    have : Finite (Level N (d+1)) := level_finite _
    refine ⟨inferInstance,⟨fun t => hem.false ?_⟩,d+1,hd,cancel hk hn (b.symm.trans hl.some)⟩
    exact ((MulAut.congr e).trans a).trans ((MulEquiv.prodCongr (MulEquiv.refl K) t).trans e.symm)

end Direct

/- The remaining reduction uses the nilpotent and primary-automorphism lemmas
from the parallel nilpotent case. Cyclic odd factors are excluded by descending
on their order, not on their prime. -/
namespace Direct.PrimeReduction

attribute [local instance] Direct.levelGroup
variable {G H : Type} [Group G] [Group H]

theorem levelShift (G : Type) [Group G] (i : ℕ) :
    Nonempty (Level G (i+1) ≃* Level (MulAut G) i) := by
  exact shift (MulEquiv.refl (MulAut G)) i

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

theorem nilBack (h : Group.IsNilpotent (MulAut G)) : Group.IsNilpotent G := by
  apply Subgroup.isNilpotent_of_ker_le_center (MulAut.conj : G →* MulAut G)
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hxy : x * y * x⁻¹ = y :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y
  exact (mul_inv_eq_iff_eq_mul.mp hxy).symm

theorem nilBackMany (G : Type) [Group G] (n : ℕ)
    (h : Group.IsNilpotent (Level G n)) : Group.IsNilpotent G := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (nilBack (G := Level G n) h)

theorem levelNil (hc : OnCycle G) (h : Group.IsNilpotent G) (i : ℕ) :
    Group.IsNilpotent (Level G i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨_, _, n, hn, ⟨e⟩⟩ := levelCycle hc i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨s⟩ := levelShift (Level G i) m
    exact nilBackMany (MulAut (Level G i)) m
      ((Group.isNilpotent_congr (e.symm.trans s)).mp ih)

section Product
variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Group (X i)]

theorem coordEq (cop : Pairwise fun i j => (Nat.card (X i)).Coprime (Nat.card (X j)))
    (f : MulAut (∀ i, X i)) (i : ι) (x y : ∀ i, X i) (h : x i = y i) :
    f x i = f y i := by
  classical
  let m := ∏ j ∈ Finset.univ.erase i, Nat.card (X j)
  have hm : (Nat.card (X i)).Coprime m := Nat.coprime_prod_right_iff.mpr
    fun j hj => cop (Finset.mem_erase.mp hj).1.symm
  have hp : (x / y) ^ m = 1 := by
    funext j
    rw [Pi.pow_apply, Pi.one_apply]
    by_cases hj : j = i
    · subst j
      simp [h]
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans
        (Finset.dvd_prod_of_mem (fun j => Nat.card (X j)) (Finset.mem_erase.mpr
          ⟨hj, Finset.mem_univ _⟩)))
  have im := congrArg (fun z => f z i) hp
  simp only [map_pow, map_div, Pi.pow_apply, Pi.div_apply, map_one, Pi.one_apply] at im
  exact div_eq_one.mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hm (orderOf_dvd_natCard _) (orderOf_dvd_of_pow_eq_one im)))

theorem autPi (cop : Pairwise fun i j => (Nat.card (X i)).Coprime (Nat.card (X j))) :
    Nonempty ((∀ i, MulAut (X i)) ≃* MulAut (∀ i, X i)) := by
  classical
  let F : (∀ i, MulAut (X i)) →* MulAut (∀ i, X i) :=
    { toFun := fun a => MulEquiv.piCongrRight a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro a b h
    funext i
    apply MulEquiv.ext
    intro x
    have eq := congrArg (fun e : MulAut (∀ i, X i) => e (Pi.mulSingle i x) i) h
    change a i ((Pi.mulSingle i x : ∀ j, X j) i) = b i ((Pi.mulSingle i x : ∀ j, X j) i) at eq
    simpa using eq
  · intro f
    let E (i : ι) : MulAut (X i) :=
      { toFun := fun x => f (Pi.mulSingle i x) i
        invFun := fun x => f.symm (Pi.mulSingle i x) i
        left_inv := by
          intro x
          refine (coordEq cop f.symm i _ (f (Pi.mulSingle i x)) (by simp)).trans ?_
          simp
        right_inv := by
          intro x
          refine (coordEq cop f i _ (f.symm (Pi.mulSingle i x)) (by simp)).trans ?_
          simp
        map_mul' := by
          intro x y
          simp [Pi.mulSingle_mul] }
    refine ⟨E, MulEquiv.ext fun x => funext fun i => ?_⟩
    exact coordEq cop f i (Pi.mulSingle i (x i)) x (by simp)
end Product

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

theorem sylAutPi (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    Nonempty ((∀ p : Pr G, MulAut (Syl G p)) ≃* MulAut G) := by
  obtain ⟨e⟩ := sylPi G
  have cop : Pairwise fun i j : Pr G => (Nat.card (Syl G i)).Coprime (Nat.card (Syl G j)) := by
    intro i j hij
    have : Fact (Nat.Prime i.val) := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    have : Fact (Nat.Prime j.val) := ⟨Nat.prime_of_mem_primeFactors j.property⟩
    exact IsPGroup.coprime_card_of_ne i j (fun h => hij (Subtype.ext h)) _ _
      (default : Sylow i G).isPGroup' (default : Sylow j G).isPGroup'
  obtain ⟨f⟩ := autPi (X := fun i : Pr G => ↥(Syl G i)) cop
  exact ⟨f.trans (MulAut.congr e)⟩

section Separation
open Subgroup
variable {p q : ℕ} [hp : Fact p.Prime] [Finite G]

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

theorem pCommute [Group.IsNilpotent G] [hq : Fact q.Prime] (hne : p ≠ q)
    {x y : G} (hx : x ^ p = 1) (hy : ∃ k : ℕ, y ^ q ^ k = 1) : Commute x y := by
  obtain ⟨k, hk⟩ := hy
  have hx' : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n := 1)
    (by rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hx)
  have hy' : IsPGroup q (zpowers y) := IsPGroup.of_card_dvd_pow (n := k)
    (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hk)
  obtain ⟨P,hP⟩ := hx'.exists_le_sylow
  obtain ⟨Q,hQ⟩ := hy'.exists_le_sylow
  exact commute_of_normal_of_disjoint _ _ (show P.Normal from inferInstance)
    (show Q.Normal from inferInstance)
    (IsPGroup.disjoint_of_ne p q hne _ _ P.isPGroup' Q.isPGroup')
    x y (hP (mem_zpowers _)) (hQ (mem_zpowers _))

omit [Finite G] in
theorem autPow (a : MulAut G) {x z : G} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']

omit hp [Finite G] in
theorem shear (f : G →* G) (h : ∀ x, f x ∈ center G) (hk : ∀ x, f (f x) = 1)
    (ht : ∀ x, f x ^ p = 1) :
    ∃ a : MulAut G, a ^ p = 1 ∧ ∀ x, a x = x * f x := by
  let a : MulAut G :=
    { toFun := fun x => x * f x
      invFun := fun x => x / f x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y,
          mul_assoc] }
  refine ⟨a, MulEquiv.ext fun x => ?_, fun _ => rfl⟩
  have hz : a (f x) = f x := by change f x * f (f x) = _; rw [hk, mul_one]
  rw [autPow a (x := x) rfl hz, ht, mul_one, MulAut.one_apply]

variable [Group.IsNilpotent (MulAut G)] [hq : Fact q.Prime]

theorem fixedShift (hg : IsPGroup p G) (hne : q ≠ p) (a : MulAut G) (ha : a ^ q = 1)
    {z : G} (hz : orderOf z = p) (hc : z ∈ center G) (D : Subgroup G) [D.Normal]
    (hd : D ≠ ⊤) (hzd : z ∈ D) (had : p = 2 ∨ ∀ x, x⁻¹ * a x ∈ D) : a z = z := by
  have : Nontrivial (G ⧸ D) := not_subsingleton_iff_nontrivial.mp
    (fun h => hd (QuotientGroup.subgroup_eq_top_of_subsingleton D h))
  have hcard := (Nat.card_zpowers z).trans hz
  obtain ⟨u, hu⟩ := primeQuotient (hg.to_quotient D) hcard
  let v := u.comp (QuotientGroup.mk' D)
  let f := (zpowers z).subtype.comp v
  have fmem (x : G) : f x ∈ zpowers z := (v x).property
  have fk (x : G) (hx : x ∈ D) : f x = 1 := by
    have hx' : QuotientGroup.mk' D x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change (zpowers z).subtype (u (QuotientGroup.mk' D x)) = 1
    rw [hx', map_one, map_one]
  obtain ⟨b,hb,hbx⟩ := shear f (fun x => zpowers_le.mpr hc (fmem x))
    (fun x => fk _ (zpowers_le.mpr hzd (fmem x)))
    (p := p) (fun x => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (fmem x)).trans (dvd_of_eq hz)))
  have hcomm := pCommute hne ha ⟨1, by simpa using hb⟩
  obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective D)) ⟨z,mem_zpowers _⟩
  have hx' : f x = z := congrArg Subtype.val hx
  have eq := DFunLike.congr_fun hcomm.eq x
  simp only [MulAut.mul_apply, hbx, map_mul, mul_right_inj] at eq
  rw [hx'] at eq
  rcases had with h2 | had
  · have hz1 := (orderOf_eq_prime_iff.mp hz).2
    have huq := (Nat.card_eq_two_iff' (1 : zpowers z)).mp (hcard.trans h2)
    have ha1 : f (a x) ≠ 1 := eq ▸ (a.map_ne_one_iff.mpr hz1)
    exact eq.trans (congrArg Subtype.val (huq.unique (y₁ := v (a x))
      (y₂ := ⟨z,mem_zpowers z⟩) (fun h => ha1 (congrArg Subtype.val h))
      (fun h => hz1 (congrArg Subtype.val h))))
  · have e := fk _ (had x)
    rw [map_mul, map_inv, hx', inv_mul_eq_one] at e
    exact eq.trans e.symm

theorem displacementCentral (hg : IsPGroup p G) (hne : q ≠ p)
    (a : MulAut G) (ha : a ^ q = 1) (x : G) : x⁻¹ * a x ∈ center G := by
  obtain ⟨k,hk⟩ := hg x
  have hx : (MulAut.conj x) ^ p ^ k = 1 := by rw [← map_pow, hk, map_one]
  have comm := pCommute hne ha ⟨k,hx⟩
  have ce : MulAut.conj (a x) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    obtain ⟨w,rfl⟩ := a.surjective y
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun comm.eq w
  have one : MulAut.conj (x⁻¹ * a x) = 1 := by rw [map_mul, map_inv, ce, inv_mul_cancel]
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show (x⁻¹ * a x) * y * (x⁻¹ * a x)⁻¹ = y from
      DFunLike.congr_fun one y)).symm

theorem noMove (hg : IsPGroup p G) (hne : q ≠ p)
    (a : MulAut G) (ha : a ^ q = 1) (hn : ¬ IsCyclic G)
    (hd : p = 2 ∨ ∃ D : Subgroup G, D.Normal ∧ D ≠ ⊤ ∧ ∀ x, x⁻¹ * a x ∈ D) : a = 1 := by
  apply MulEquiv.ext
  intro x
  change a x = x
  by_contra hx
  let d := x⁻¹ * a x
  have hd1 : d ≠ 1 := fun h => hx (inv_mul_eq_one.mp h).symm
  have hc : d ∈ center G := displacementCentral hg hne a ha x
  let k := orderOf d / p
  let z := d ^ k
  have hz : orderOf z = p := orderOf_pow_orderOf_div
    (hg.isOfFinOrder hp.out.ne_zero d).orderOf_pos.ne' (hg.dvd_orderOf hd1)
  have hzc : z ∈ center G := (center G).pow_mem hc k
  have hfix : a z = z := by
    rcases hd with h2 | ⟨D, hD, hdt, had⟩
    · have : (zpowers z).Normal := by
        constructor
        intro y hy w
        rw [mem_center_iff.mp (zpowers_le.mpr hzc hy) w, mul_assoc, mul_inv_cancel, mul_one]
        exact hy
      exact fixedShift hg hne a ha hz hzc _ (fun h =>
        hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z,h⟩)) (mem_zpowers _) (.inl h2)
    · exact fixedShift hg hne a ha hz hzc D hdt (D.pow_mem (had x) k) (.inr had)
  have hmove : a (x ^ k) = x ^ k * z := by
    have hxd : Commute x d := mem_center_iff.mp hc x
    rw [map_pow, show a x = x * d by simp [d], hxd.mul_pow]
  have eq := autPow a hmove hfix q
  rw [ha, MulAut.one_apply, eq_comm, mul_eq_left] at eq
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp
    (hz ▸ orderOf_dvd_of_pow_eq_one eq)).symm

theorem oddCommutative {A : Type} [CommGroup A] [Finite A] [Group.IsNilpotent (MulAut A)]
    (hg : IsPGroup p A) (hp2 : p ≠ 2) : IsCyclic A := by
  classical
  by_contra hn
  have : Nontrivial A := Nontrivial.of_not_isCyclic hn
  obtain ⟨ι, _, n, hn', ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  obtain ⟨x,hx⟩ := exists_ne (1 : A)
  obtain ⟨i,hi⟩ : ∃ i, e x i ≠ 1 := by
    by_contra! h
    exact hx (e.map_eq_one_iff.mp (funext h))
  let u := (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (n j))) i).comp e.toMonoidHom
  let v := e.symm.toMonoidHom.comp (MonoidHom.mulSingle
    (f := fun j => Multiplicative (ZMod (n j))) i)
  have uv (y : Multiplicative (ZMod (n i))) : u (v y) = y := by simp [u,v]
  let t (y : A) := v (u y) ^ 2 * y⁻¹
  have ut (y : A) : u (t y) = u y := by simp [t, uv, sq, mul_assoc]
  have tt (y : A) : t (t y) = y := by
    change v (u (t y)) ^ 2 * (t y)⁻¹ = _
    rw [ut]
    simp [t, mul_comm, mul_left_comm]
  let a : MulAut A :=
    { toFun := t
      invFun := t
      left_inv := tt
      right_inv := tt
      map_mul' := by intro y z; simp [t, mul_pow, mul_comm, mul_left_comm, mul_assoc] }
  have ha : a ^ 2 = 1 := by
    rw [sq]
    exact MulEquiv.ext tt
  have hd : u.ker ≠ ⊤ := fun h => hi (MonoidHom.mem_ker.mp
    (show x ∈ u.ker by rw [h]; trivial))
  have hnil : a = 1 := noMove hg hp2.symm a ha hn (.inr ⟨u.ker, inferInstance, hd, by
    intro y
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, show u (a y) = u y from ut y, inv_mul_cancel]⟩)
  apply hn
  apply isCyclic_of_injective u
  apply (MonoidHom.ker_eq_bot_iff u).mp
  apply eq_bot_iff.mpr
  intro y hy
  have ht : v (u y) ^ 2 * y⁻¹ = y := DFunLike.congr_fun hnil y
  rw [MonoidHom.mem_ker.mp hy, map_one, one_pow, one_mul] at ht
  have hy2 : y ^ 2 = 1 := by simpa only [sq, ht] using inv_mul_cancel y
  exact mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hg.orderOf_coprime ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2) y)
    dvd_rfl (orderOf_dvd_of_pow_eq_one hy2)))

theorem oddNoncyclic (hg : IsPGroup p G) (hp2 : p ≠ 2) (hn : ¬ IsCyclic G) :
    ¬ IsMulCommutative G := by
  intro h
  let : CommGroup G := { ‹Group G› with mul_comm := h.is_comm.comm }
  exact hn (oddCommutative hg hp2)

theorem autPrimary (hg : IsPGroup p G) (hn : ¬ IsCyclic G) : IsPGroup p (MulAut G) := by
  apply (isPGroup_iff_primeFactors_card_subset hp.out.ne_zero).mpr
  intro r hr
  have hpr := Nat.prime_of_mem_primeFactors hr
  have : Fact r.Prime := ⟨hpr⟩
  by_cases hne : r = p
  · exact hne.symm ▸ hp.out.mem_primeFactors_self
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' r (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨ap,an⟩ := orderOf_eq_prime_iff.mp ha
  refine (an (noMove hg hne a ap hn ?_)).elim
  by_cases h2 : p = 2
  · exact .inl h2
  exact .inr ⟨center G, inferInstance,
    fun h => oddNoncyclic hg h2 hn (center_eq_top_iff.mp h),
    displacementCentral hg hne a ap⟩

theorem autNoncyclic (hg : IsPGroup p G) (hp2 : p ≠ 2) (hn : ¬ IsCyclic G) :
    ¬ IsCyclic (MulAut G) := by
  intro hc
  apply oddNoncyclic hg hp2 hn
  apply MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (MulAut.conj : G →* MulAut G)
  intro x hx
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y)).symm

end Separation

theorem primaryTwo [Finite G] [Group.IsNilpotent (MulAut G)] (hg : IsPGroup 2 G) :
    IsPGroup 2 (MulAut G) := by
  by_cases h : IsCyclic G
  · obtain ⟨a,ha⟩ := hg.exists_card_eq
    rw [IsPGroup.iff_card,IsCyclic.card_mulAut,ha]
    cases a with
    | zero => exact ⟨0,by simp⟩
    | succ a => exact ⟨a,by simp [Nat.totient_prime_pow_succ Nat.prime_two]⟩
  exact autPrimary hg h

theorem cyclic_embed {p : ℕ} [Fact p.Prime] [Finite H] (f : G →* H)
    (hf : Function.Injective f) (hg : IsPGroup p G) (h : IsCyclic (Syl H p)) :
    IsCyclic G := by
  have hr : IsPGroup p f.range := hg.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨P,hP⟩ := hr.exists_le_sylow
  let e := P.equiv (default : Sylow p H)
  have : IsCyclic P := isCyclic_of_injective e.toMonoidHom e.injective
  have : IsCyclic f.range := isCyclic_of_injective (Subgroup.inclusion hP)
    (Subgroup.inclusion_injective hP)
  exact isCyclic_of_injective f.rangeRestrict (fun _ _ h => hf (congrArg Subtype.val h))

theorem large_coord {ι : Type} {X : ι → Type} [∀ i, Group (X i)] {p : ℕ}
    (hp : p.Prime) (x : ∀ i, X i) {a : ℕ} (hx : orderOf x = p^(a+1)) :
    ∃ i, orderOf (x i) = p^(a+1) := by
  by_contra! h
  have ht : x ^ p ^ a = 1 := by
    funext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    have hd : orderOf (x i) ∣ p^(a+1) := by
      rw [← hx]
      exact orderOf_map_dvd (Pi.evalMonoidHom X i) x
    obtain ⟨b,hb,hb'⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hne : b ≠ a+1 := fun e => h i (hb'.trans (congrArg (p ^ ·) e))
    rw [hb']
    exact pow_dvd_pow p (by omega)
  have hl := orderOf_le_of_pow_eq_one (pow_pos hp.pos a) ht
  rw [hx] at hl
  exact (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)).not_ge hl

def CyclicBound (G : Type) [Group G] (b : ℕ) : Prop :=
  ∀ p : Pr G, p.val ≠ 2 → IsCyclic (Syl G p) → Nat.card (Syl G p) ≤ b

lemma sylBig [Finite G] (p : Pr G) : 1 < Nat.card (Syl G p) := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have : Fact p.val.Prime := ⟨hp⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos
    ((default : Sylow p G).dvd_card_of_dvd_card (Nat.dvd_of_mem_primeFactors p.property)))

/- A cyclic odd output Sylow has a generator whose full order occurs in one
input automorphism factor. This input is again cyclic odd, and strictly larger. -/
theorem bound_step [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {b : ℕ} (h : CyclicBound G (b+1)) (e : MulAut G ≃* H) : CyclicBound H b := by
  classical
  intro p hp2 hcy
  have hp := Nat.prime_of_mem_primeFactors p.property
  have : Fact p.val.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Syl H p)
  obtain ⟨a,ha⟩ := (default : Sylow p H).isPGroup'.exists_card_eq
  have hbig := sylBig p
  cases a with
  | zero => simp [ha] at hbig
  | succ a =>
    obtain ⟨r⟩ := sylAutPi G
    let s := r.trans e
    let x := s.symm (z : H)
    have hx : orderOf x = p.val^(a+1) :=
      (orderOf_injective s.symm.toMonoidHom s.symm.injective (z : H)).trans
        ((orderOf_injective (Syl H p).subtype Subtype.coe_injective z).trans (hz.trans ha))
    obtain ⟨q,hq⟩ := large_coord hp x hx
    have hqp := Nat.prime_of_mem_primeFactors q.property
    have : Fact q.val.Prime := ⟨hqp⟩
    have hpg := (default : Sylow q G).isPGroup'
    have hprod : Group.IsNilpotent (∀ i : Pr G, MulAut (Syl G i)) :=
      Group.nilpotent_of_mulEquiv s.symm
    have : Group.IsNilpotent (MulAut (Syl G q)) :=
      Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun i : Pr G => MulAut (Syl G i)) q)
        (fun a => ⟨Pi.mulSingle q a,by simp⟩)
    have same (hA : IsPGroup q.val (MulAut (Syl G q))) : p.val = q.val := by
      obtain ⟨k,hk⟩ := hA.exists_orderOf_eq_pow (x q)
      apply (Nat.prime_dvd_prime_iff_eq hp hqp).mp
      apply hp.dvd_of_dvd_pow (n := k)
      rw [← hk,hq]
      exact dvd_pow_self _ (by omega)
    have hq2 : q.val ≠ 2 := by
      intro hh
      have h₂ : IsPGroup 2 (Syl G q) := by rw [← hh]; exact hpg
      have hA : IsPGroup q.val (MulAut (Syl G q)) := by
        have ha := primaryTwo h₂
        exact Eq.mpr (congrArg (fun n => IsPGroup n (MulAut (Syl G q))) hh) ha
      exact hp2 ((same hA).trans hh)
    have hqc : IsCyclic (Syl G q) := by
      by_contra hn
      have hA := autPrimary hpg hn
      have heq := same hA
      apply autNoncyclic hpg hq2 hn
      let f := s.toMonoidHom.comp (MonoidHom.mulSingle (f := fun i : Pr G => MulAut (Syl G i)) q)
      exact cyclic_embed f (s.injective.comp
        (Pi.mulSingle_injective (M := fun i : Pr G => MulAut (Syl G i)) q))
        (show IsPGroup p.val (MulAut (Syl G q)) by rw [heq]; exact hA) hcy
    have hc : Nat.card (Syl H p) ≤ Nat.card (MulAut (Syl G q)) := by
      rw [ha,← hq]
      exact orderOf_le_card
    rw [IsCyclic.card_mulAut] at hc
    have lt := hc.trans_lt (Nat.totient_lt _ (sylBig q))
    have le := h q hq2 hqc
    omega

theorem cycle_bound (hc : OnCycle G) (hn : Group.IsNilpotent G) : CyclicBound G 0 := by
  have : Finite G := hc.1
  have reduceBound (b : ℕ) (h : CyclicBound G (b+1)) : CyclicBound G b := by
    have aux (i : ℕ) : CyclicBound (Level G i) (b+1) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        have : Finite (Level G i) := (levelCycle hc i).1
        have : Group.IsNilpotent (Level G i) := levelNil hc hn i
        have : Group.IsNilpotent (MulAut (Level G i)) := levelNil hc hn (i+1)
        have hs := bound_step ih (MulEquiv.refl (MulAut (Level G i)))
        exact fun p hp hp' => (hs p hp hp').trans (Nat.le_succ _)
    obtain ⟨d,hd,⟨e⟩⟩ := hc.2.2
    cases d with
    | zero => omega
    | succ d =>
      have : Finite (Level G d) := (levelCycle hc d).1
      have : Group.IsNilpotent (Level G d) := levelNil hc hn d
      exact bound_step (aux d) e
  have go (b : ℕ) (h : CyclicBound G b) : CyclicBound G 0 := by
    induction b with
    | zero => exact h
    | succ b ih => exact ih (reduceBound b h)
  apply go (Nat.card G)
  intro p _ _
  exact Nat.le_of_dvd Nat.card_pos (Syl G p).card_subgroup_dvd_card

section Coordinates
variable {ι : Type} {X Y : ι → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)]

theorem extract (cop : ∀ i j, i ≠ j → (Nat.card (X i)).Coprime (Nat.card (Y j)))
    (e : (∀ i, X i) ≃* (∀ i, Y i)) (i : ι) : Nonempty (X i ≃* Y i) := by
  classical
  have off {A B : ι → Type} [∀ j, Group (A j)] [∀ j, Group (B j)]
      (co : ∀ j k, j ≠ k → (Nat.card (A j)).Coprime (Nat.card (B k)))
      (f : (∀ j, A j) ≃* (∀ j, B j)) (x : A i) :
      f (Pi.mulSingle i x) = Pi.mulSingle i (f (Pi.mulSingle i x) i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    rw [Pi.mulSingle_eq_of_ne hj]
    let g := (Pi.evalMonoidHom B j).comp
      (f.toMonoidHom.comp (MonoidHom.mulSingle (f := A) i))
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (co i j (Ne.symm hj))
      ((orderOf_map_dvd g x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard _))
  refine ⟨{ toFun := fun x => e (Pi.mulSingle i x) i
            invFun := fun y => e.symm (Pi.mulSingle i y) i
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro x
    dsimp only
    rw [← off cop e x]
    simp
  · intro y
    dsimp only
    rw [← off (fun j k h => (cop k j h.symm).symm) e.symm y]
    simp
  · intro x y
    simp [Pi.mulSingle_mul]
end Coordinates

theorem pCop [Finite G] [Finite H] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : p ≠ q) (a : IsPGroup p G) (b : IsPGroup q H) :
    Nat.Coprime (Nat.card G) (Nat.card H) := by
  obtain ⟨_,ha⟩ := a.exists_card_eq
  obtain ⟨_,hb⟩ := b.exists_card_eq
  rw [ha,hb]
  exact Nat.coprime_pow_primes _ _ hp.out hq.out h

theorem piTower [Finite G] (hc : OnCycle G) (hn : Group.IsNilpotent G) (n : ℕ) :
    Nonempty ((∀ p : Pr G, Level (Syl G p) n) ≃* Level G n) ∧
    ∀ p : Pr G, IsPGroup p (Level (Syl G p) n) ∧
      (p.val ≠ 2 → ¬ IsCyclic (Level (Syl G p) n)) := by
  classical
  induction n with
  | zero =>
    refine ⟨sylPi G,fun p => ⟨(default : Sylow p G).isPGroup',fun hp h => ?_⟩⟩
    exact (Nat.not_lt_of_le (cycle_bound hc hn p hp h)) (Nat.zero_lt_of_lt (sylBig p))
  | succ n ih =>
    obtain ⟨⟨r⟩,h⟩ := ih
    let A (p : Pr G) := Level (Syl G p) n
    let : ∀ i, Group (A i) := fun i => levelGroup (Syl G i) n
    have fin : ∀ i, Finite (A i) := fun i => level_finite _
    have cop : Pairwise fun i j : Pr G => (Nat.card (A i)).Coprime (Nat.card (A j)) := by
      intro i j hij
      have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
      have : Fact j.val.Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
      exact pCop (fun e => hij (Subtype.ext e)) (h i).1 (h j).1
    obtain ⟨a⟩ := autPi (X := A) cop
    let s := a.trans (MulAut.congr r)
    refine ⟨⟨s⟩,?_⟩
    have : Group.IsNilpotent (MulAut (Level G n)) := levelNil hc hn (n+1)
    have : Group.IsNilpotent (∀ i, MulAut (A i)) := Group.nilpotent_of_mulEquiv s.symm
    intro p
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    have : Group.IsNilpotent (MulAut (A p)) :=
      Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun i => MulAut (A i)) p)
        (fun x => ⟨Pi.mulSingle p x, by simp⟩)
    change IsPGroup p.val (MulAut (A p)) ∧ (p.val ≠ 2 → ¬ IsCyclic (MulAut (A p)))
    have hp : IsPGroup p.val (A p) := (h p).1
    refine ⟨?_,fun h2 => autNoncyclic hp h2 ((h p).2 h2)⟩
    by_cases h2 : p.val = 2
    · exact Eq.mpr (congrArg (fun m => IsPGroup m (MulAut (A p))) h2)
        (primaryTwo (Eq.mp (congrArg (fun m => IsPGroup m (A p)) h2) hp))
    exact autPrimary hp ((h p).2 h2)

theorem nil_case (hn : Group.IsNilpotent G) (hc : OnCycle G) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  classical
  have : Finite G := hc.1
  obtain ⟨n,hn',⟨r⟩⟩ := hc.2.2
  obtain ⟨⟨s⟩,h⟩ := piTower hc hn n
  obtain ⟨e⟩ := sylPi G
  have vary : ∃ p : Pr G, IsEmpty (MulAut (Syl G p) ≃* (Syl G p)) := by
    by_contra! hv
    obtain ⟨a⟩ := sylAutPi G
    exact hc.2.1.false ((a.symm.trans (MulEquiv.piCongrRight fun p => (hv p).some)).trans e)
  obtain ⟨p,hp⟩ := vary
  refine ⟨p,Syl G p,inferInstance,Nat.prime_of_mem_primeFactors p.property,
    ⟨inferInstance,hp,n,hn',?_⟩,(default : Sylow p G).isPGroup'⟩
  apply extract (X := fun i : Pr G => Level (Syl G i) n)
    (Y := fun i : Pr G => ↥(Syl G i)) _ ((s.trans r).trans e.symm) p
  intro i j hij
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have : Fact j.val.Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  have : Finite (Level (Syl G i) n) := level_finite _
  exact pCop (fun eq => hij (Subtype.ext eq)) (h i).1 (default : Sylow j G).isPGroup'

end Direct.PrimeReduction


/- Even-abelianization (twisted) case, Route B: split the nilpotent factor into
its 2-part and odd part, measure the 2-part by the largest elementary abelian
2-subgroup, and pull an odd Sylow cycle out of the odd part. -/
namespace Twist
open Subgroup Direct Direct.PrimeReduction
attribute [local instance] Direct.levelGroup Direct.centerComm Direct.finiteNext

variable {K X Y P T : Type} [Group K] [Group X] [Group Y] [Group P] [Group T]

def IsEl (H : Subgroup X) : Prop := ∀ x ∈ H, x * x = 1

noncomputable def eaSize (X : Type) [Group X] : ℕ :=
  sSup {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n}



theorem isEl_bot : IsEl (⊥ : Subgroup X) := by
  intro x hx
  rw [Subgroup.mem_bot.mp hx, one_mul]

theorem ea_bdd [Finite X] : BddAbove {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n} :=
  ⟨Nat.card X, by rintro n ⟨H, -, rfl⟩; exact Subgroup.card_le_card_group H⟩

theorem le_ea [Finite X] (H : Subgroup X) (hH : IsEl H) : Nat.card H ≤ eaSize X :=
  le_csSup ea_bdd ⟨H, hH, rfl⟩

theorem ea_spec [Finite X] : ∃ H : Subgroup X, IsEl H ∧ Nat.card H = eaSize X :=
  Nat.sSup_mem (s := {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n})
    ⟨1, ⊥, isEl_bot, Subgroup.card_bot⟩ ea_bdd

theorem el_of_isEl {H : Subgroup X} (hH : IsEl H) (a : H) : a * a = 1 :=
  Subtype.ext (hH a a.2)

theorem le_ea_hom [Finite Y] {A : Type} [Group A] (hA : ∀ a : A, a * a = 1) (f : A →* Y)
    (hf : Function.Injective f) : Nat.card A ≤ eaSize Y := by
  rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
  apply le_ea
  rintro _ ⟨a, rfl⟩
  rw [← map_mul, hA, map_one]

theorem ea_map [Finite X] [Finite Y] (f : X →* Y) (hf : Function.Injective f) :
    eaSize X ≤ eaSize Y := by
  obtain ⟨H, hH, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact le_ea_hom (el_of_isEl hH) (f.comp H.subtype) (hf.comp Subtype.val_injective)

theorem ea_congr [Finite X] [Finite Y] (e : X ≃* Y) : eaSize X = eaSize Y :=
  le_antisymm (ea_map e.toMonoidHom e.injective) (ea_map e.symm.toMonoidHom e.symm.injective)

theorem ea_pos [Finite X] : 1 ≤ eaSize X := by
  have h := le_ea (⊥ : Subgroup X) isEl_bot
  rwa [Subgroup.card_bot] at h

theorem ea_prod [Finite X] [Finite Y] : eaSize (X × Y) = eaSize X * eaSize Y := by
  apply le_antisymm
  · obtain ⟨E, hE, hc⟩ := ea_spec (X := X × Y)
    rw [← hc]
    let φ : E →* X := (MonoidHom.fst X Y).comp E.subtype
    have h1 : Nat.card E = Nat.card φ.ker * Nat.card φ.range := by
      rw [← Subgroup.index_ker, Subgroup.card_mul_index]
    have h2 : Nat.card φ.range ≤ eaSize X := by
      apply le_ea
      rintro _ ⟨a, rfl⟩
      rw [← map_mul, el_of_isEl hE, map_one]
    let ψ : φ.ker →* Y := (MonoidHom.snd X Y).comp (E.subtype.comp φ.ker.subtype)
    have hψ : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro k hk
      have hk' : φ k = 1 := k.2
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hk' hk
    have h3 : Nat.card φ.ker ≤ eaSize Y :=
      le_ea_hom (fun a => Subtype.ext (el_of_isEl hE a)) ψ hψ
    rw [h1, mul_comm]
    exact Nat.mul_le_mul h2 h3
  · obtain ⟨A, hA, ha⟩ := ea_spec (X := X)
    obtain ⟨B, hB, hb⟩ := ea_spec (X := Y)
    rw [← ha, ← hb, ← Nat.card_prod]
    refine le_ea_hom (fun a => Prod.ext (el_of_isEl hA a.1) (el_of_isEl hB a.2))
      (MonoidHom.prodMap A.subtype B.subtype) ?_
    intro a b h
    exact Prod.ext (Subtype.val_injective (congrArg Prod.fst h))
      (Subtype.val_injective (congrArg Prod.snd h))

theorem ea_odd [Finite X] (h : Odd (Nat.card X)) : eaSize X = 1 := by
  apply le_antisymm _ ea_pos
  obtain ⟨E, hE, hc⟩ := ea_spec (X := X)
  rw [← hc]
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    ((Subgroup.one_lt_card_iff_ne_bot E).mp hlt)
  have ha' : (a : X) ≠ 1 := fun h' => ha (Subtype.ext h')
  have ho : orderOf (a : X) = 2 := orderOf_eq_prime (by rw [sq]; exact hE a a.2) ha'
  have hd := orderOf_dvd_natCard (a : X)
  rw [ho] at hd
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

theorem ea_even [Finite X] (h : ¬ Odd (Nat.card X)) : 2 ≤ eaSize X := by
  have hd : 2 ∣ Nat.card X := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h2 : Nat.card (zpowers x) = 2 := by rw [Nat.card_zpowers, hx]
  rw [← h2]
  apply le_ea
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_add, ← two_mul, zpow_mul, zpow_two, ← sq, ← hx, pow_orderOf_eq_one, one_zpow]

omit [Group T] in
theorem cop2 [Finite P] (hP : IsPGroup 2 P) (hT : Odd (Nat.card T)) :
    (Nat.card P).Coprime (Nat.card T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  rw [ha]
  exact Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hT)

theorem coord_triv {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [Finite B]
    [Finite C] (f : A × B →* C × D) (cop : (Nat.card C).Coprime (Nat.card B)) (y : B) :
    (f (1, y)).1 = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_natCard _)
  exact (orderOf_map_dvd ((MonoidHom.fst C D).comp (f.comp (MonoidHom.inr A B))) y).trans
    (orderOf_dvd_natCard y)

theorem bin_extract {X₁ Y₁ X₂ Y₂ : Type} [Group X₁] [Group Y₁] [Group X₂] [Group Y₂]
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂] (e : X₁ × Y₁ ≃* X₂ × Y₂)
    (c₁ : (Nat.card X₂).Coprime (Nat.card Y₁)) (c₂ : (Nat.card X₁).Coprime (Nat.card Y₂)) :
    Nonempty (Y₁ ≃* Y₂) := by
  have inj : ∀ {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [Finite B] [Finite C]
      (f : A × B ≃* C × D), (Nat.card C).Coprime (Nat.card B) →
      Function.Injective ((MonoidHom.snd C D).comp (f.toMonoidHom.comp (MonoidHom.inr A B))) := by
    intro A B C D _ _ _ _ _ _ f cop
    rw [injective_iff_map_eq_one]
    intro y hy
    have h1 := coord_triv f.toMonoidHom cop y
    have h2 : f (1, y) = f 1 := by rw [map_one]; exact Prod.ext h1 hy
    exact congrArg Prod.snd (f.injective h2)
  have i₁ := inj e c₁
  have i₂ := inj e.symm c₂
  have hc := le_antisymm (Nat.card_le_card_of_injective _ i₁) (Nat.card_le_card_of_injective _ i₂)
  exact ⟨MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr ⟨i₁, hc⟩)⟩


theorem hom_triv {A C : Type} [Group A] [Group C] [Finite A] [Finite C] (f : A →* C)
    (cop : (Nat.card A).Coprime (Nat.card C)) (x : A) : f x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x)))

theorem nextCongr (e : X ≃* Y) : Nonempty (Next K X ≃* Next K Y) :=
  ⟨SemidirectProduct.congr (Subgroup.centerCongr e).monoidHomCongrRight (MulAut.congr e)
    (fun g => by
      refine MulEquiv.ext fun u => MonoidHom.ext fun k => Subtype.ext ?_
      change e (g (u k : X)) = e (g (e.symm (e (u k : X))))
      rw [MulEquiv.symm_apply_apply])⟩

def pairS (u : Shear K X) (v : Shear K Y) : Shear K (X × Y) where
  toFun k := ⟨((u k : X), (v k : Y)), by
    rw [Subgroup.center_prod]; exact Subgroup.mem_prod.mpr ⟨(u k).2, (v k).2⟩⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_mul' a b := Subtype.ext (Prod.ext (by simp) (by simp))

def pairN : Next K X × Next K Y →* Next K (X × Y) where
  toFun z := ⟨pairS z.1.left z.2.left, MulEquiv.prodCongr z.1.right z.2.right⟩
  map_one' := SemidirectProduct.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
    (MulEquiv.ext fun _ => rfl)
  map_mul' _ _ := SemidirectProduct.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
    (MulEquiv.ext fun _ => rfl)

theorem pairN_inj : Function.Injective (pairN (K := K) (X := X) (Y := Y)) := by
  rintro ⟨⟨u, a⟩, ⟨v, b⟩⟩ ⟨⟨u', a'⟩, ⟨v', b'⟩⟩ h
  have hl : ∀ k, (u k : X) = u' k ∧ (v k : Y) = v' k := fun k =>
    Prod.ext_iff.mp (congrArg Subtype.val (DFunLike.congr_fun (congrArg SemidirectProduct.left h) k))
  have hr : ∀ x y, (a x, b y) = (a' x, b' y) := fun x y =>
    DFunLike.congr_fun (congrArg SemidirectProduct.right h) (x, y)
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
  · exact MonoidHom.ext fun k => Subtype.ext (hl k).1
  · exact MulEquiv.ext fun x => (Prod.ext_iff.mp (hr x 1)).1
  · exact MonoidHom.ext fun k => Subtype.ext (hl k).2
  · exact MulEquiv.ext fun y => (Prod.ext_iff.mp (hr 1 y)).2

theorem pairN_surj [Finite X] [Finite Y] (cop : (Nat.card X).Coprime (Nat.card Y)) :
    Function.Surjective (pairN (K := K) (X := X) (Y := Y)) := by
  rintro ⟨w, g⟩
  have h2 (g : MulAut (X × Y)) (x : X) : (g (x, 1)).2 = 1 :=
    hom_triv ((MonoidHom.snd X Y).comp (g.toMonoidHom.comp (MonoidHom.inl X Y))) cop x
  have h1 (g : MulAut (X × Y)) (y : Y) : (g (1, y)).1 = 1 :=
    hom_triv ((MonoidHom.fst X Y).comp (g.toMonoidHom.comp (MonoidHom.inr X Y))) cop.symm y
  let a : MulAut X :=
    { toFun := fun x => (g (x, 1)).1
      invFun := fun x => (g.symm (x, 1)).1
      left_inv := by
        intro x
        have : ((g (x, 1)).1, (1 : Y)) = g (x, 1) := Prod.ext rfl (h2 g x).symm
        simp only [this, MulEquiv.symm_apply_apply]
      right_inv := by
        intro x
        have : ((g.symm (x, 1)).1, (1 : Y)) = g.symm (x, 1) := Prod.ext rfl (h2 g.symm x).symm
        simp only [this, MulEquiv.apply_symm_apply]
      map_mul' := by
        intro x y
        have : ((x * y : X), (1 : Y)) = (x, 1) * (y, 1) := by simp
        simp only [this, map_mul, Prod.fst_mul] }
  let b : MulAut Y :=
    { toFun := fun y => (g (1, y)).2
      invFun := fun y => (g.symm (1, y)).2
      left_inv := by
        intro y
        have : ((1 : X), (g (1, y)).2) = g (1, y) := Prod.ext (h1 g y).symm rfl
        simp only [this, MulEquiv.symm_apply_apply]
      right_inv := by
        intro y
        have : ((1 : X), (g.symm (1, y)).2) = g.symm (1, y) := Prod.ext (h1 g.symm y).symm rfl
        simp only [this, MulEquiv.apply_symm_apply]
      map_mul' := by
        intro x y
        have : ((1 : X), (x * y : Y)) = (1, x) * (1, y) := by simp
        simp only [this, map_mul, Prod.snd_mul] }
  have hw (k : K) : (w k : X × Y) ∈ (center X).prod (center Y) := by
    rw [← Subgroup.center_prod]; exact (w k).2
  let u : Shear K X :=
    { toFun := fun k => ⟨(w k : X × Y).1, (Subgroup.mem_prod.mp (hw k)).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  let v : Shear K Y :=
    { toFun := fun k => ⟨(w k : X × Y).2, (Subgroup.mem_prod.mp (hw k)).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp) }
  refine ⟨(⟨u, a⟩, ⟨v, b⟩), SemidirectProduct.ext (MonoidHom.ext fun k => Subtype.ext rfl)
    (MulEquiv.ext fun ⟨x, y⟩ => ?_)⟩
  have hxy : ((x, y) : X × Y) = (x, 1) * (1, y) := by simp
  change ((g (x, 1)).1, (g (1, y)).2) = g (x, y)
  rw [hxy, map_mul]
  exact Prod.ext (by simp [h1]) (by simp [h2])

theorem split [Finite K] [Finite P] [Finite T] (cop : (Nat.card P).Coprime (Nat.card T)) :
    Nonempty (Next K (P × T) ≃* Next K P × Next K T) :=
  ⟨(MulEquiv.ofBijective pairN ⟨pairN_inj, pairN_surj cop⟩).symm⟩

theorem nextEmb (X Y : Type) [Group X] [Group Y] :
    ∃ f : Next K Y →* Next K (X × Y), Function.Injective f :=
  ⟨(pairN (K := K) (X := X) (Y := Y)).comp (MonoidHom.inr _ _),
    pairN_inj.comp (fun _ _ h => congrArg Prod.snd h)⟩

theorem shear_odd_pow [Finite T] (u : Shear K T) : u ^ Nat.card T = 1 :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow, pow_card_eq_one']; rfl)

theorem inverted_shear_odd {m : ℕ} (ho : Odd m) (h : Group.IsNilpotent (Next K X))
    (s : MulAut X) (t : Shear K X) (hm : t ^ m = 1)
    (hi : ∀ k, s (t k) = (t k : X)⁻¹) : t = 1 := by
  have ha : action K X s t = t⁻¹ := MonoidHom.ext fun k => Subtype.ext (hi k)
  have he : (SemidirectProduct.inl t : Next K X) = 1 := by
    apply inverted ho h _ (SemidirectProduct.inr s)
    · rw [← map_pow, hm, map_one]
    · rw [← map_inv]
      apply SemidirectProduct.ext
      · simp [ha]
      · simp
  exact congrArg SemidirectProduct.left he

theorem untwist_odd [Finite K] [Finite T] (ho : Odd (Nat.card T))
    (h : Group.IsNilpotent (Next K (Next K T))) : Nonempty (Next K T ≃* MulAut T) := by
  have hz (u : Shear K T) : (SemidirectProduct.inl u : Next K T) ∈ center (Next K T) := by
    apply inverted_central ho h (flipShear K T)
    · rw [← map_pow, shear_odd_pow, map_one]
    · rw [← map_inv]
      rfl
  have hu (u : Shear K T) : u = 1 := by
    obtain ⟨b, k, hk⟩ := lift_shear u
    let t : Shear K (Next K T) :=
      (SemidirectProduct.inl.comp b).codRestrict _ (fun a => hz (b a))
    have ht : t = 1 := by
      apply inverted_shear_odd ho h (flipShear K T)
      · refine MonoidHom.ext fun a => Subtype.ext ?_
        rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow]
        change (SemidirectProduct.inl (b a) : Next K T) ^ Nat.card T = 1
        rw [← map_pow, shear_odd_pow, map_one]
      · intro a
        change flipShear K T (SemidirectProduct.inl (b a)) = (SemidirectProduct.inl (b a))⁻¹
        rw [← map_inv]
        rfl
    rw [← hk]
    exact congrArg (fun z : center (Next K T) => z.val.left) (DFunLike.congr_fun ht k)
  refine ⟨MulEquiv.ofBijective SemidirectProduct.rightHom
    ⟨?_, SemidirectProduct.rightHom_surjective⟩⟩
  intro a b h
  exact SemidirectProduct.ext ((hu a.left).trans (hu b.left).symm) h

theorem next_two [Finite K] [Finite P] (hP : IsPGroup 2 P) (h : Group.IsNilpotent (Next K P)) :
    IsPGroup 2 (Next K P) := by
  have : Group.IsNilpotent (MulAut P) := Group.nilpotent_of_surjective (h := h)
    SemidirectProduct.rightHom SemidirectProduct.rightHom_surjective
  have hA : IsPGroup 2 (MulAut P) := primaryTwo hP
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  intro x
  obtain ⟨a, ha⟩ := hA x.right
  refine ⟨a + n, ?_⟩
  have hr : (x ^ 2 ^ a).right = 1 :=
    (map_pow (SemidirectProduct.rightHom : Next K P →* MulAut P) x (2 ^ a)).trans ha
  have hx : x ^ 2 ^ a = SemidirectProduct.inl (x ^ 2 ^ a).left :=
    SemidirectProduct.ext rfl (by rw [hr]; rfl)
  have hs : (x ^ 2 ^ a).left ^ 2 ^ n = 1 := MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.pow_apply, SubmonoidClass.coe_pow, ← hn, pow_card_eq_one']; rfl)
  rw [pow_add, pow_mul, hx, ← map_pow, hs, map_one]

theorem decomp [Finite X] (hn : Group.IsNilpotent X) :
    ∃ (P T : Type) (_ : Group P) (_ : Group T), Finite P ∧ Finite T ∧ IsPGroup 2 P ∧
      Odd (Nat.card T) ∧ Nonempty (X ≃* P × T) := by
  classical
  let P := ∀ q : {q : Pr X // q.val = 2}, Syl X q.val.val
  let T := ∀ q : {q : Pr X // ¬ q.val = 2}, Syl X q.val.val
  let E : (∀ q : Pr X, Syl X q.val) ≃* P × T :=
    { Equiv.piEquivPiSubtypeProd (fun q : Pr X => q.val = 2) (fun q => Syl X q.val) with
      map_mul' := fun _ _ => rfl }
  have hP : IsPGroup 2 P := by
    intro x
    by_cases hne : Nonempty {q : Pr X // q.val = 2}
    · obtain ⟨i⟩ := hne
      have : Fact (Nat.Prime i.val.val) := ⟨Nat.prime_of_mem_primeFactors i.val.property⟩
      obtain ⟨k, hk⟩ := (default : Sylow i.val.val X).isPGroup' (x i)
      refine ⟨k, funext fun j => ?_⟩
      have hj : j = i := Subtype.ext (Subtype.ext (j.2.trans i.2.symm))
      have e2 : (2 : ℕ) ^ k = i.val.val ^ k := by rw [i.2]
      rw [hj, Pi.pow_apply, Pi.one_apply, e2]
      exact hk
    · exact ⟨0, funext fun j => (hne ⟨j⟩).elim⟩
  have hT : Odd (Nat.card T) := by
    rw [← Nat.coprime_two_left, Nat.card_pi]
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    have hp := Nat.prime_of_mem_primeFactors j.val.property
    have : Fact (Nat.Prime j.val.val) := ⟨hp⟩
    obtain ⟨k, hk⟩ := (default : Sylow j.val.val X).isPGroup'.exists_card_eq
    have hk' : Nat.card (Syl X j.val.val) = j.val.val ^ k := hk
    rw [hk']
    exact Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hp).mpr (fun h => j.2 h.symm))
  obtain ⟨s⟩ := sylPi X
  exact ⟨P, T, inferInstance, inferInstance, inferInstance, inferInstance, hP, hT,
    ⟨s.symm.trans E⟩⟩

theorem nil_case' (hn : Group.IsNilpotent X) (hc : OnCycle X) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ∣ Nat.card X ∧ OnCycle H ∧
      IsPGroup p H := by
  classical
  have : Finite X := hc.1
  obtain ⟨n, hn', ⟨r⟩⟩ := hc.2.2
  obtain ⟨⟨s⟩, h⟩ := piTower hc hn n
  obtain ⟨e⟩ := sylPi X
  have vary : ∃ p : Pr X, IsEmpty (MulAut (Syl X p) ≃* (Syl X p)) := by
    by_contra! hv
    obtain ⟨a⟩ := sylAutPi X
    exact hc.2.1.false ((a.symm.trans (MulEquiv.piCongrRight fun p => (hv p).some)).trans e)
  obtain ⟨p, hp⟩ := vary
  refine ⟨p, Syl X p, inferInstance, Nat.prime_of_mem_primeFactors p.property,
    Nat.dvd_of_mem_primeFactors p.property,
    ⟨inferInstance, hp, n, hn', ?_⟩, (default : Sylow p X).isPGroup'⟩
  apply extract (X := fun i : Pr X => Level (Syl X i) n)
    (Y := fun i : Pr X => ↥(Syl X i)) _ ((s.trans r).trans e.symm) p
  intro i j hij
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have : Fact j.val.Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  have : Finite (Level (Syl X i) n) := level_finite _
  exact pCop (fun eq => hij (Subtype.ext eq)) (h i).1 (default : Sylow j X).isPGroup'


abbrev C2 := Multiplicative (ZMod 2)

theorem c2_card : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem c2_sq (a : C2) : a * a = 1 := by
  revert a; decide

theorem c2_cases (a : C2) : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  revert a; decide

theorem pow_mod_two {g : X} (hg : g * g = 1) (n : ℕ) : g ^ n = g ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq, hg, one_pow, mul_one]

def c2pow (g : X) (hg : g * g = 1) : C2 →* X where
  toFun a := g ^ (Multiplicative.toAdd a).val
  map_one' := pow_zero g
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_mod_two hg, pow_add]

theorem c2pow_apply (g : X) (hg : g * g = 1) (a : C2) :
    c2pow g hg a = g ^ (Multiplicative.toAdd a).val := rfl

theorem c2pow_gen (g : X) (hg : g * g = 1) : c2pow g hg (Multiplicative.ofAdd 1) = g :=
  pow_one g

theorem chi_exists [Finite K] (heven : Even (Nat.card (Abelianization K))) :
    ∃ χ : K →* C2, Function.Surjective χ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hof : Function.Surjective (Abelianization.of : K →* Abelianization K) :=
    fun q => Quot.inductionOn q fun a => ⟨a, rfl⟩
  have : Finite (Abelianization K) := Finite.of_surjective _ hof
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Abelianization K) 2
    (even_iff_two_dvd.mp heven)
  let sq : Abelianization K →* Abelianization K := powMonoidHom 2
  have hni : ¬ Function.Injective sq := by
    intro h
    have h1 : a = 1 := h (by
      show a ^ 2 = (1 : Abelianization K) ^ 2
      rw [← ha, pow_orderOf_eq_one, one_pow])
    rw [h1, orderOf_one] at ha
    omega
  have hR : sq.range ≠ ⊤ := by
    intro h
    exact hni (Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h))
  have : Nontrivial (Abelianization K ⧸ sq.range) := not_subsingleton_iff_nontrivial.mp
    (fun h => hR (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  have hp : IsPGroup 2 (Abelianization K ⧸ sq.range) := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨b, rfl⟩
  obtain ⟨f, hf⟩ := primeQuotient hp c2_card
  exact ⟨(f.comp (QuotientGroup.mk' sq.range)).comp Abelianization.of,
    hf.comp ((QuotientGroup.mk'_surjective _).comp hof)⟩

theorem action_apply_coe (a : MulAut X) (m : Shear K X) (k : K) :
    ((action K X a m) k : X) = a (m k) := rfl

theorem action_conj (x : X) (m : Shear K X) : action K X (MulAut.conj x) m = m :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [action_apply_coe, MulAut.conj_apply, Subgroup.mem_center_iff.mp (m k).2 x,
      mul_inv_cancel_right])

theorem comm_inl_inr (a : MulAut X) (m : Shear K X) (h : action K X a m = m) :
    Commute (SemidirectProduct.inl m : Next K X) (SemidirectProduct.inr a) := by
  show (SemidirectProduct.inl m : Next K X) * SemidirectProduct.inr a =
    SemidirectProduct.inr a * SemidirectProduct.inl m
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    simp [h]
  · simp [SemidirectProduct.mul_right]

section Crit
variable (χ : K →* C2)

def ush (z : X) (hz : z ∈ center X) (hzz : z * z = 1) : Shear K X :=
  (c2pow (⟨z, hz⟩ : center X) (Subtype.ext hzz)).comp χ

theorem ush_apply (z : X) (hz : z ∈ center X) (hzz : z * z = 1) (k : K) :
    (ush χ z hz hzz k : X) = z ^ (Multiplicative.toAdd (χ k)).val := by
  show (((⟨z, hz⟩ : center X) ^ (Multiplicative.toAdd (χ k)).val : center X) : X) = _
  rw [SubmonoidClass.coe_pow]

theorem ush_ne_one (hχ : Function.Surjective χ) (z : X) (hz : z ∈ center X)
    (hzz : z * z = 1) (hne : z ≠ 1) : ush χ z hz hzz ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := hχ (Multiplicative.ofAdd 1)
  have := congrArg (fun m : Shear K X => (m k : X)) h
  simp only [ush_apply, hk] at this
  exact hne ((pow_one z).symm.trans this)

def ushHom (S : Subgroup X) (hSc : S ≤ center X) (hS : IsEl S) : S →* Shear K X where
  toFun s := ush χ s (hSc s.2) (hS s s.2)
  map_one' := MonoidHom.ext fun k => Subtype.ext (by
    rw [ush_apply]
    exact one_pow _)
  map_mul' s t := MonoidHom.ext fun k => Subtype.ext (by
    refine (ush_apply χ _ _ _ k).trans ?_
    rw [MonoidHom.mul_apply, Subgroup.coe_mul, Subgroup.coe_mul, ush_apply, ush_apply]
    exact (Commute.mul_pow (Subgroup.mem_center_iff.mp (hSc t.2) s) _))

theorem ushHom_apply (S : Subgroup X) (hSc : S ≤ center X) (hS : IsEl S) (s : S) (k : K) :
    (ushHom χ S hSc hS s k : X) = (s : X) ^ (Multiplicative.toAdd (χ k)).val :=
  ush_apply χ (s : X) (hSc s.2) (hS s s.2) k

def psi (E : Subgroup X) (hE : IsEl E) : (E ⊓ center X : Subgroup X) × E →* Next K X :=
  MonoidHom.noncommCoprod
    (SemidirectProduct.inl.comp
      (ushHom χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1)))
    (SemidirectProduct.inr.comp (MulAut.conj.comp E.subtype))
    (fun _ _ => comm_inl_inr _ _ (action_conj _ _))

theorem psi_apply (E : Subgroup X) (hE : IsEl E) (a : (E ⊓ center X : Subgroup X) × E) :
    psi χ E hE a = SemidirectProduct.inl
      (ushHom χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1) a.1) *
      SemidirectProduct.inr (MulAut.conj (a.2 : X)) := rfl

theorem psi_el (E : Subgroup X) (hE : IsEl E) : IsEl (psi χ E hE).range := by
  rintro _ ⟨a, rfl⟩
  rw [← map_mul]
  have : a * a = 1 := Prod.ext (Subtype.ext (hE _ a.1.2.1)) (Subtype.ext (hE _ a.2.2))
  rw [this, map_one]

theorem psi_card [Finite X] (hχ : Function.Surjective χ) (E : Subgroup X) (hE : IsEl E) :
    Nat.card E ≤ Nat.card (psi χ E hE).range := by
  let Ψ := psi χ E hE
  have h1 : Nat.card ((E ⊓ center X : Subgroup X) × E) = Nat.card Ψ.ker * Nat.card Ψ.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hker : ∀ a : (E ⊓ center X : Subgroup X) × E, Ψ a = 1 →
      a.1 = 1 ∧ (a.2 : X) ∈ center X := by
    intro a h
    have hl := congrArg SemidirectProduct.left h
    have hr := congrArg SemidirectProduct.right h
    rw [psi_apply] at hl hr
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
      mul_one, SemidirectProduct.one_left] at hl
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul, SemidirectProduct.one_right] at hr
    constructor
    · by_contra hne
      exact ush_ne_one χ hχ (a.1 : X) a.1.2.2 (hE _ a.1.2.1) (fun h' => hne (Subtype.ext h')) hl
    · rw [Subgroup.mem_center_iff]
      intro y
      have := DFunLike.congr_fun hr y
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  let g : Ψ.ker → (E ⊓ center X : Subgroup X) := fun a =>
    ⟨(a.1.2 : X), a.1.2.2, (hker a.1 a.2).2⟩
  have hg : Function.Injective g := by
    intro a b hab
    have h' : (a.1.2 : X) = b.1.2 := by
      have := congrArg Subtype.val hab
      exact this
    apply Subtype.ext
    apply Prod.ext
    · rw [(hker a.1 a.2).1, (hker b.1 b.2).1]
    · exact Subtype.ext h'
  have h2 := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod] at h1
  have hpos : 0 < Nat.card (E ⊓ center X : Subgroup X) := Nat.card_pos
  by_contra hlt
  push Not at hlt
  have := Nat.mul_lt_mul_of_le_of_lt h2 hlt Nat.card_pos
  rw [← h1] at this
  exact lt_irrefl _ this

end Crit

theorem weak [Finite K] [Finite X] (heven : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact (psi_card χ hχ E hE).trans (le_ea _ (psi_el χ E hE))

theorem ext2 [Finite Y] (R : Subgroup Y) (hR : IsEl R) (t : Y) (ht : t * t = 1)
    (hc : ∀ r ∈ R, Commute r t) (hn : t ∉ R) : 2 * Nat.card R ≤ eaSize Y := by
  let f : R × C2 →* Y := MonoidHom.noncommCoprod R.subtype (c2pow t ht)
    (fun r b => (hc r r.2).pow_right _)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨r, b⟩ h
    change (r : Y) * c2pow t ht b = 1 at h
    rcases c2_cases b with rfl | rfl
    · rw [map_one, mul_one] at h
      exact Prod.ext (Subtype.ext h) rfl
    · exfalso
      rw [c2pow_gen] at h
      apply hn
      rw [eq_inv_of_mul_eq_one_right h]
      exact R.inv_mem r.2
  have := le_ea_hom (fun a => Prod.ext (el_of_isEl hR a.1) (c2_sq a.2)) f hf
  rwa [Nat.card_prod, c2_card, mul_comm] at this

theorem crit [Finite K] [Finite X] (χ : K →* C2) (hχ : Function.Surjective χ)
    (E : Subgroup X) (hE : IsEl E) (τ : MulAut X) (hτ : τ * τ = 1)
    (hfix : ∀ x ∈ E, x ∈ center X → τ x = x)
    (hcomm : ∀ x ∈ E, Commute τ (MulAut.conj x))
    (hout : ∀ x ∈ E, τ ≠ MulAut.conj x) : 2 * Nat.card E ≤ eaSize (Next K X) := by
  refine le_trans (Nat.mul_le_mul_left 2 (psi_card χ hχ E hE))
    (ext2 _ (psi_el χ E hE) (SemidirectProduct.inr τ) (by rw [← map_mul, hτ, map_one]) ?_ ?_)
  · rintro _ ⟨a, rfl⟩
    rw [psi_apply]
    apply Commute.mul_left
    · exact comm_inl_inr τ _ (MonoidHom.ext fun k => Subtype.ext (by
          rw [action_apply_coe]
          have h := ushHom_apply χ (E ⊓ center X) inf_le_right (fun x hx => hE x hx.1) a.1 k
          refine (congrArg τ h).trans (Eq.trans ?_ h.symm)
          rw [map_pow, hfix _ a.1.2.1 a.1.2.2]))
    · exact ((hcomm a.2 a.2.2).symm).map SemidirectProduct.inr
  · rintro ⟨⟨s, e⟩, h⟩
    apply hout e e.2
    have := congrArg SemidirectProduct.right h
    rw [psi_apply] at this
    simpa [SemidirectProduct.mul_right] using this.symm


theorem shear_comm (f : Y →* Y) (hf : ∀ x, f x ∈ center Y) (τ : MulAut Y)
    (hτ : ∀ x, τ x = x * f x) (y : Y) : Commute τ (MulAut.conj y) := by
  show τ * MulAut.conj y = MulAut.conj y * τ
  apply MulEquiv.ext
  intro w
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, hτ, hτ,
    map_mul, map_mul, map_inv]
  have c1 := Subgroup.mem_center_iff.mp (hf y)
  have c2 := Subgroup.mem_center_iff.mp (hf w)
  rw [show f y * f w * (f y)⁻¹ = f w by rw [← c1 (f w), mul_inv_cancel_right],
    mul_assoc (y * w), c2 y⁻¹]
  simp only [mul_assoc]

theorem tau_exists (l : Y →* C2) (z : Y) (hzc : z ∈ center Y) (hzz : z * z = 1)
    (hlz : l z = 1) :
    ∃ τ : MulAut Y, τ * τ = 1 ∧ (∀ x, l x = 1 → τ x = x) ∧
      (∀ x, l x = Multiplicative.ofAdd 1 → τ x = x * z) ∧
      ∀ y, Commute τ (MulAut.conj y) := by
  let f : Y →* Y := (c2pow z hzz).comp l
  have hf : ∀ x, f x ∈ center Y := fun x => (center Y).pow_mem hzc _
  have hff : ∀ x, f (f x) = 1 := by
    intro x
    show c2pow z hzz (l (z ^ _)) = 1
    rw [map_pow, hlz, one_pow, map_one]
  have ht : ∀ x, f x ^ 2 = 1 := by
    intro x
    show c2pow z hzz (l x) ^ 2 = 1
    rw [sq, ← map_mul, c2_sq, map_one]
  obtain ⟨τ, h2, hτ⟩ := shear (p := 2) f hf hff ht
  refine ⟨τ, by rw [← sq, h2], fun x hx => ?_, fun x hx => ?_, fun y => shear_comm f hf τ hτ y⟩
  · rw [hτ]
    show x * c2pow z hzz (l x) = x
    rw [hx, map_one, mul_one]
  · rw [hτ]
    show x * c2pow z hzz (l x) = x * z
    rw [hx, c2pow_gen]

theorem strict_of_tau [Finite K] [Finite Y] (heven : Even (Nat.card (Abelianization K)))
    (τ : MulAut Y) (hτ : τ * τ = 1) (hfix : ∀ x ∈ center Y, τ x = x)
    (hcomm : ∀ y, Commute τ (MulAut.conj y)) (hout : ∀ y, τ ≠ MulAut.conj y) :
    eaSize Y < eaSize (Next K Y) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := Y)
  have h := crit χ hχ E hE τ hτ (fun x _ hx => hfix x hx) (fun x _ => hcomm x)
    (fun x _ => hout x)
  have := ea_pos (X := Y)
  omega

theorem char_exists [Finite Y] (hY : IsPGroup 2 Y) (H : Subgroup Y) (hH : H ≠ ⊤) :
    ∃ l : Y →* C2, Function.Surjective l ∧ ∀ h ∈ H, l h = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain hc | ⟨N, hN, hle⟩ := eq_top_or_exists_le_coatom H
  · exact absurd hc hH
  have : Group.IsNilpotent Y := hY.isNilpotent
  have : N.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom N hN
  have : Nontrivial (Y ⧸ N) := not_subsingleton_iff_nontrivial.mp
    (fun h => hN.1 (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  obtain ⟨f, hf⟩ := primeQuotient (hY.to_quotient N) c2_card
  refine ⟨f.comp (QuotientGroup.mk' N), hf.comp (QuotientGroup.mk'_surjective N),
    fun h hh => ?_⟩
  show f (QuotientGroup.mk h) = 1
  rw [(QuotientGroup.eq_one_iff h).mpr (hle hh), map_one]

theorem normal_center_inv [Finite Y] (hY : IsPGroup 2 Y) (N : Subgroup Y) [N.Normal]
    (hN : N ≠ ⊥) : ∃ z ∈ N, z ≠ 1 ∧ z * z = 1 ∧ z ∈ center Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  obtain ⟨n, hn0, hn⟩ := (hY.to_subgroup N).nontrivial_iff_card.mp hNt
  have hdvd : 2 ∣ Nat.card N := hn ▸ dvd_pow_self 2 hn0.ne'
  have hfix1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct Y) N := fun g => smul_one g
  obtain ⟨b, hb, hne⟩ := (hY.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd hfix1
  have hbc : (b : Y) ∈ center Y := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg Subtype.val (hb (ConjAct.toConjAct g))
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  let S := N ⊓ center Y
  have hS : S ≠ ⊥ := by
    intro h
    have hbS : (b : Y) ∈ S := ⟨b.2, hbc⟩
    rw [h, Subgroup.mem_bot] at hbS
    exact hne (Subtype.ext hbS.symm)
  have hSt : Nontrivial S := (Subgroup.nontrivial_iff_ne_bot S).mpr hS
  obtain ⟨m, hm0, hm⟩ := (hY.to_subgroup S).nontrivial_iff_card.mp hSt
  have hdvd' : 2 ∣ Nat.card S := hm ▸ dvd_pow_self 2 hm0.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := S) 2 hdvd'
  have hzz : z * z = 1 := by rw [← sq, ← hz, pow_orderOf_eq_one]
  refine ⟨z, z.2.1, fun h => ?_, congrArg Subtype.val hzz, z.2.2⟩
  have : z = 1 := Subtype.ext h
  rw [this, orderOf_one] at hz
  omega


theorem center_left {y : Next K P} (hy : y ∈ center (Next K P)) (β : MulAut P) :
    action K P β y.left = y.left := by
  have h := congrArg SemidirectProduct.left
    (Subgroup.mem_center_iff.mp hy (SemidirectProduct.inr β))
  simpa [SemidirectProduct.mul_left] using h

theorem center_right {y : Next K P} (hy : y ∈ center (Next K P)) :
    y.right ∈ center (MulAut P) := by
  rw [Subgroup.mem_center_iff]
  intro β
  have h := congrArg SemidirectProduct.right
    (Subgroup.mem_center_iff.mp hy (SemidirectProduct.inr β))
  simpa [SemidirectProduct.mul_right] using h

theorem inl_central (hall : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m)
    (m : Shear K P) : (SemidirectProduct.inl m : Next K P) ∈ center (Next K P) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    simp [hall, mul_comm]
  · simp [SemidirectProduct.mul_right]

def fixL (K P : Type) [Group K] [Group P] : Subgroup (Next K P) where
  carrier := {y | ∀ β, action K P β y.left = y.left}
  one_mem' := fun β => map_one _
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro β
    rw [SemidirectProduct.mul_left, hb a.right, map_mul, ha β, hb β]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro β
    rw [SemidirectProduct.inv_left, map_inv (action K P a.right⁻¹), ha, map_inv, ha]

theorem ush_sq (χ : K →* C2) (z : X) (hz : z ∈ center X) (hzz : z * z = 1) :
    ush χ z hz hzz * ush χ z hz hzz = 1 :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.mul_apply, Subgroup.coe_mul, ush_apply, ← (Commute.refl z).mul_pow, hzz,
      one_pow, MonoidHom.one_apply, Subgroup.coe_one])

theorem conj_map (r : MulAut P) (p : P) :
    MulAut.conj (r p) = r * MulAut.conj p * r⁻¹ := by
  ext w
  simp [MulAut.mul_apply, map_mul, map_inv]

theorem strict_case1 [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (hc : ¬ ∀ (β : MulAut P) (m : Shear K P), action K P β m = m) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  have hH : fixL K P ≠ ⊤ := by
    intro h
    apply hc
    intro β m
    have : (SemidirectProduct.inl m : Next K P) ∈ fixL K P := h ▸ Subgroup.mem_top _
    exact this β
  obtain ⟨l, hl, hlH⟩ := char_exists hQ _ hH
  let N := (SemidirectProduct.inr.comp MulAut.conj : P →* Next K P).range
  have hNn : N.Normal := by
    constructor
    rintro _ ⟨p, rfl⟩ g
    refine ⟨g.right p, ?_⟩
    have e1 : (SemidirectProduct.inr (MulAut.conj (g.right p)) : Next K P) =
        SemidirectProduct.inl g.left * SemidirectProduct.inr (MulAut.conj (g.right p)) *
          SemidirectProduct.inl g.left⁻¹ := by
      rw [(comm_inl_inr _ g.left (action_conj _ _)).eq, map_inv, mul_inv_cancel_right]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, conj_map]
    conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  have hN : N ≠ ⊥ := by
    obtain ⟨a, b, hab⟩ := h1
    intro h
    have hm : (SemidirectProduct.inr.comp MulAut.conj : P →* Next K P) a ∈ N := ⟨a, rfl⟩
    rw [h, Subgroup.mem_bot, MonoidHom.comp_apply] at hm
    have h2 : MulAut.conj a = 1 := SemidirectProduct.inr_injective (hm.trans (map_one _).symm)
    apply hab
    have := DFunLike.congr_fun h2 b
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this
  obtain ⟨z, hzN, hz1, hzz, hzc⟩ := normal_center_inv hQ N hN
  have hlz : l z = 1 := hlH z (fun β => center_left hzc β)
  obtain ⟨τ, hτ, hfix, hgen, hcomm⟩ := tau_exists l z hzc hzz hlz
  refine strict_of_tau heven τ hτ (fun x hx => hfix x (hlH x (fun β => center_left hx β)))
    hcomm ?_
  intro y hy
  obtain ⟨w, hw⟩ := hl (Multiplicative.ofAdd 1)
  have hinr : l (SemidirectProduct.inr w.right) = 1 := hlH _ (fun β => map_one _)
  have hw' : l (SemidirectProduct.inl w.left) = Multiplicative.ofAdd 1 := by
    have := congrArg l (SemidirectProduct.inl_left_mul_inr_right w)
    rw [map_mul, hinr, mul_one, hw] at this
    exact this
  have key := hgen _ hw'
  rw [hy] at key
  have hr := congrArg SemidirectProduct.right key
  obtain ⟨p, rfl⟩ := hzN
  simp [MulAut.conj_apply, SemidirectProduct.mul_right] at hr
  apply hz1
  rw [MonoidHom.comp_apply, ← hr, map_one]

theorem strict_case2 [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a)
    (hall : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := (center (MulAut P)).comap (SemidirectProduct.rightHom : Next K P →* MulAut P)
  have hH : H ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := h2
    apply hab
    have hb : b ∈ H := h.symm ▸ Subgroup.mem_top b
    have hb' : b.right ∈ center (MulAut P) := hb
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, hall, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
      exact Subgroup.mem_center_iff.mp hb' a.right
  obtain ⟨l, hl, hlH⟩ := char_exists hQ H hH
  have hinl : ∀ m : Shear K P, l (SemidirectProduct.inl m) = 1 :=
    fun m => hlH _ (show (1 : MulAut P) ∈ center (MulAut P) from one_mem _)
  obtain ⟨w, hw⟩ := hl (Multiplicative.ofAdd 1)
  have hw' : l (SemidirectProduct.inr w.right) = Multiplicative.ofAdd 1 := by
    have := congrArg l (SemidirectProduct.inl_left_mul_inr_right w)
    rw [map_mul, hinl, one_mul, hw] at this
    exact this
  obtain ⟨χ, hχ⟩ := chi_exists heven
  have hPn : Nontrivial P := by
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨⟨a * b, b * a, hab⟩⟩
  have hZ := hP.center_nontrivial
  obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup (center P)).nontrivial_iff_card.mp hZ
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := center P) 2
    (hn ▸ dvd_pow_self 2 hn0.ne')
  have hcc : (c : P) * c = 1 := by
    have : c * c = 1 := by rw [← sq, ← hc, pow_orderOf_eq_one]
    exact congrArg Subtype.val this
  have hc1 : (c : P) ≠ 1 := by
    intro h
    have : c = 1 := Subtype.ext h
    rw [this, orderOf_one] at hc
    omega
  have hm0 := ush_ne_one χ hχ (c : P) c.2 hcc hc1
  have hzc := inl_central hall (ush χ (c : P) c.2 hcc)
  have hzz : (SemidirectProduct.inl (ush χ (c : P) c.2 hcc) : Next K P) *
      SemidirectProduct.inl (ush χ (c : P) c.2 hcc) = 1 := by
    rw [← map_mul, ush_sq, map_one]
  obtain ⟨τ, hτ, hfix, hgen, hcomm⟩ := tau_exists l _ hzc hzz (hinl _)
  refine strict_of_tau heven τ hτ (fun x hx => hfix x (hlH x (center_right hx))) hcomm ?_
  intro y hy
  have key := hgen _ hw'
  rw [hy] at key
  have hl' := congrArg SemidirectProduct.left key
  have hsymm : ∀ (r : MulAut P) (m : Shear K P), (action K P r).symm m = m :=
    fun r m => by rw [MulEquiv.symm_apply_eq, hall]
  simp [MulAut.conj_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left, hall, hsymm] at hl'
  exact hm0 hl'.symm

theorem strict [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  by_cases hc : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m
  · exact strict_case2 heven hP hQ h1 h2 hc
  · exact strict_case1 heven hQ h1 hc


theorem el_aut3 [Finite P] (hab : ∀ a b : P, a * b = b * a)
    (hel : ∀ x : P, x * x = 1) (h4 : 2 < Nat.card P) :
    ∃ σ : MulAut P, σ ≠ 1 ∧ σ ^ 3 = 1 := by
  let _ : CommGroup P := { (inferInstance : Group P) with mul_comm := hab }
  have hadd : ∀ v : Additive P, v + v = 0 := fun v => hel v.toMul
  let _ : Module (ZMod 2) (Additive P) :=
    AddCommGroup.zmodModule (n := 2) (fun v => by rw [two_nsmul]; exact hadd v)
  have hcard : Nat.card (Additive P) = 2 ^ Module.finrank (ZMod 2) (Additive P) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hn : 2 ≤ Module.finrank (ZMod 2) (Additive P) := by
    by_contra hlt
    push Not at hlt
    have : Nat.card (Additive P) ≤ 2 := by
      rw [hcard]; interval_cases (Module.finrank (ZMod 2) (Additive P)) <;> norm_num
    exact absurd h4 (by rw [not_lt]; exact this)
  set n := Module.finrank (ZMod 2) (Additive P) with hn_def
  let b := Module.finBasis (ZMod 2) (Additive P)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let g : Fin n → Additive P := fun i =>
    if i = i0 then b i1 else if i = i1 then b i0 + b i1 else b i
  let f : Additive P →ₗ[ZMod 2] Additive P := b.constr (ZMod 2) g
  have hf : ∀ i, f (b i) = g i := fun i => b.constr_basis (ZMod 2) g i
  have hf0 : f (b i0) = b i1 := by rw [hf]; simp [g]
  have hf1 : f (b i1) = b i0 + b i1 := by rw [hf]; simp [g, h01.symm]
  have hfi : ∀ i, i ≠ i0 → i ≠ i1 → f (b i) = b i := by
    intro i h0 h1; rw [hf]; simp [g, h0, h1]
  have hf01 : f (b i0 + b i1) = b i0 := by
    rw [map_add, hf0, hf1, ← add_assoc, add_comm (b i1) (b i0), add_assoc, hadd, add_zero]
  have hf3 : ∀ v, f (f (f v)) = v := by
    have : f ∘ₗ f ∘ₗ f = LinearMap.id := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases h0 : i = i0
      · subst h0
        rw [hf0, hf1, hf01]
      by_cases h1 : i = i1
      · subst h1
        rw [hf1, hf01, hf0]
      · rw [hfi i h0 h1, hfi i h0 h1, hfi i h0 h1]
    intro v
    exact LinearMap.congr_fun this v
  let σ : MulAut P :=
    { toFun := fun x => (f (Additive.ofMul x)).toMul
      invFun := fun x => (f (f (Additive.ofMul x))).toMul
      left_inv := fun x => by simp [hf3]
      right_inv := fun x => by simp [hf3]
      map_mul' := fun x y => by simp [map_add] }
  refine ⟨σ, fun h => ?_, ?_⟩
  · have h' := congrArg (fun s : MulAut P => s (b i0).toMul) h
    simp only [MulAut.one_apply] at h'
    have : f (b i0) = b i0 := by
      have := congrArg Additive.ofMul h'
      simpa [σ] using this
    rw [hf0] at this
    exact h01 (b.injective this).symm
  · ext x
    simp [pow_succ, σ, hf3]

theorem no_aut3 [Finite P] (hQ : IsPGroup 2 (Next K P)) (σ : MulAut P) (h3 : σ ^ 3 = 1) :
    σ = 1 := by
  obtain ⟨k, hk⟩ := hQ (SemidirectProduct.inr σ)
  rw [← map_pow] at hk
  have hk' : σ ^ 2 ^ k = 1 :=
    SemidirectProduct.inr_injective (hk.trans (map_one _).symm)
  have := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2))
    (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one hk')
  exact orderOf_eq_one_iff.mp this

def invAut (hab : ∀ a b : P, a * b = b * a) : MulAut P where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by rw [mul_inv_rev]; exact hab _ _

theorem abel_nonel [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hab : ∀ a b : P, a * b = b * a) (x0 : P) (hx0 : x0 * x0 ≠ 1) :
    2 * eaSize P ≤ eaSize (Next K P) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := P)
  rw [← hc]
  have hconj : ∀ x : P, MulAut.conj x = 1 := fun x => MulEquiv.ext fun y => by
    rw [MulAut.conj_apply, MulAut.one_apply, hab x y, mul_assoc, mul_inv_cancel, mul_one]
  refine crit χ hχ E hE (invAut hab) ?_ ?_ ?_ ?_
  · exact MulEquiv.ext fun y => by show (y⁻¹)⁻¹ = y; exact inv_inv y
  · intro x hx _
    show x⁻¹ = x
    exact (eq_inv_of_mul_eq_one_left (hE x hx)).symm
  · intro x _
    rw [hconj]
    exact Commute.one_right _
  · intro x _ h
    rw [hconj] at h
    have h' : x0⁻¹ = x0 := congrArg (fun s : MulAut P => s x0) h
    apply hx0
    calc x0 * x0 = x0⁻¹ * x0 := by rw [h']
      _ = 1 := inv_mul_cancel x0

theorem ea_le_card [Finite X] : eaSize X ≤ Nat.card X := by
  obtain ⟨H, _, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact H.card_le_card_group

theorem aut_triv_of_card_le_two [Finite P] (h : Nat.card P ≤ 2) (a : MulAut P) : a = 1 := by
  ext x
  rw [MulAut.one_apply]
  have hpos : 0 < Nat.card P := Nat.card_pos
  rcases (show Nat.card P = 1 ∨ Nat.card P = 2 by omega) with h1 | h2
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : P)).mp h2
    by_cases hx : x = 1
    · rw [hx, map_one]
    · have hax : a x ≠ 1 := fun h => hx (by rwa [map_eq_one_iff _ a.injective] at h)
      rw [hy _ hax, hy _ hx]

theorem abelian_fixed [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hab : ∀ a b : P, a * b = b * a) (hQ : IsPGroup 2 (Next K P))
    (hle : eaSize (Next K P) ≤ eaSize P) : Nonempty (Next K P ≃* P) := by
  by_cases hel : ∀ x : P, x * x = 1
  swap
  · exfalso
    push Not at hel
    obtain ⟨x0, hx0⟩ := hel
    have h1 := abel_nonel heven hab x0 hx0 (K := K)
    have h2 := ea_pos (X := P)
    omega
  have hle2 : Nat.card P ≤ 2 := by
    by_contra h4
    push Not at h4
    obtain ⟨σ, hσ, h3⟩ := el_aut3 hab hel h4
    exact hσ (no_aut3 hQ σ h3)
  have htriv := aut_triv_of_card_le_two hle2
  have hNel : ∀ g : Next K P, g * g = 1 := by
    intro g
    have hr : g.right = 1 := htriv _
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, hr, map_one, MulAut.one_apply, SemidirectProduct.one_left]
      exact MonoidHom.ext fun k => Subtype.ext (hel _)
    · rw [SemidirectProduct.mul_right, hr, mul_one, SemidirectProduct.one_right]
  have hPel : eaSize P = Nat.card P := le_antisymm ea_le_card (by
    have := le_ea (⊤ : Subgroup P) (fun x _ => hel x)
    rwa [Subgroup.card_top] at this)
  have hNc : Nat.card (Next K P) = Nat.card P := by
    have h1 := le_ea (⊤ : Subgroup (Next K P)) (fun x _ => hNel x)
    rw [Subgroup.card_top] at h1
    have h2 := weak heven (K := K) (X := P)
    have h3 := ea_le_card (X := Next K P)
    omega
  have hpos : 0 < Nat.card P := Nat.card_pos
  rcases (show Nat.card P = 1 ∨ Nat.card P = 2 by omega) with h1 | h2
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
    have : Subsingleton (Next K P) := (Nat.card_eq_one_iff_unique.mp (hNc.trans h1)).1
    exact ⟨mulEquivOfCyclicCardEq hNc⟩
  · exact ⟨mulEquivOfPrimeCardEq (p := 2) (hNc.trans h2) h2⟩


theorem comm_congr (e : X ≃* Y) (h : ∀ a b : X, a * b = b * a) : ∀ a b : Y, a * b = b * a := by
  intro a b
  apply e.symm.injective
  rw [map_mul, map_mul, h]

theorem nil_inj (hY : Group.IsNilpotent Y) (f : X →* Y) (hf : Function.Injective f) :
    Group.IsNilpotent X := by
  apply Subgroup.isNilpotent_of_ker_le_center f
  intro x hx
  have h1 : x = 1 := (injective_iff_map_eq_one f).mp hf x (MonoidHom.mem_ker.mp hx)
  rw [h1]
  exact one_mem _

theorem loop_congr {d : ℕ} (e : X ≃* Y) (h : Loop X d) : Loop Y d := by
  obtain ⟨s⟩ := level_congr e (d+1)
  exact ⟨(s.symm.trans h.some).trans e⟩

def Pseq (K P : Type) [Group K] [Group P] : ℕ → Σ H : Type, Group H
  | 0 => ⟨P, inferInstance⟩
  | (i + 1) =>
    letI := (Pseq K P i).2
    ⟨Next K (Pseq K P i).1, inferInstance⟩

abbrev PS (K P : Type) [Group K] [Group P] (i : ℕ) := (Pseq K P i).1
instance psGroup (K P : Type) [Group K] [Group P] (i : ℕ) : Group (PS K P i) := (Pseq K P i).2

theorem ps_finite [Finite K] [Finite P] (i : ℕ) : Finite (PS K P i) := by
  induction i with
  | zero => exact ‹Finite P›
  | succ i ih =>
    change Finite (Next K (PS K P i))
    infer_instance

theorem orbit [Finite K] (hk : IsCompleteGroup K) {d : ℕ} {G N : Type} [Group G] [Group N]
    [Finite N] (hn : Group.IsNilpotent N) (e : G ≃* K × N) (hl : Loop (K × N) d) (i : ℕ) :
    ∃ (X : Type) (_ : Group X), Finite X ∧ Group.IsNilpotent X ∧ Loop (K × X) d ∧
      Nonempty (Level G i ≃* K × X) := by
  induction i with
  | zero => exact ⟨N, inferInstance, inferInstance, hn, hl, ⟨e⟩⟩
  | succ i ih =>
    obtain ⟨X, _, _, hX, hlX, ⟨f⟩⟩ := ih
    obtain ⟨a⟩ := formula hk hX
    obtain ⟨hl', hn'⟩ := step_nil hk hX hlX a
    exact ⟨Next K X, inferInstance, inferInstance, hn', hl', ⟨(MulAut.congr f).trans a⟩⟩

theorem ea_level [Finite K] {L Q R : Type} [Group L] [Group Q] [Group R] [Finite L] [Finite Q]
    [Finite R] (e : L ≃* K × (Q × R)) (ho : Odd (Nat.card R)) :
    eaSize L = eaSize K * eaSize Q := by
  rw [ea_congr e, ea_prod, ea_prod, ea_odd ho, mul_one]

theorem ea_mono [Finite K] (hk : IsCompleteGroup K) (heven : Even (Nat.card (Abelianization K)))
    {d : ℕ} {G N : Type} [Group G] [Group N] [Finite G] [Finite N] (hn : Group.IsNilpotent N)
    (e : G ≃* K × N) (hl : Loop (K × N) d) (i : ℕ) :
    eaSize (Level G i) ≤ eaSize (Level G (i+1)) := by
  obtain ⟨X, _, _, hX, _, ⟨f⟩⟩ := orbit hk hn e hl i
  obtain ⟨a⟩ := formula hk hX
  have : Finite (Level G i) := level_finite (X := G) i
  have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
  let g : Level G (i+1) ≃* K × Next K X := (MulAut.congr f).trans a
  rw [ea_congr f, ea_congr g, ea_prod, ea_prod]
  exact Nat.mul_le_mul_left _ (weak heven)

theorem claim [Finite K] (hk : IsCompleteGroup K) (heven : Even (Nat.card (Abelianization K)))
    {G : Type} [Group G] [Finite G] [Finite P] [Finite T] (hP : IsPGroup 2 P)
    (hT : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T)) (e : G ≃* K × (P × T)) {d : ℕ}
    (hl : Loop (K × (P × T)) d)
    (hc : ∀ i < d + 1, eaSize (Level G (i+1)) = eaSize (Level G i)) :
    ∀ i ≤ d + 1, Nonempty (Level G i ≃* K × (PS K P i × Level T i)) ∧ IsPGroup 2 (PS K P i) ∧
      Odd (Nat.card (Level T i)) ∧ Group.IsNilpotent (PS K P i × Level T i) ∧
      Loop (K × (PS K P i × Level T i)) d := by
  intro i
  induction i with
  | zero => intro _; exact ⟨⟨e⟩, hP, hT, hn, hl⟩
  | succ i ih =>
    intro hi
    obtain ⟨⟨f⟩, hPi, hTi, hNi, hli⟩ := ih (by omega)
    have : Finite (PS K P i) := ps_finite i
    have : Finite (Level T i) := level_finite (X := T) i
    have : Finite (Level G i) := level_finite (X := G) i
    have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
    obtain ⟨a⟩ := formula hk hNi
    obtain ⟨hl1, hN1⟩ := step_nil hk hNi hli a
    obtain ⟨b⟩ := formula hk hN1
    have hN2 := (step_nil hk hN1 hl1 b).2
    obtain ⟨s⟩ := split (K := K) (cop2 hPi hTi)
    have hNP : Group.IsNilpotent (Next K (PS K P i)) := by
      refine nil_inj hN1 (s.symm.toMonoidHom.comp (MonoidHom.inl _ _)) ?_
      intro x y h
      exact congrArg Prod.fst (s.symm.injective h)
    have hQ : IsPGroup 2 (Next K (PS K P i)) := next_two hPi hNP
    obtain ⟨c⟩ := nextCongr (K := K) s.symm
    obtain ⟨g, hg⟩ := nextEmb (K := K) (Next K (PS K P i)) (Next K (Level T i))
    have hNT : Group.IsNilpotent (Next K (Next K (Level T i))) :=
      nil_inj hN2 (c.toMonoidHom.comp g) (c.injective.comp hg)
    obtain ⟨u⟩ := untwist_odd hTi hNT
    let v : Next K (PS K P i × Level T i) ≃* Next K (PS K P i) × MulAut (Level T i) :=
      s.trans (MulEquiv.prodCongr (MulEquiv.refl _) u)
    let w : Level G (i+1) ≃* K × (Next K (PS K P i) × MulAut (Level T i)) :=
      ((MulAut.congr f).trans a).trans (MulEquiv.prodCongr (MulEquiv.refl K) v)
    have hodd : Odd (Nat.card (MulAut (Level T i))) := by
      by_contra hev
      have h1 := hc i (by omega)
      rw [ea_congr w, ea_congr f, ea_prod, ea_prod, ea_prod, ea_prod, ea_odd hTi] at h1
      have h2 := ea_even hev
      have h3 := weak (K := K) (X := PS K P i) heven
      have h4 : 1 ≤ eaSize K := ea_pos
      have h5 : 1 ≤ eaSize (PS K P i) := ea_pos
      have h6 : eaSize (PS K P i) * 1 <
          eaSize (Next K (PS K P i)) * eaSize (MulAut (Level T i)) := by nlinarith
      exact absurd h1 (ne_of_gt (Nat.mul_lt_mul_of_pos_left h6 h4))
    refine ⟨⟨w⟩, hQ, hodd, Group.nilpotent_of_mulEquiv (_h := hN1) v, ?_⟩
    exact loop_congr (MulEquiv.prodCongr (MulEquiv.refl K) v) hl1

theorem fixP [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K))) (n : ℕ)
    (hn : 2 ≤ n) (h2 : ∀ i ≤ n, IsPGroup 2 (PS K P i))
    (hea : ∀ i < n, eaSize (PS K P (i+1)) = eaSize (PS K P i))
    (hper : Nonempty (PS K P n ≃* P)) : Nonempty (PS K P 1 ≃* P) := by
  have fin := ps_finite (K := K) (P := P)
  by_cases hab : ∀ a b : P, a * b = b * a
  · exact abelian_fixed heven (h2 0 (by omega)) hab (h2 1 (by omega))
      (le_of_eq (hea 0 (by omega)))
  by_cases hab1 : ∀ a b : PS K P 1, a * b = b * a
  · exfalso
    have key : ∀ j, 1 ≤ j → j ≤ n →
        (∀ a b : PS K P j, a * b = b * a) ∧ Nonempty (PS K P j ≃* PS K P 1) := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact ⟨hab1, ⟨MulEquiv.refl _⟩⟩
        obtain ⟨habj, ⟨r⟩⟩ := ih hj0 (by omega)
        have := fin j
        obtain ⟨t⟩ := abelian_fixed (K := K) heven (h2 j (by omega)) habj (h2 (j+1) hj)
          (le_of_eq (hea j (by omega)))
        exact ⟨comm_congr t.symm habj, ⟨t.trans r⟩⟩
    obtain ⟨habn, -⟩ := key n (by omega) le_rfl
    obtain ⟨q⟩ := hper
    exact hab (comm_congr q habn)
  · exfalso
    push Not at hab hab1
    have h := strict (K := K) heven (h2 0 (by omega)) (h2 1 (by omega)) hab hab1
    have h' : eaSize (PS K P 2) = eaSize (PS K P 1) := hea 1 (by omega)
    change eaSize (PS K P 1) < eaSize (PS K P 2) at h
    omega

theorem twist_main [Finite K] (hk : IsCompleteGroup K)
    (heven : Even (Nat.card (Abelianization K))) {G : Type} [Group G] (hG : OnCycle G)
    [Finite P] [Finite T] (hP : IsPGroup 2 P) (hT : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (e : G ≃* K × (P × T)) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨hfin, hem, n, hn2, ⟨r⟩⟩ := hG
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hl : Loop (K × (P × T)) d := by
    obtain ⟨s⟩ := level_congr e (d+1)
    exact ⟨s.symm.trans (r.trans e)⟩
  have hmono : ∀ i, eaSize (Level G i) ≤ eaSize (Level G (i+1)) := ea_mono hk heven hn e hl
  have hper : eaSize (Level G (d+1)) = eaSize (Level G 0) := by
    have : Finite (Level G (d+1)) := level_finite (X := G) _
    have : Finite (Level G 0) := hfin
    exact ea_congr r
  have hc : ∀ i < d + 1, eaSize (Level G (i+1)) = eaSize (Level G i) := by
    have hmon : Monotone (fun i => eaSize (Level G i)) := monotone_nat_of_le_succ hmono
    intro i hi
    have a1 : eaSize (Level G (i+1)) ≤ eaSize (Level G (d+1)) := hmon (show i + 1 ≤ d + 1 by omega)
    have a2 : eaSize (Level G 0) ≤ eaSize (Level G i) := hmon (Nat.zero_le i)
    have a3 := hmono i
    omega
  have hcl := claim hk heven hP hT hn e hl hc
  have hea : ∀ i < d + 1, eaSize (PS K P (i+1)) = eaSize (PS K P i) := by
    intro i hi
    obtain ⟨⟨f₀⟩, -, hT₀, -, -⟩ := hcl i (by omega)
    obtain ⟨⟨f₁⟩, -, hT₁, -, -⟩ := hcl (i+1) (by omega)
    have : Finite (PS K P i) := ps_finite i
    have : Finite (PS K P (i+1)) := ps_finite (i+1)
    have : Finite (Level T i) := level_finite (X := T) i
    have : Finite (Level T (i+1)) := level_finite (X := T) (i+1)
    have : Finite (Level G i) := level_finite (X := G) i
    have : Finite (Level G (i+1)) := level_finite (X := G) (i+1)
    have h := hc i hi
    rw [ea_level f₀ hT₀, ea_level f₁ hT₁] at h
    exact Nat.eq_of_mul_eq_mul_left ea_pos h
  obtain ⟨⟨fn⟩, hPn, hTn, -, -⟩ := hcl (d+1) le_rfl
  have : Finite (PS K P (d+1)) := ps_finite _
  have : Finite (Level T (d+1)) := level_finite (X := T) _
  obtain ⟨q⟩ := cancel hk hn ((fn.symm.trans r).trans e)
  obtain ⟨qT⟩ := bin_extract q (cop2 hP hTn) (cop2 hPn hT)
  obtain ⟨qP⟩ := bin_extract ((MulEquiv.prodComm.trans q).trans MulEquiv.prodComm)
    (cop2 hPn hT).symm (cop2 hP hTn).symm
  have h2 : ∀ i ≤ d + 1, IsPGroup 2 (PS K P i) := fun i hi => (hcl i hi).2.1
  obtain ⟨p1⟩ := fixP heven (d+1) hn2 h2 hea ⟨qP⟩
  have hemT : IsEmpty (MulAut T ≃* T) := by
    obtain ⟨⟨f1⟩, -⟩ := hcl 1 (by omega)
    refine ⟨fun t => hem.false ?_⟩
    exact f1.trans ((MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr p1 t)).trans e.symm)
  have hTc : OnCycle T := ⟨inferInstance, hemT, d+1, hn2, ⟨qT⟩⟩
  have hTn' : Group.IsNilpotent T :=
    Group.nilpotent_of_surjective (h := hn) (MonoidHom.snd P T) Prod.snd_surjective
  obtain ⟨p, H, _, hp, hpd, hH, hpH⟩ := nil_case' hTn' hTc
  refine ⟨p, H, inferInstance, hp, ?_, hH, hpH⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hT) (even_iff_two_dvd.mpr hpd)

end Twist

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G)
    (hd : DirectShape G K N) (heven : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨⟨e⟩, hk, hn⟩ := hd
  have : Finite G := hG.1
  have : Finite (K × N) := Finite.of_equiv G e.toEquiv
  have : Finite K := Finite.of_surjective _ (Prod.fst_surjective (α := K) (β := N))
  have : Finite N := Finite.of_surjective _ (Prod.snd_surjective (α := K) (β := N))
  obtain ⟨P, T, _, _, _, _, hP, hT, ⟨eN⟩⟩ := Twist.decomp hn
  have hPT : Group.IsNilpotent (P × T) := Group.nilpotent_of_mulEquiv (_h := hn) eN
  exact Twist.twist_main hk heven hG hP hT hPT (e.trans (MulEquiv.prodCongr (MulEquiv.refl K) eN))

end MO27861Skel
