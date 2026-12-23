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

theorem level_finite [Finite X] (n : ℕ) : Finite (Level X n) := by
  induction n with
  | zero => exact ‹Finite X›
  | succ n ih =>
    change Finite (MulAut (Level X n))
    infer_instance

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

theorem odd_case (ho : Odd (Nat.card G)) (hn : Group.IsNilpotent G) (hc : OnCycle G) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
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
  refine ⟨p,Syl G p,inferInstance,Nat.prime_of_mem_primeFactors p.property,?_,
    ⟨inferInstance,hp,n,hn',?_⟩,(default : Sylow p G).isPGroup'⟩
  · intro h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors p.property))
  apply extract (X := fun i : Pr G => Level (Syl G i) n)
    (Y := fun i : Pr G => ↥(Syl G i)) _ ((s.trans r).trans e.symm) p
  intro i j hij
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have : Fact j.val.Prime := ⟨Nat.prime_of_mem_primeFactors j.property⟩
  have : Finite (Level (Syl G i) n) := level_finite _
  exact pCop (fun eq => hij (Subtype.ext eq)) (h i).1 (default : Sylow j G).isPGroup'

end Direct.PrimeReduction
namespace Twist

open Subgroup Direct Direct.PrimeReduction SemidirectProduct
attribute [local instance] Direct.centerComm Direct.finiteNext
variable {K X Y : Type} [Group K] [Group X] [Group Y]

abbrev C := Multiplicative (ZMod 2)

lemma cardC : Nat.card C = 2 := by simp [C]

lemma sqC (c : C) : c ^ 2 = 1 := by
  simpa only [cardC] using (show c ^ Nat.card C = 1 from pow_card_eq_one')

lemma char_two [Finite K] (he : Even (Nat.card (Abelianization K))) :
    ∃ χ : K →* C, Function.Surjective χ := by
  let f : Abelianization K →* Abelianization K := powMonoidHom 2
  have hn : f.range ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
    obtain ⟨hx2,hx1⟩ := orderOf_eq_prime_iff.mp hx
    exact hx1 (Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h)
      (show f x = f 1 from hx2.trans (map_one f).symm))
  have : Nontrivial (Abelianization K ⧸ f.range) := not_subsingleton_iff_nontrivial.mp
    (fun h => hn (QuotientGroup.subgroup_eq_top_of_subsingleton f.range h))
  have hq : IsPGroup 2 (Abelianization K ⧸ f.range) := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective f.range x
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y,rfl⟩
  obtain ⟨u,hu⟩ := primeQuotient hq cardC
  exact ⟨(u.comp (QuotientGroup.mk' f.range)).comp Abelianization.of,
    (hu.comp (QuotientGroup.mk'_surjective _)).comp
      (show Function.Surjective (Abelianization.of : K →* Abelianization K) from
        QuotientGroup.mk_surjective)⟩

open Classical in
noncomputable def binary (a : X) (ha : a ^ 2 = 1) : C →* X where
  toFun c := if c = 1 then 1 else a
  map_one' := if_pos rfl
  map_mul' c d := by
    by_cases hc : c = 1
    · simp [hc]
    by_cases hd : d = 1
    · simp [hd]
    have eq := ((Nat.card_eq_two_iff' (1 : C)).mp cardC).unique hc hd
    subst d
    have hc2 : c * c = 1 := by rw [← sq, sqC]
    simp [hc2,hc,← sq,ha]

def EA (E : Subgroup X) : Prop := ∀ x ∈ E, x ^ 2 = (1 : X)

lemma largest (X : Type) [Group X] [Finite X] :
    ∃ E : Subgroup X, EA E ∧ ∀ D : Subgroup X, EA D → Nat.card D ≤ Nat.card E := by
  have : Finite (Subgroup X) := Finite.of_injective (fun H : Subgroup X => (H : Set X))
    SetLike.coe_injective
  exact Set.exists_max_image {H : Subgroup X | EA H} (fun H => Nat.card H)
    (Set.toFinite _) ⟨⊥, by intro x hx; rw [mem_bot.mp hx, one_pow]⟩

noncomputable def eaSize (X : Type) [Group X] [Finite X] : ℕ :=
  Nat.card (largest X).choose

lemma ea_witness (X : Type) [Group X] [Finite X] :
    ∃ E : Subgroup X, EA E ∧ Nat.card E = eaSize X :=
  ⟨_, (largest X).choose_spec.1,rfl⟩

lemma ea_bound [Finite X] {E : Subgroup X} (h : EA E) : Nat.card E ≤ eaSize X :=
  (largest X).choose_spec.2 E h

lemma ea_sat [Finite X] {E : Subgroup X} (h : EA E) (he : eaSize X ≤ Nat.card E)
    {a : X} (ha : a ^ 2 = 1) (hc : ∀ x ∈ E, Commute a x) : a ∈ E := by
  let b := binary a ha
  have comm (c : C) (x : E) : Commute (b c) (x : X) := by
    by_cases e : c = 1
    · simp [e]
    · simpa [b,binary,e] using hc x x.property
  let f : E × C →* X :=
    { toFun := fun z => z.1.val * b z.2
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,map_mul]
        rw [mul_assoc, mul_assoc, ← mul_assoc (y.1.val), ← (comm x.2 y.1).eq,mul_assoc] }
  have hle : E ≤ f.range := by
    intro x hx
    exact ⟨(⟨x,hx⟩,1),by simp [f]⟩
  have hEA : EA f.range := by
    rintro _ ⟨⟨x,c⟩,rfl⟩
    rw [← map_pow, show (x,c) ^ 2 = (1 : E × C) from Prod.ext
      (Subtype.ext (h _ x.property)) (sqC c),map_one]
  rw [Subgroup.eq_of_le_of_card_ge hle ((ea_bound hEA).trans he)]
  obtain ⟨c,hc'⟩ := exists_ne (1 : C)
  exact ⟨(1,c),by simp [f,b,binary,hc']⟩

def Extra (X : Type) [Group X] : Prop :=
  ∃ a : MulAut X, a ^ 2 = 1 ∧ (∀ z ∈ center X, z ^ 2 = 1 → a z = z) ∧
    (∀ x : X, Commute a (MulAut.conj x)) ∧ ∀ x : X, a ≠ MulAut.conj x

lemma conj_one {x : X} (h : MulAut.conj x = 1) : x ∈ center X :=
  mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm

lemma act_inner (x : X) (u : Shear K X) : action K X (MulAut.conj x) u = u := by
  refine MonoidHom.ext fun k => Subtype.ext ?_
  change x * (u k : X) * x⁻¹ = (u k : X)
  exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (u k).property x)

lemma growth [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) ∧ (Extra X → eaSize X < eaSize (Next K X)) := by
  classical
  obtain ⟨χ,hχ⟩ := char_two he
  obtain ⟨E,hE,hsize⟩ := ea_witness X
  let f := (MulAut.conj : X →* MulAut X).comp E.subtype
  let z (x : f.ker) : center X := ⟨x.val.val,conj_one (MonoidHom.mem_ker.mp x.property)⟩
  have hz (x : f.ker) : z x ^ 2 = 1 := Subtype.ext (hE _ x.val.property)
  let u (x : f.ker) : Shear K X := (binary (z x) (hz x)).comp χ
  have hu (x : f.ker) (k : K) : u x k = if χ k = 1 then 1 else z x := by
    simp [u,binary]
  have hi (a : f.range) : ∃ x : E, MulAut.conj x.val = a.val := a.property
  let b : f.ker × f.range →* Next K X :=
    { toFun := fun x => ⟨u x.1,x.2.val⟩
      map_one' := by
        refine SemidirectProduct.ext (MonoidHom.ext fun k => ?_) rfl
        change u 1 k = 1
        rw [hu]; split <;> rfl
      map_mul' := by
        intro x y
        refine SemidirectProduct.ext ?_ rfl
        change u (x.1*y.1) = u x.1 * action K X x.2.val (u y.1)
        obtain ⟨w,hw⟩ := hi x.2
        rw [← hw,act_inner]
        refine MonoidHom.ext fun k => ?_
        rw [MonoidHom.mul_apply,hu,hu,hu]
        split
        · rw [one_mul]
        · rfl }
  have hinj : Function.Injective b := by
    intro x y h
    refine Prod.ext ?_ (Subtype.ext (congrArg SemidirectProduct.right h))
    obtain ⟨c,hc⟩ := exists_ne (1 : C)
    obtain ⟨k,hk⟩ := hχ c
    have e : u x.1 k = u y.1 k := DFunLike.congr_fun (congrArg SemidirectProduct.left h) k
    rw [hu,hu,hk,if_neg hc,if_neg hc] at e
    exact Subtype.ext (Subtype.ext (congrArg (fun t : center X => t.val) e))
  have hb : EA b.range := by
    rintro _ ⟨⟨x,a⟩,rfl⟩
    have hx : x ^ 2 = 1 := Subtype.ext (Subtype.ext (hE _ x.val.property))
    have ha : a ^ 2 = 1 := by
      obtain ⟨w,hw⟩ := hi a
      apply Subtype.ext
      change a.val ^ 2 = 1
      rw [← hw,← map_pow,hE _ w.property,map_one]
    rw [← map_pow, show (x,a) ^ 2 = (1 : f.ker × f.range) from Prod.ext hx ha,map_one]
  have hcard : Nat.card b.range = eaSize X := by
    have hbc : Nat.card (f.ker × f.range) = Nat.card b.range :=
      Nat.card_congr (Equiv.ofInjective b hinj)
    rw [← hbc, Nat.card_prod,
      ← Subgroup.index_ker, f.ker.card_mul_index,hsize]
  refine ⟨hcard ▸ ea_bound hb, ?_⟩
  rintro ⟨a,ha,hfix,hcomm,hout⟩
  by_contra! h
  have hc : ∀ y ∈ b.range, Commute (inr a : Next K X) y := by
    rintro _ ⟨⟨x,w⟩,rfl⟩
    refine SemidirectProduct.ext ?_ ?_
    · change 1 * action K X a (u x) = u x * action K X w.val 1
      rw [one_mul,map_one,mul_one]
      refine MonoidHom.ext fun k => Subtype.ext ?_
      change a (u x k) = (u x k : X)
      rw [hu]
      split
      · exact map_one a
      · exact hfix _ (z x).property (hE _ x.val.property)
    · change a * w.val = w.val * a
      obtain ⟨v,hv⟩ := hi w
      rw [← hv,(hcomm v.val).eq]
  obtain ⟨p,hp⟩ := ea_sat hb (h.trans hcard.symm.le)
    (a := (inr a : Next K X)) (by rw [← map_pow,ha,map_one]) hc
  obtain ⟨w,hw⟩ := hi p.2
  exact hout w.val ((congrArg SemidirectProduct.right hp).symm.trans hw.symm)

open scoped commutatorElement

lemma central_two [Finite X] (hp : IsPGroup 2 X) (H : Subgroup X) [H.Normal]
    (hn : ∃ x ∈ H, x ≠ (1 : X)) : ∃ z ∈ H, z ∈ center X ∧ orderOf z = 2 := by
  obtain ⟨x,hx,hne⟩ := hn
  obtain ⟨d,hd⟩ := hp.isNilpotent.nilpotent'
  have hc : x ∈ Subgroup.upperCentralSeries X d := by rw [hd]; exact mem_top _
  clear hd
  induction d generalizing x with
  | zero => exact (hne (mem_bot.mp hc)).elim
  | succ d ih =>
    by_cases h : x ∈ center X
    · let n := orderOf x / 2
      exact ⟨x ^ n,H.pow_mem hx n,(center X).pow_mem h n,
        orderOf_pow_orderOf_div (hp.isOfFinOrder Nat.prime_two.ne_zero x).orderOf_pos.ne'
          (hp.dvd_orderOf hne)⟩
    rw [mem_center_iff] at h
    push Not at h
    obtain ⟨y,hy⟩ := h
    refine ih ⁅x,y⁆ ?_ (fun e => hy (commutatorElement_eq_one_iff_mul_comm.mp e).symm)
      (Subgroup.mem_upperCentralSeries_succ_iff.mp hc y)
    rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc y]
    exact H.mul_mem hx (Normal.conj_mem inferInstance _ (H.inv_mem hx) _)

lemma extra_split [Finite X] (hp : IsPGroup 2 X) (π : X →* Y) (D : Subgroup X)
    (hd : D ≠ ⊤) (hc : center X ≤ D) (hπ : ∀ x, ∃ d ∈ D, π d = π x)
    {z : X} (hz : z ∈ center X) (hz2 : orderOf z = 2) (hn : π z ≠ 1) :
    Extra X := by
  have : Group.IsNilpotent X := hp.isNilpotent
  obtain ⟨L,hm,hle⟩ := (eq_top_or_exists_le_coatom D).resolve_left hd
  have : L.Normal := NormalizerCondition.normal_of_coatom L
    Group.normalizerCondition_of_isNilpotent hm
  have : Nontrivial (X ⧸ L) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton L h))
  obtain ⟨u,hu⟩ := primeQuotient (hp.to_quotient L) ((Nat.card_zpowers z).trans hz2)
  let v := u.comp (QuotientGroup.mk' L)
  let f := (zpowers z).subtype.comp v
  have fc (x : X) : f x ∈ center X := zpowers_le.mpr hz (v x).property
  have fk (x : X) (hx : x ∈ D) : f x = 1 := by
    change (zpowers z).subtype (u (QuotientGroup.mk' L x)) = 1
    rw [show QuotientGroup.mk' L x = 1 from (QuotientGroup.eq_one_iff x).mpr (hle hx),
      map_one,map_one]
  obtain ⟨a,ha,hax⟩ := shear f fc (fun x => fk _ (hc (fc x))) (p := 2)
    (fun x => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (show f x ∈ zpowers z from (v x).property)).trans
        (dvd_of_eq hz2)))
  refine ⟨a,ha,fun x hx _ => by rw [hax,fk _ (hc hx),mul_one],?_,?_⟩
  · intro x
    apply MulEquiv.ext
    intro y
    have e : f (x*y*x⁻¹) = f y := by
      rw [map_mul,map_mul,map_inv,mem_center_iff.mp (fc y) (f x),mul_inv_cancel_right]
    rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,hax,hax,e]
    simp only [mul_assoc,mem_center_iff.mp (fc y) x⁻¹]
  · intro r hr
    obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective L)) ⟨z,mem_zpowers _⟩
    have hfx : f x = z := congrArg Subtype.val hx
    obtain ⟨d,hD,hπd⟩ := hπ x
    have hπx : π (x / d) = 1 := by rw [map_div,hπd,div_eq_one]
    have e := congrArg π (hax (x / d))
    rw [hr,MulAut.conj_apply,map_mul,map_mul,map_inv,hπx,mul_one,mul_inv_cancel,
      map_mul,hπx,one_mul,map_div f,hfx,fk _ hD,div_one] at e
    exact hn e.symm

lemma outer_shift [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X))
    (hx : ¬ IsMulCommutative X) (hny : ¬ IsMulCommutative (Next K X)) :
    Extra (Next K X) := by
  let R := (inr : MulAut X →* Next K X).range
  by_cases hd : R ⊔ center (Next K X) = ⊤
  · have hact (b : MulAut X) (u : Shear K X) : action K X b u = u := by
      have hm : (inl u : Next K X) ∈ R ⊔ center (Next K X) := by rw [hd]; trivial
      obtain ⟨_,⟨a,rfl⟩,y,hy,e⟩ := mem_sup_of_normal_right.mp hm
      have e' : action K X a y.left = u := by
        simpa using congrArg SemidirectProduct.left e
      have fix (s : MulAut X) : action K X s y.left = y.left := by
        simpa using congrArg SemidirectProduct.left (mem_center_iff.mp hy (inr s))
      rw [← e',fix,fix]
    let π : Next K X →* Shear K X :=
      { toFun := SemidirectProduct.left
        map_one' := rfl
        map_mul' := by intro x y; exact congrArg (x.left * ·) (hact x.right y.left) }
    have hc (u : Shear K X) : (inl u : Next K X) ∈ center (Next K X) := by
      refine mem_center_iff.mpr fun x => SemidirectProduct.ext ?_ ?_
      · simp [hact,mul_comm]
      · simp
    have : Nontrivial X := by
      by_contra! h
      exact hx ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    obtain ⟨x,hx'⟩ := exists_ne (1 : X)
    obtain ⟨z,_,hz,hz2⟩ := central_two hp ⊤ ⟨x,mem_top _,hx'⟩
    obtain ⟨χ,hχ⟩ := char_two he
    let u : Shear K X := (binary (⟨z,hz⟩ : center X)
      (Subtype.ext (orderOf_eq_prime_iff.mp hz2).1)).comp χ
    have hu : u ≠ 1 := by
      intro e
      obtain ⟨c,hn⟩ := exists_ne (1 : C)
      obtain ⟨k,hk⟩ := hχ c
      have eq := DFunLike.congr_fun e k
      apply (orderOf_eq_prime_iff.mp hz2).2
      simpa [u,binary,hk,hn] using congrArg (fun t : center X => t.val) eq
    have hu2 : u ^ 2 = 1 := by
      refine MonoidHom.ext fun k => ?_
      rw [MonoidHom.pow_apply]
      simp only [u,MonoidHom.comp_apply,MonoidHom.one_apply]
      rw [← map_pow,sqC,map_one]
    exact extra_split hy π _ (fun h => hny (center_eq_top_iff.mp h)) le_rfl
      (fun x => ⟨inl x.left,hc _,rfl⟩) (hc u) (orderOf_eq_prime_iff.mpr
        ⟨by rw [← map_pow,hu2,map_one],fun h => hu (congrArg SemidirectProduct.left h)⟩) hu
  · have hb : IsPGroup 2 (MulAut X) := hy.of_surjective rightHom rightHom_surjective
    let I := (MulAut.conj : X →* MulAut X).range
    have : I.Normal := by
      constructor
      rintro _ ⟨x,rfl⟩ b
      refine ⟨b x, MulEquiv.ext fun y => ?_⟩
      simp [MulAut.mul_apply,MulAut.conj_apply]
    have hn : ∃ b ∈ I, b ≠ (1 : MulAut X) := by
      by_contra! h
      apply hx
      exact center_eq_top_iff.mp (eq_top_iff.mpr fun x _ =>
        conj_one (h _ ⟨x,rfl⟩))
    obtain ⟨_,⟨x,rfl⟩,hc,h2⟩ := central_two hb I hn
    have hz : (inr (MulAut.conj x) : Next K X) ∈ center (Next K X) := by
      refine mem_center_iff.mpr fun y => SemidirectProduct.ext ?_ (mem_center_iff.mp hc y.right)
      simp [act_inner]
    exact extra_split hy rightHom _ hd le_sup_right
      (fun y => ⟨inr y.right,(show R ≤ R ⊔ center (Next K X) from le_sup_left)
        ⟨y.right,rfl⟩,rfl⟩) hz ((orderOf_injective (inr : MulAut X →* Next K X)
          inr_injective _).trans h2)
          (orderOf_eq_prime_iff.mp h2).2

lemma ea_next_strict [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X))
    (hx : ¬ IsMulCommutative X) (hny : ¬ IsMulCommutative (Next K X)) :
    eaSize (Next K X) < eaSize (Next K (Next K X)) :=
  (growth he).2 (outer_shift he hp hy hx hny)

lemma ea_small {A : Type} [CommGroup A] [Finite A] (hp : IsPGroup 2 A)
    (ha : IsPGroup 2 (MulAut A)) (h : ∀ x : A, x ^ 2 = 1) : Nat.card A ≤ 2 := by
  classical
  by_contra! hbig
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨n,hn0,hn⟩ := hp.nontrivial_iff_card.mp inferInstance
  have hd : 2 ∣ Nat.card A := hn.symm ▸ dvd_pow_self _ hn0.ne'
  obtain ⟨z,hz,hne⟩ := ha.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd
    (a := 1) (MulAction.mem_fixedPoints.mpr (fun a => map_one a))
  obtain ⟨ι, _, m, _, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  obtain ⟨i,hi⟩ : ∃ i, e z i ≠ 1 := by
    by_contra! hh
    exact hne (e.map_eq_one_iff.mp (funext hh)).symm
  let B := Multiplicative (ZMod (m i))
  let u : A →* B :=
    (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (m j))) i).comp e.toMonoidHom
  have hu : Function.Surjective u := by
    intro x
    exact ⟨e.symm (Pi.mulSingle i x),by simp [u]⟩
  have : Finite B := Finite.of_surjective _ hu
  have hcard : Nat.card B = 2 := by
    have : Nontrivial B := ⟨⟨u z,1,hi⟩⟩
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := B)
    obtain ⟨w,rfl⟩ := hu x
    have he := orderOf_le_of_pow_eq_one zero_lt_two
      (show u w ^ 2 = 1 by rw [← map_pow,h,map_one])
    have := Finite.one_lt_card (α := B)
    omega
  have hn : ¬ Function.Injective u := fun hi =>
    hbig.not_ge ((Nat.card_le_card_of_injective _ hi).trans hcard.le)
  rw [injective_iff_map_eq_one] at hn
  push Not at hn
  obtain ⟨y,hy,hy'⟩ := hn
  have hcy : Nat.card (zpowers y) = 2 :=
    (Nat.card_zpowers y).trans (orderOf_eq_prime_iff.mpr ⟨h y,hy'⟩)
  let v := mulEquivOfPrimeCardEq hcard hcy
  let f := (zpowers y).subtype.comp (v.toMonoidHom.comp u)
  have hk (x : A) : f (f x) = 1 := by
    have hmem : f x ∈ u.ker := zpowers_le.mpr (MonoidHom.mem_ker.mpr hy)
      (show f x ∈ zpowers y from (v (u x)).property)
    change (zpowers y).subtype (v (u (f x))) = 1
    rw [MonoidHom.mem_ker.mp hmem,map_one,map_one]
  obtain ⟨a,_,hax⟩ := shear f (fun x => mem_center_iff.mpr fun _ => mul_comm _ _) hk
    (p := 2) (fun x => h (f x))
  have hfix : a z = z := MulAction.mem_fixedPoints.mp hz a
  rw [hax,mul_eq_left] at hfix
  exact hi (v.map_eq_one_iff.mp (Subtype.ext hfix))

lemma small_abelian [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X)) (h : IsMulCommutative X)
    (hs : eaSize (Next K X) ≤ eaSize X) : Nat.card X ≤ 2 := by
  let : CommGroup X := { ‹Group X› with mul_comm := h.is_comm.comm }
  apply ea_small hp (hy.of_surjective rightHom rightHom_surjective)
  intro x
  by_contra hx
  let a : MulAut X :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun _ _ => by rw [mul_inv_rev,mul_comm] }
  have inner (y : X) : MulAut.conj y = 1 := by
    apply MulEquiv.ext
    intro z
    simp [MulAut.conj_apply]
  apply hs.not_gt
  apply (growth he).2
  refine ⟨a, by rw [sq]; exact MulEquiv.ext inv_inv, ?_,?_,?_⟩
  · intro z _ hz
    exact inv_eq_iff_mul_eq_one.mpr (by rw [← sq,hz])
  · intro y
    simp [inner]
  · intro y heq
    rw [inner] at heq
    exact hx (by rw [sq]; exact inv_eq_iff_mul_eq_one.mp (DFunLike.congr_fun heq x))

lemma cyclic_small [Finite X] (h : Nat.card X ≤ 2) : IsCyclic X := by
  by_cases e : Nat.card X = 2
  · exact isCyclic_of_prime_card e
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact isCyclic_of_orderOf_eq_card 1 (by simp)

lemma aut_small [Finite X] (h : Nat.card X ≤ 2) (a : MulAut X) : a = 1 := by
  apply MulEquiv.ext
  intro x
  by_cases e : Nat.card X = 2
  · by_cases hx : x = 1
    · simp [hx]
    exact ((Nat.card_eq_two_iff' (1 : X)).mp e).unique (a.map_ne_one_iff.mpr hx) hx
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact Subsingleton.elim _ _

/-- On a binary orbit two successive ties already force a fixed point. -/
lemma binary_orbit [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X)) (hz : IsPGroup 2 (Next K (Next K X)))
    (h₁ : eaSize (Next K X) ≤ eaSize X)
    (h₂ : eaSize (Next K (Next K X)) ≤ eaSize (Next K X)) :
    Nat.card X ≤ 2 ∧ Nonempty (Next K X ≃* X) := by
  have hX : IsMulCommutative X := by
    by_contra hx
    have hY : IsMulCommutative (Next K X) := by
      by_contra hyn
      exact h₂.not_gt (ea_next_strict he hp hy hx hyn)
    have : IsCyclic (Next K X) := cyclic_small (small_abelian he hy hz hY h₂)
    apply hx
    apply MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      ((inr : MulAut X →* Next K X).comp MulAut.conj)
    intro x hx
    exact conj_one (congrArg SemidirectProduct.right (MonoidHom.mem_ker.mp hx))
  have hxs := small_abelian he hp hy hX h₁
  have hY : IsMulCommutative (Next K X) := by
    refine ⟨⟨fun x y => SemidirectProduct.ext ?_ ?_⟩⟩
    · simp [aut_small hxs,mul_comm]
    · simp [aut_small hxs]
  have hys := small_abelian he hy hz hY h₂
  refine ⟨hxs,?_⟩
  by_cases hx : Nat.card X = 2
  · have ex : EA (⊤ : Subgroup X) := by
      intro x _
      rw [← hx,pow_card_eq_one']
    have he' : 2 ≤ eaSize X := by simpa [hx] using ea_bound ex
    have le := he'.trans ((growth he).1.trans
      (show eaSize (Next K X) ≤ Nat.card (Next K X) from card_le_card_group _))
    exact ⟨mulEquivOfPrimeCardEq (le_antisymm hys le) hx⟩
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨MulEquiv.ofBijective (1 : Next K X →* X) ⟨?_,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩⟩
  intro x y _
  exact SemidirectProduct.ext (MonoidHom.ext fun k => Subtype.ext (Subsingleton.elim _ _))
    ((aut_small hxs x.right).trans (aut_small hxs y.right).symm)

variable {P T U N : Type} [Group P] [Group T] [Group U] [Group N]

omit [Group T] in
lemma cop_two [Finite P] (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) :
    (Nat.card P).Coprime (Nat.card T) := by
  obtain ⟨a,ha⟩ := hp.exists_card_eq
  rw [ha]
  exact ho.coprime_two_left.pow_left _

lemma off (h : (Nat.card X).Coprime (Nat.card Y)) (f : X →* Y) (x : X) : f x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard _))

lemma right_restrict [Finite X] [Finite Y] [Finite U]
    (h : (Nat.card X).Coprime (Nat.card Y)) (e : X × U ≃* X × Y) :
    ∃ a : U ≃* Y, ∀ x u, (e (x,u)).2 = a u := by
  let f := (MonoidHom.snd X Y).comp e.toMonoidHom
  let g := f.comp (MonoidHom.inr X U)
  have he (x : X) (u : U) : (e (x,u)).2 = g u := by
    have hx : f (x,1) = 1 := off h (f.comp (MonoidHom.inl X U)) x
    change f (x,u) = f (1,u)
    rw [show (x,u) = ((x,1) : X × U) * (1,u) by simp,map_mul,hx,one_mul]
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_prod,Nat.card_prod] at hc
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨⟨x,u⟩,heq⟩ := e.surjective (1,y)
    exact ⟨u,(he x u).symm.trans (congrArg Prod.snd heq)⟩
  exact ⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hs,Nat.eq_of_mul_eq_mul_left Nat.card_pos hc⟩),he⟩

lemma prod_aut [Finite X] [Finite Y] (h : (Nat.card X).Coprime (Nat.card Y))
    (e : MulAut (X × Y)) :
    ∃ (a : MulAut X) (b : MulAut Y), MulEquiv.prodCongr a b = e := by
  obtain ⟨b,hb⟩ := right_restrict h e
  obtain ⟨a,ha⟩ := right_restrict h.symm
    ((MulEquiv.prodComm.trans e).trans MulEquiv.prodComm)
  exact ⟨a,b,MulEquiv.ext fun ⟨x,y⟩ => Prod.ext (ha y x).symm (hb x y).symm⟩

def join_shear (u : Shear K X) (v : Shear K Y) : Shear K (X × Y) :=
  (((center X).subtype.comp u).prod ((center Y).subtype.comp v)).codRestrict _
    (fun k => mem_center_iff.mpr fun p =>
      Prod.ext (mem_center_iff.mp (u k).property p.1) (mem_center_iff.mp (v k).property p.2))

lemma split_next [Finite X] [Finite Y] (K : Type) [Group K]
    (h : (Nat.card X).Coprime (Nat.card Y)) :
    Nonempty (Next K (X × Y) ≃* Next K X × Next K Y) := by
  let F : Next K X × Next K Y →* Next K (X × Y) :=
    { toFun := fun p => ⟨join_shear p.1.left p.2.left,
        MulEquiv.prodCongr p.1.right p.2.right⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(MulEquiv.ofBijective F ⟨?_,?_⟩).symm⟩
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨x,y⟩ he
    have hl (k : K) : ((x.left k : X),(y.left k : Y)) = (1,1) :=
      congrArg (fun z : Next K (X × Y) => (z.left k).val) he
    have hr (a : X) (b : Y) : (x.right a,y.right b) = (a,b) :=
      congrArg (fun z : Next K (X × Y) => z.right (a,b)) he
    exact Prod.ext (SemidirectProduct.ext
      (MonoidHom.ext fun k => Subtype.ext (congrArg Prod.fst (hl k)))
      (MulEquiv.ext fun a => congrArg Prod.fst (hr a 1)))
      (SemidirectProduct.ext
        (MonoidHom.ext fun k => Subtype.ext (congrArg Prod.snd (hl k)))
        (MulEquiv.ext fun b => congrArg Prod.snd (hr 1 b)))
  · rintro ⟨u,e⟩
    obtain ⟨a,b,rfl⟩ := prod_aut h e
    let f := (center (X × Y)).subtype.comp u
    have hc (k : K) : (f k).1 ∈ center X ∧ (f k).2 ∈ center Y :=
      ⟨mem_center_iff.mpr fun x => congrArg Prod.fst (mem_center_iff.mp (u k).property (x,1)),
       mem_center_iff.mpr fun y => congrArg Prod.snd (mem_center_iff.mp (u k).property (1,y))⟩
    exact ⟨(⟨((MonoidHom.fst X Y).comp f).codRestrict _ (fun k => (hc k).1),a⟩,
      ⟨((MonoidHom.snd X Y).comp f).codRestrict _ (fun k => (hc k).2),b⟩),rfl⟩

lemma split_nil (N : Type) [Group N] [Finite N] [Group.IsNilpotent N] :
    ∃ (P T : Type) (_ : Group P) (_ : Group T), IsPGroup 2 P ∧ Odd (Nat.card T) ∧
      Nonempty (N ≃* P × T) := by
  classical
  obtain ⟨e⟩ := sylPi N
  let I := {p : Pr N // p.val = 2}
  let J := {p : Pr N // ¬p.val = 2}
  let A (p : Pr N) := ↥(Syl N p)
  let r : (∀ p : Pr N, A p) ≃* (∀ i : I, A i.val) × (∀ j : J, A j.val) :=
    { toEquiv := Equiv.piEquivPiSubtypeProd (fun p : Pr N => p.val = 2) A
      map_mul' := fun _ _ => rfl }
  refine ⟨_,_,_,_,?_,?_,⟨e.symm.trans r⟩⟩
  · have h (i : I) : ∃ n, Nat.card (A i.val) = 2 ^ n := by
      have hp : IsPGroup i.val.val (A i.val) := (default : Sylow i.val N).isPGroup'
      exact (show IsPGroup 2 (A i.val) from
        Eq.mp (congrArg (fun p => IsPGroup p (A i.val)) i.property) hp).exists_card_eq
    choose n hn using h
    apply IsPGroup.of_card (n := ∑ i, n i)
    rw [Nat.card_pi]
    simp_rw [hn]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  · rw [Nat.card_pi,← Nat.coprime_two_left]
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    have hp := Nat.prime_of_mem_primeFactors j.val.property
    have : Fact j.val.val.Prime := ⟨hp⟩
    obtain ⟨n,hn⟩ := (default : Sylow j.val N).isPGroup'.exists_card_eq
    rw [show Nat.card (A j.val) = j.val.val ^ n from hn]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm j.property)).pow_right _

lemma image_ea {E : Subgroup X} (he : EA E) (f : E →* Y) (hi : Function.Injective f) :
    EA f.range ∧ Nat.card E = Nat.card f.range := by
  refine ⟨?_,Nat.card_congr (Equiv.ofInjective f hi)⟩
  rintro _ ⟨x,rfl⟩
  rw [← map_pow,show x ^ 2 = (1 : E) from Subtype.ext (he _ x.property),map_one]

lemma ea_iso [Finite X] [Finite Y] (e : X ≃* Y) : eaSize X ≤ eaSize Y := by
  obtain ⟨E,hE,hc⟩ := ea_witness X
  obtain ⟨h,h'⟩ := image_ea hE (e.toMonoidHom.comp E.subtype)
    (e.injective.comp Subtype.coe_injective)
  exact hc.symm.le.trans (h'.le.trans (ea_bound h))

lemma odd_sq (ho : Odd (Nat.card Y)) {y : Y} (hy : y ^ 2 = 1) : y = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ho.coprime_two_left
    (orderOf_dvd_of_pow_eq_one hy) (orderOf_dvd_natCard y))

lemma ea_prod_upper [Finite X] [Finite Y] (ho : Odd (Nat.card Y)) :
    eaSize (X × Y) ≤ eaSize X := by
  obtain ⟨E,hE,hc⟩ := ea_witness (X × Y)
  have h (a : E) : a.val.2 = 1 := odd_sq ho (congrArg Prod.snd (hE _ a.property))
  obtain ⟨ha,hb⟩ := image_ea hE ((MonoidHom.fst X Y).comp E.subtype)
    (fun a b e => Subtype.ext (Prod.ext e ((h a).trans (h b).symm)))
  exact hc.symm.le.trans (hb.le.trans (ea_bound ha))

lemma ea_prod_lower [Finite X] [Finite Y] :
    eaSize X ≤ eaSize (X × Y) ∧ (eaSize (X × Y) ≤ eaSize X → Odd (Nat.card Y)) := by
  obtain ⟨E,hE,hc⟩ := ea_witness X
  let f := (MonoidHom.inl X Y).comp E.subtype
  obtain ⟨ha,hb⟩ := image_ea hE f (fun a b e => Subtype.ext (congrArg Prod.fst e))
  refine ⟨hc.symm.le.trans (hb.le.trans (ea_bound ha)),fun h => ?_⟩
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
  obtain ⟨hy2,hne⟩ := orderOf_eq_prime_iff.mp hy
  have hm : ((1,y) : X × Y) ∈ f.range := by
    apply ea_sat ha (h.trans (hc.symm.le.trans hb.le)) (Prod.ext (one_pow _) hy2)
    rintro _ ⟨x,rfl⟩
    change (1,y) * (x.val,1) = (x.val,1) * (1,y)
    simp
  obtain ⟨x,hx⟩ := hm
  exact hne (congrArg Prod.snd hx).symm

attribute [local instance] Direct.levelGroup

lemma ea_return [Finite K] [Finite N] [Finite X] {d : ℕ}
    (hk : IsCompleteGroup K) (he : Even (Nat.card (Abelianization K)))
    (hn : Group.IsNilpotent N) (hx : Group.IsNilpotent X) (hl : Loop (K × N) d)
    (i : ℕ) (e : Level (K × N) i ≃* K × X) : eaSize N ≤ eaSize X := by
  induction i generalizing N with
  | zero => exact ea_iso (cancel hk hx (show K × N ≃* K × X from e)).some
  | succ i ih =>
    obtain ⟨a⟩ := formula hk hn
    obtain ⟨hl',hn'⟩ := step_nil hk hn hl a
    obtain ⟨s⟩ := shift a i
    exact (growth he).1.trans (ih hn' hl' (s.symm.trans e))

lemma next_two [Finite K] [Finite P] (hp : IsPGroup 2 P)
    (hn : Group.IsNilpotent (Next K P)) : IsPGroup 2 (Next K P) := by
  have : Group.IsNilpotent (MulAut P) := Group.nilpotent_of_surjective
    (rightHom : Next K P →* MulAut P) rightHom_surjective
  have hm : IsPGroup 2 (Shear K P) := by
    obtain ⟨n,h⟩ := hp.exists_card_eq
    intro u
    refine ⟨n,MonoidHom.ext fun k => ?_⟩
    rw [MonoidHom.pow_apply,← h]
    exact Subtype.ext (show (u k : P) ^ Nat.card P = 1 from pow_card_eq_one')
  have : Finite (Shear K P) := Finite.of_injective (inl : Shear K P → Next K P) inl_injective
  obtain ⟨a,ha⟩ := hm.exists_card_eq
  obtain ⟨b,hb⟩ := (primaryTwo hp).exists_card_eq
  apply IsPGroup.of_card (n := a+b)
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,ha,hb,pow_add]

lemma split_step [Finite K] [Finite P] [Finite T] {d : ℕ}
    (hk : IsCompleteGroup K) (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T))
    (hl : Loop (K × P × T) d) :
    Nonempty (MulAut (K × P × T) ≃* K × Next K P × Next K T) ∧
    Loop (K × Next K P × Next K T) d ∧ Group.IsNilpotent (Next K P × Next K T) ∧
    IsPGroup 2 (Next K P) ∧ Odd (Nat.card (Next K T)) ∧ eaSize (Next K P) ≤ eaSize P := by
  obtain ⟨a⟩ := formula hk hn
  obtain ⟨b⟩ := split_next K (cop_two hp ho)
  let e := a.trans (MulEquiv.prodCongr (MulEquiv.refl K) b)
  obtain ⟨hl',hn'⟩ := step_nil hk hn hl e
  have hret := ea_return hk he hn' hn hl' d (loop_step hl e).2.some
  have hle := hret.trans (ea_prod_upper ho)
  have hnil : Group.IsNilpotent (Next K P) :=
    Group.nilpotent_of_surjective (MonoidHom.fst (Next K P) (Next K T)) Prod.fst_surjective
  exact ⟨⟨e⟩,hl',hn',next_two hp hnil,ea_prod_lower.2 (hle.trans (growth he).1),
    ea_prod_lower.1.trans hle⟩

/-- A nonzero odd shear would supply an involution two steps later. -/
lemma odd_untwist (ho : Odd (Nat.card (Next K T)))
    (ho' : Odd (Nat.card (Next K (Next K T)))) :
    Nonempty (Next K T ≃* MulAut T) := by
  have hf : (inr (flipShear K T) : Next K (Next K T)) = 1 := by
    apply odd_sq ho'
    rw [← map_pow,show flipShear K T ^ 2 = 1 by
      rw [sq]
      apply MulEquiv.ext
      intro x
      simp [MulAut.mul_apply,flipShear],map_one]
  have hf' : flipShear K T = 1 := congrArg SemidirectProduct.right hf
  have hz (u : Shear K T) : u = 1 := by
    have hi : u⁻¹ = u := congrArg SemidirectProduct.left
      (DFunLike.congr_fun hf' (inl u))
    have h : (inl u : Next K T) = 1 := by
      apply odd_sq ho
      rw [← map_pow,sq,inv_eq_iff_mul_eq_one.mp hi,map_one]
    exact congrArg SemidirectProduct.left h
  exact ⟨MulEquiv.ofBijective rightHom
    ⟨fun a b h => SemidirectProduct.ext ((hz a.left).trans (hz b.left).symm) h,
      rightHom_surjective⟩⟩

lemma ordinary_pair [Finite K] [Finite P] [Finite T] {d : ℕ}
    (hk : IsCompleteGroup K) (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T))
    (hl : Loop (K × P × T) d) :
    Nonempty (MulAut (K × P × T) ≃* K × P × MulAut T) ∧ Odd (Nat.card (MulAut T)) := by
  obtain ⟨⟨e⟩,hl',hn',hp',ho',h₁⟩ := split_step hk he hp ho hn hl
  obtain ⟨_,_,_,hp'',ho'',h₂⟩ := split_step hk he hp' ho' hn' hl'
  obtain ⟨_,⟨b⟩⟩ := binary_orbit he hp hp' hp'' h₁ h₂
  obtain ⟨a⟩ := odd_untwist ho' ho''
  exact ⟨⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr b a))⟩,
    (Nat.card_congr a.toEquiv) ▸ ho'⟩

lemma paired_tower [Finite K] [Finite P] [Finite T] {d : ℕ}
    (hk : IsCompleteGroup K) (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T))
    (hl : Loop (K × P × T) d) (i : ℕ) :
    Nonempty (Level (K × P × T) i ≃* K × P × Level T i) := by
  induction i generalizing T with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ i ih =>
    obtain ⟨⟨e⟩,ho'⟩ := ordinary_pair hk he hp ho hn hl
    obtain ⟨hl',hn'⟩ := step_nil hk hn hl e
    obtain ⟨r⟩ := ih ho' hn' hl'
    obtain ⟨s⟩ := shift e i
    obtain ⟨t⟩ := shift (MulEquiv.refl (MulAut T)) i
    exact ⟨(s.trans r).trans (MulEquiv.prodCongr (MulEquiv.refl K)
      (MulEquiv.prodCongr (MulEquiv.refl P) t.symm))⟩

lemma odd_cycle {G : Type} [Group G] [Finite K] [Finite P] [Finite T]
    (hk : IsCompleteGroup K) (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) (hn : Group.IsNilpotent (P × T))
    (e : G ≃* K × P × T) (hc : OnCycle G) : OnCycle T := by
  obtain ⟨_,hem,d,hd,⟨r⟩⟩ := hc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨s⟩ := level_congr e (d+1)
    have hl : Loop (K × P × T) d := ⟨s.symm.trans (r.trans e)⟩
    obtain ⟨⟨a⟩,_⟩ := ordinary_pair hk he hp ho hn hl
    obtain ⟨b⟩ := paired_tower hk he hp ho hn hl (d+1)
    have : Finite (Level T (d+1)) := level_finite _
    obtain ⟨c⟩ := cancel hk hn (b.symm.trans hl.some)
    obtain ⟨t,_⟩ := right_restrict (cop_two hp ho) c
    refine ⟨inferInstance,⟨fun f => hem.false ?_⟩,d+1,hd,⟨t⟩⟩
    exact ((MulAut.congr e).trans a).trans ((MulEquiv.prodCongr (MulEquiv.refl K)
      (MulEquiv.prodCongr (MulEquiv.refl P) f)).trans e.symm)

end Twist

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G)
    (hd : DirectShape G K N) (heven : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨⟨e⟩,hk,hn⟩ := hd
  have : Finite G := hG.1
  have : Finite (K × N) := Finite.of_equiv G e.toEquiv
  have : Finite K := Finite.of_injective (fun k : K => (k, (1 : N))) (by simp [Function.Injective])
  have : Finite N := Finite.of_injective (fun n : N => ((1 : K), n)) (by simp [Function.Injective])
  obtain ⟨P,T,_,_,hp,ho,⟨s⟩⟩ := Twist.split_nil N
  have : Finite (P × T) := Finite.of_equiv N s.toEquiv
  have : Finite P := Finite.of_injective (fun p : P => (p, (1 : T))) (by simp [Function.Injective])
  have : Finite T := Finite.of_injective (fun t : T => ((1 : P), t)) (by simp [Function.Injective])
  have hpt : Group.IsNilpotent (P × T) := Group.nilpotent_of_mulEquiv s
  have ht : Group.IsNilpotent T :=
    Group.nilpotent_of_surjective (MonoidHom.snd P T) Prod.snd_surjective
  exact Direct.PrimeReduction.odd_case ho ht (Twist.odd_cycle hk heven hp ho hpt
    (e.trans (MulEquiv.prodCongr (MulEquiv.refl K) s)) hG)

end MO27861Skel
