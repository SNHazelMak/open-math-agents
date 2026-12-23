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

namespace NilReduction

variable {G H : Type} [Group G] [Group H]

abbrev Level (G : Type) [Group G] (i : ℕ) := (tower G i).1

local instance levelGroup (G : Type) [Group G] (i : ℕ) : Group (Level G i) :=
  (tower G i).2

theorem levelCongr (e : G ≃* H) (i : ℕ) : Nonempty (Level G i ≃* Level H i) := by
  induction i with
  | zero => exact ⟨e⟩
  | succ i ih =>
    obtain ⟨f⟩ := ih
    exact ⟨MulAut.congr f⟩

theorem levelAdd (G : Type) [Group G] (i j : ℕ) :
    Nonempty (Level G (i+j) ≃* Level (Level G i) j) := by
  induction j with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ j ih =>
    obtain ⟨f⟩ := ih
    exact ⟨MulAut.congr f⟩

theorem levelShift (G : Type) [Group G] (i : ℕ) :
    Nonempty (Level G (i+1) ≃* Level (MulAut G) i) := by
  rw [Nat.add_comm]
  exact levelAdd G 1 i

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

/-- Nilpotence travels backwards through conjugation because its kernel is central.
On a periodic tower this suffices to propagate it forwards as well. -/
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

/-- An automorphism cannot mix coprime coordinates: the product of all other orders
annihilates the kernel of the projection and is coprime to the target order. -/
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

/-- Map the nontrivial quotient by `D` onto the central line generated by `z`.
Commutation with the associated shear forces `a` to preserve this line, and to
fix it pointwise when the line has order two or `a` fixes the quotient. -/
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

/-- A nontrivial central displacement yields a displacement of order `p` by
taking powers. Once fixed, it contradicts the coprime order of `a`. -/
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

/-- In an abelian group of odd prime-power order, keep a nontrivial cyclic
coordinate and invert its complement. `noMove` forces the complement to vanish. -/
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
  have hy2 : y ^ 2 = 1 := by rw [sq]; simpa only [ht] using inv_mul_cancel y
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

section Components

variable {p : ℕ} [hp : Fact p.Prime] [Finite G]

theorem sylCongr [Finite H] (p : ℕ) [Fact p.Prime] (e : G ≃* H) :
    Nonempty (Syl G p ≃* Syl H p) := by
  let Q := Sylow.mapSurjective (f := e.toMonoidHom) e.surjective (default : Sylow p G)
  exact ⟨(e.subgroupMap (Syl G p)).trans (Q.equiv default)⟩

omit hp [Finite G] in
theorem sylFull (hg : IsPGroup p G) : Nonempty (Syl G p ≃* G) := by
  have ht : IsPGroup p (⊤ : Subgroup G) := hg.to_subgroup _
  have he : Syl G p = ⊤ := ((default : Sylow p G).is_maximal' ht le_top).symm
  exact ⟨(MulEquiv.subgroupCongr he).trans Subgroup.topEquiv⟩

theorem autBinary (hg : IsPGroup 2 G) [IsCyclic G] : IsPGroup 2 (MulAut G) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hg
  cases n with
  | zero => exact IsPGroup.of_card (n := 0) (by rw [IsCyclic.card_mulAut, hn]; simp)
  | succ n =>
    exact IsPGroup.of_card (n := n) (by rw [IsCyclic.card_mulAut, hn,
      Nat.totient_prime_pow_succ Nat.prime_two]; simp)

/-- Only a nontrivial cyclic odd Sylow factor can supply a different prime. -/
def Bad (G : Type) [Group G] (p : ℕ) :=
  p ∈ (Nat.card G).primeFactors ∧ p ≠ 2 ∧ IsCyclic (Syl G p)

variable [Group.IsNilpotent G] [Group.IsNilpotent (MulAut G)]

theorem sylAutNil (i : Pr G) : Group.IsNilpotent (MulAut (Syl G i)) := by
  classical
  obtain ⟨e⟩ := sylAutPi G
  have : Group.IsNilpotent (∀ j : Pr G, MulAut (Syl G j)) := Group.nilpotent_of_mulEquiv e.symm
  apply Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun j : Pr G => MulAut (Syl G j)) i)
  exact fun x => ⟨Pi.mulSingle i x, Pi.mulSingle_eq_same _ _⟩

theorem sylAutPrimary (i : Pr G) (hn : ¬ Bad G i) : IsPGroup i (MulAut (Syl G i)) := by
  have : Fact (Nat.Prime i.val) := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have := sylAutNil i
  by_cases hc : IsCyclic (Syl G i)
  · have he : i.val = 2 := by_contra fun h => hn ⟨i.property, h, hc⟩
    have h : IsPGroup i.val (Syl G i) := (default : Sylow i G).isPGroup'
    rw [he] at h hc ⊢
    exact autBinary h
  · exact autPrimary (default : Sylow i G).isPGroup' hc

theorem noOther (hl : ∀ r, p < r → ¬ Bad G r) (i : Pr G) (hne : i.val ≠ p) :
    p.Coprime (Nat.card (MulAut (Syl G i))) := by
  have hi := Nat.prime_of_mem_primeFactors i.property
  have : Fact (Nat.Prime i.val) := ⟨hi⟩
  by_cases hb : Bad G i
  · have lt : i.val < p := lt_of_le_of_ne (le_of_not_gt fun h => hl _ h hb) hne
    have hc := hb.2.2
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (default : Sylow i G).isPGroup'
    rw [IsCyclic.card_mulAut, show Nat.card (Syl G i) = i.val ^ k from hk]
    cases k with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow_succ hi]
      exact (((Nat.coprime_primes hp.out hi).mpr hne.symm).pow_right n).mul_right
        (Nat.coprime_of_lt_prime (by have := hi.two_le; omega) (by omega) hp.out)
  · obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (sylAutPrimary i hb)
    rw [hk]
    exact ((Nat.coprime_primes hp.out hi).mpr hne.symm).pow_right _

/-- In the absence of larger cyclic odd factors every `p`-element in the
successor is supported on the `p` coordinate. Projection identifies its Sylow. -/
theorem isolate (hl : ∀ r, p < r → ¬ Bad G r) :
    (p ∈ (Nat.card (MulAut G)).primeFactors → p ∈ (Nat.card G).primeFactors) ∧
    (p ∈ (Nat.card G).primeFactors →
      Nonempty (Syl (MulAut G) p ≃* Syl (MulAut (Syl G p)) p)) := by
  classical
  obtain ⟨e⟩ := sylAutPi G
  let P := (default : Sylow p (MulAut G))
  have van (x : P) (j : Pr G) (hj : j.val ≠ p) : e.symm x.val j = 1 := by
    obtain ⟨k,hk⟩ := P.isPGroup' x
    have he : x.val ^ p ^ k = 1 := congrArg Subtype.val hk
    have hx : e.symm x.val j ^ p ^ k = 1 := by
      rw [← Pi.pow_apply, ← map_pow, he, map_one, Pi.one_apply]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ((noOther hl j hj).pow_left k)
      (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_natCard _))
  constructor
  · intro hin
    by_contra h
    have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr
      (P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hin))
    obtain ⟨x,hx⟩ := exists_ne (1 : P)
    exact hx (Subtype.ext (e.symm.map_eq_one_iff.mp (funext fun j =>
      van x j (fun he => h (he ▸ j.property)))))
  · intro hin
    let i : Pr G := ⟨p,hin⟩
    let f := (Pi.evalMonoidHom (fun j : Pr G => MulAut (Syl G j)) i).comp e.symm.toMonoidHom
    have hf : Function.Surjective f := by
      intro y
      refine ⟨e (Pi.mulSingle i y), ?_⟩
      change e.symm (e _) i = y
      rw [e.symm_apply_apply, Pi.mulSingle_eq_same]
    let Q := Sylow.mapSurjective hf P
    have inj : Function.Injective (f.subgroupMap P) := by
      apply (MonoidHom.ker_eq_bot_iff _).mp
      apply eq_bot_iff.mpr
      intro x hx
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      apply e.symm.map_eq_one_iff.mp
      funext j
      by_cases hj : j.val = p
      · have hji : j = i := Subtype.ext hj
        subst j
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      exact van x j hj
    exact ⟨(MulEquiv.ofBijective (f.subgroupMap P) ⟨inj,f.subgroupMap_surjective P⟩).trans
      (Q.equiv default)⟩

theorem badDrop (hl : ∀ r, p < r → ¬ Bad G r) (hb : Bad (MulAut G) p) :
    Bad G p ∧ Nat.card (Syl (MulAut G) p) < Nat.card (Syl G p) := by
  obtain ⟨occ, iso⟩ := isolate hl
  have hin := occ hb.1
  let i : Pr G := ⟨p,hin⟩
  obtain ⟨e⟩ := iso hin
  have hc : IsCyclic (Syl G p) := by
    by_contra hn
    have : Group.IsNilpotent (MulAut (Syl G p)) := sylAutNil i
    have hg : IsPGroup p (Syl G p) := (default : Sylow p G).isPGroup'
    obtain ⟨f⟩ := sylFull (autPrimary hg hn)
    exact autNoncyclic hg hb.2.1 hn ((e.trans f).isCyclic.mp hb.2.2)
  refine ⟨⟨hin, hb.2.1, hc⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  refine lt_of_le_of_lt (Subgroup.card_le_card_group _) ?_
  rw [IsCyclic.card_mulAut]
  exact Nat.totient_lt _ ((Subgroup.one_lt_card_iff_ne_bot _).mpr
    ((default : Sylow p G).ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hin)))

end Components

/-- Above a maximal cyclic odd prime at level zero no new such prime can appear;
the size of its own Sylow factor decreases strictly while it persists. -/
theorem badBound (hc : OnCycle G) (hn : Group.IsNilpotent G) (p : ℕ) (hp : p.Prime)
    (hl : ∀ r, p < r → ¬ Bad G r) (n : ℕ) :
    (∀ r, p < r → ¬ Bad (Level G n) r) ∧
    (Bad (Level G n) p → Nat.card (Syl (Level G n) p) + n ≤ Nat.card (Syl G p)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => exact ⟨hl, fun _ => le_rfl⟩
  | succ n ih =>
    have : Finite (Level G n) := (levelCycle hc n).1
    have : Group.IsNilpotent (Level G n) := levelNil hc hn n
    have : Group.IsNilpotent (MulAut (Level G n)) := levelNil hc hn (n+1)
    constructor
    · intro r hr hb
      have : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hb.1⟩
      exact ih.1 r hr (badDrop (G := Level G n) (p := r)
        (fun s hs => ih.1 s (lt_trans hr hs)) hb).1
    · intro hb
      obtain ⟨hb', hlt⟩ := badDrop ih.1 hb
      change Nat.card (Syl (Level G (n+1)) p) < Nat.card (Syl (Level G n) p) at hlt
      have := ih.2 hb'
      omega

theorem noBad (hc : OnCycle G) (hn : Group.IsNilpotent G) : ∀ p, ¬ Bad G p := by
  classical
  intro q hq
  let s := (Nat.card G).primeFactors.filter (Bad G)
  have hs : s.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq.1,hq⟩⟩
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image id hs
  have hb := (Finset.mem_filter.mp hp).2
  have hl : ∀ r, p < r → ¬ Bad G r := fun r hr h =>
    (not_le.mpr hr) (hmax r (Finset.mem_filter.mpr ⟨h.1,h⟩))
  have hprime := Nat.prime_of_mem_primeFactors hb.1
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨n,h2,⟨e⟩⟩ := hc.2.2
  have : Finite G := hc.1
  have : Finite (Level G n) := (levelCycle hc n).1
  obtain ⟨f⟩ := sylCongr p (G := Level G n) e
  have hb' : Bad (Level G n) p := by
    refine ⟨?_,hb.2.1,f.isCyclic.mpr hb.2.2⟩
    rw [Nat.card_congr e.toEquiv]
    exact hb.1
  have hle := (badBound hc hn p hprime hl n).2 hb'
  rw [Nat.card_congr f.toEquiv] at hle
  omega

theorem componentTower (hc : OnCycle G) (hn : Group.IsNilpotent G) (p n : ℕ)
    (hin : p ∈ (Nat.card (Level G n)).primeFactors) :
    Nonempty (Level (Syl G p) n ≃* Syl (Level G n) p) := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hin⟩
  induction n with
  | zero => exact ⟨MulEquiv.refl _⟩
  | succ n ih =>
    have h := levelCycle hc n
    have : Finite (Level G n) := h.1
    have hnil := levelNil hc hn n
    have : Group.IsNilpotent (MulAut (Level G n)) := levelNil hc hn (n+1)
    have good := noBad h hnil
    obtain ⟨occ, iso⟩ := isolate (G := Level G n) (p := p) (fun r _ => good r)
    have hi := occ hin
    obtain ⟨e⟩ := ih hi
    obtain ⟨f⟩ := iso hi
    obtain ⟨g⟩ := sylFull (sylAutPrimary (G := Level G n) ⟨p,hi⟩ (good p))
    exact ⟨(MulAut.congr e).trans (f.trans g).symm⟩

theorem componentReturn (hc : OnCycle G) (hn : Group.IsNilpotent G) (i : Pr G)
    (hm : IsEmpty (MulAut (Syl G i) ≃* Syl G i)) : OnCycle (Syl G i) := by
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  obtain ⟨n,h2,⟨e⟩⟩ := hc.2.2
  have : Finite G := hc.1
  have : Finite (Level G n) := (levelCycle hc n).1
  have hin : i.val ∈ (Nat.card (Level G n)).primeFactors := by
    rw [Nat.card_congr e.toEquiv]
    exact i.property
  obtain ⟨f⟩ := componentTower hc hn i n hin
  obtain ⟨g⟩ := sylCongr i (G := Level G n) e
  exact ⟨inferInstance, hm, n, h2, ⟨f.trans g⟩⟩

end NilReduction

open NilReduction

theorem R_nil (G : Type) [Group G] (hG : OnCycle G) (hnil : Group.IsNilpotent G)
    (hnp : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  classical
  -- The component argument also works when the original group is primary.
  clear hnp
  have : Finite G := hG.1
  by_contra h
  have fixed : ∀ i : Pr G, Nonempty (MulAut (Syl G i) ≃* Syl G i) := by
    intro i
    by_contra he
    exact h ⟨i, Syl G i, inferInstance, Nat.prime_of_mem_primeFactors i.property,
      componentReturn hG hnil i ⟨fun e => he ⟨e⟩⟩, (default : Sylow i G).isPGroup'⟩
  obtain ⟨e⟩ := sylAutPi G
  obtain ⟨f⟩ := sylPi G
  exact hG.2.1.false ((e.symm.trans (MulEquiv.piCongrRight fun i => (fixed i).some)).trans f)

end MO27861Skel
