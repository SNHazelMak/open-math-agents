import Mathlib

/-!
# mo-27861 Lean skeleton (Draft–Sketch–Prove phase)

Target direction: `OMA.disproof : ¬ main` — no finite group has a nonconstant periodic automorphism tower.

Every `sorry` below is one node of the minimal-cycle case tree. The convergence metric is the number of `sorry`s
(see `research/mo-27861/LEARNINGS.md`, "Lean-skeleton phase"). Two kinds:

* formalisation nodes (`R_nil`, `R_direct`): mathematics verified informally (S1, D1, A2), Lean work only;
* research leaves (`L_two`, `L_odd`, `L_twist`, `L_nondirect`): OPEN. Our finite-range results (2-group members
  ≥ 2048, 3-group members ≥ 3⁹, nondirect ≥ 18432, twisted ≥ 2²²) are GAP computations over all groups of
  orders up to 2¹⁰ and are NOT Lean-feasible without `native_decide`; a leaf can only close by a uniform argument.

The case split itself (`disproof` at the bottom) is sorry-free.
-/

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

/-! ## Formalisation nodes (proved in Lean, round 19 nexus run 6c673b76, gpt-6.3-astra) -/

/-! ### R_nil (r19/Rnil_a1.lean) -/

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

/-! ### R_direct (r19/Rdirect_a1.lean) -/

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

theorem R_direct (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (hodd : Odd (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨⟨e⟩, hk, hn⟩ := hd
  have : Finite G := hG.1
  have : Finite (K × N) := Finite.of_equiv G e.toEquiv
  have : Finite K := Finite.of_injective (fun k : K => (k, (1 : N))) (by simp [Function.Injective])
  have : Finite N := Finite.of_injective (fun n : N => ((1 : K), n)) (by simp [Function.Injective])
  have hc := Direct.reduce hk hn hodd e hG
  exact Direct.PrimeReduction.nil_case hn hc

/-! ## Research leaves (OPEN) -/

/-- No nonconstant periodic tower of finite 2-groups. Known: every member has order ≥ 2048 (P7), ≥ 4096 pending P8. -/
theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G := by
  sorry

/-- No nonconstant periodic tower of finite odd `p`-groups. Known: members ≥ p⁸, ≥ 3⁹ for p = 3 (O8). -/
theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G := by
  sorry

/-- No all-direct member `K × N` with `|K^ab|` even on a cycle (contains every twisted 2-orbit; known ≥ 6·2²²). -/
theorem L_twist (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (heven : Even (Nat.card (Abelianization K))) : False := by
  sorry

/-- No non-nilpotent cycle member outside the all-direct shape (S1 "nondirect component"; known ≥ 18432). -/
theorem L_nondirect (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  sorry

/-! ## Assembly (sorry-free) -/

theorem pgroup_case (p : ℕ) (H : Type) [Group H] (hp : p.Prime) (hH : OnCycle H) (hP : IsPGroup p H) :
    False := by
  by_cases h2 : p = 2
  · subst h2
    exact L_two H hH hP
  · exact L_odd p H hp h2 hH hP

theorem disproof :
    ¬ (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsEmpty (MulAut G ≃* G) ∧
      ∃ n : ℕ, 2 ≤ n ∧
        letI := (tower G n).2
        Nonempty ((tower G n).1 ≃* G)) := by
  rintro ⟨G, _, hfin, hemp, hn⟩
  have hc : OnCycle G := ⟨hfin, hemp, hn⟩
  by_cases hpg : ∃ p : ℕ, p.Prime ∧ IsPGroup p G
  · obtain ⟨p, hp, hP⟩ := hpg
    exact pgroup_case p G hp hc hP
  have hnp : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G := fun p hp hP => hpg ⟨p, hp, hP⟩
  by_cases hnil : Group.IsNilpotent G
  · obtain ⟨p, H, _, hp, hH, hP⟩ := R_nil G hc hnil hnp
    exact pgroup_case p H hp hH hP
  by_cases hds : ∃ (K N : Type) (_ : Group K) (_ : Group N), DirectShape G K N
  · obtain ⟨K, N, _, _, hd⟩ := hds
    rcases Nat.even_or_odd (Nat.card (Abelianization K)) with he | ho
    · exact L_twist G K N hc hd he
    · obtain ⟨p, H, _, hp, hH, hP⟩ := R_direct G K N hc hd ho
      exact pgroup_case p H hp hH hP
  · exact L_nondirect G hc hnil fun K N _ _ hd => hds ⟨K, N, inferInstance, inferInstance, hd⟩

end MO27861Skel
