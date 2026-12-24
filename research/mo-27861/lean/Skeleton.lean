import Mathlib

/-!
# mo-27861 Lean skeleton (Draft–Sketch–Prove phase)

Target direction: `OMA.disproof : ¬ main` — no finite group has a nonconstant periodic automorphism tower.

Every `sorry` below is one node of the minimal-cycle case tree. The convergence metric is the number of `sorry`s
(see `research/mo-27861/LEARNINGS.md`, "Lean-skeleton phase"). Two kinds:

* formalisation nodes (`R_nil`, `R_direct`): mathematics verified informally (S1, D1, A2), Lean work only;
* `L_twist`: CLOSED in round 23 (nexus run 3bc053df). `twist_to_odd` (binary elementary rank strictly increases
  along the twisted tower, Aletheia Ltw3) reduces it to `L_odd`;
* `L_nondirect`: CLOSED in round 24 (nexus run 043f29a3, route NdA). `nondirect_false` formalises Lnd3b §4
  (intrinsic hypercentre / nilpotent-residual argument: every non-nilpotent cycle member is complete × nilpotent);
* research leaves (`L_two`, `L_odd`): OPEN. Our finite-range results (2-group members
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

local instance levelGroupPR (G : Type) [Group G] (n : ℕ) : Group (Direct.Level G n) := Direct.levelGroup G n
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
  refine ⟨p,Syl G p,inferInstance,Nat.prime_of_mem_primeFactors p.property,
    fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr
      (he ▸ (Nat.mem_primeFactors.mp p.property).2.1 : 2 ∣ Nat.card G)),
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

/- The twisted case. We count the elements of a largest elementary 2-subgroup,
not the number of generators. -/
namespace Direct
open Subgroup SemidirectProduct PrimeReduction
local instance centerComm' (N : Type) [Group N] : CommGroup (center N) := centerComm N
local instance finiteNext' {K N : Type} [Group K] [Group N] [Finite K] [Finite N] : Finite (Next K N) :=
  finiteNext
local instance levelGroup' (G : Type) [Group G] (n : ℕ) : Group (Level G n) := levelGroup G n
variable {K G N X Y P T : Type} [Group K] [Group G] [Group N] [Group X] [Group Y] [Group P] [Group T]

def Binary (X : Type) [Group X] := ∀ x : X, x ^ 2 = 1

theorem largest (X : Type) [Group X] [Finite X] :
    ∃ E : Subgroup X, Binary E ∧ ∀ B : Subgroup X, Binary B → Nat.card B ≤ Nat.card E := by
  classical
  let _ := Fintype.ofFinite (Subgroup X)
  let s := Finset.univ.filter (fun H : Subgroup X => Binary H)
  have hs : s.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨E,hE,hm⟩ := s.exists_max_image (fun H => Nat.card H) hs
  exact ⟨E,(Finset.mem_filter.mp hE).2,fun B hB => hm B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩)⟩

noncomputable def eaSize (X : Type) [Group X] [Finite X] :=
  Nat.card (largest X).choose

theorem ea_le [Finite X] [Finite Y] (f : X →* Y) (hi : Function.Injective f) (hb : Binary X) :
    Nat.card X ≤ eaSize Y := by
  have h : Binary f.range := by
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change f x ^ 2 = 1
    rw [← map_pow,hb,map_one]
  exact (Nat.card_le_card_of_injective _ (show Function.Injective f.rangeRestrict from
    fun _ _ e => hi (congrArg Subtype.val e))).trans ((largest Y).choose_spec.2 _ h)

theorem ea_mono [Finite X] [Finite Y] (f : X →* Y) (hi : Function.Injective f) :
    eaSize X ≤ eaSize Y :=
  ea_le (f.comp (largest X).choose.subtype) (hi.comp Subtype.coe_injective) (largest X).choose_spec.1

theorem ea_congr [Finite X] [Finite Y] (e : X ≃* Y) : eaSize X = eaSize Y :=
  le_antisymm (ea_mono e.toMonoidHom e.injective) (ea_mono e.symm.toMonoidHom e.symm.injective)

theorem binary_prod (hx : Binary X) (hy : Binary Y) : Binary (X × Y) :=
  fun x => Prod.ext (hx x.1) (hy x.2)

theorem ea_rigid [Finite X] [Finite Y] (f : X →* Y) (hi : Function.Injective f)
    (hb : Binary X) (he : eaSize Y ≤ Nat.card X) (z : Y) (hz : z ^ 2 = 1)
    (hc : ∀ x, Commute (f x) z) : z ∈ f.range := by
  let g := f.noncommCoprod (zpowers z).subtype (by
    intro x w
    obtain ⟨w,n,rfl⟩ := w
    exact (hc x).zpow_right n)
  have hz' : Binary (zpowers z) := by
    intro w
    apply Subtype.ext
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers w.property).trans (orderOf_dvd_of_pow_eq_one hz))
  have hle : f.range ≤ g.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1),mul_one _⟩
  have hge : Nat.card g.range ≤ Nat.card f.range := by
    have h : Binary g.range := by
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change g x ^ 2 = 1
      rw [← map_pow, binary_prod hb hz' x, map_one]
    exact ((largest Y).choose_spec.2 _ h).trans (he.trans
      (Nat.card_le_card_of_injective _ (show Function.Injective f.rangeRestrict from
        fun _ _ e => hi (congrArg Subtype.val e))))
  rw [eq_of_le_of_card_ge hle hge]
  exact ⟨(1,⟨z,mem_zpowers z⟩),by simp [g]⟩

abbrev CTwo := Multiplicative (ZMod 2)

theorem cardCTwo : Nat.card CTwo = 2 := by
  change Nat.card (ZMod 2) = _
  exact Nat.card_zmod _

theorem character [Finite K] (he : Even (Nat.card (Abelianization K))) :
    ∃ χ : K →* CTwo, Function.Surjective χ := by
  let s : Abelianization K →* Abelianization K := powMonoidHom 2
  have hs : s.range ≠ ⊤ := by
    intro h
    have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h)
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 he.two_dvd
    obtain ⟨h₁,h₂⟩ := orderOf_eq_prime_iff.mp hx
    exact h₂ (hi (h₁.trans (map_one s).symm))
  have : Nontrivial (Abelianization K ⧸ s.range) := not_subsingleton_iff_nontrivial.mp
    (fun h => hs (QuotientGroup.subgroup_eq_top_of_subsingleton s.range h))
  have hp : IsPGroup 2 (Abelianization K ⧸ s.range) := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective s.range y
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  obtain ⟨f,hf⟩ := PrimeReduction.primeQuotient hp cardCTwo
  exact ⟨(f.comp (QuotientGroup.mk' s.range)).comp Abelianization.of,
    (hf.comp (QuotientGroup.mk'_surjective s.range)).comp QuotientGroup.mk_surjective⟩

theorem bitHom (χ : K →* CTwo) (z : X) (hz : z ^ 2 = 1) :
    ∃ f : K →* X, ∀ k, f k = if χ k = 1 then 1 else z := by
  refine ⟨{ toFun := fun k => if χ k = 1 then 1 else z
            map_one' := by simp
            map_mul' := ?_ }, fun k => rfl⟩
  intro x y
  rw [map_mul]
  by_cases hx : χ x = 1
  · simp [hx]
  by_cases hy : χ y = 1
  · simp [hy]
  have hxy := ((Nat.card_eq_two_iff' (1 : CTwo)).mp cardCTwo).unique hx hy
  have h2 : χ x * χ y = 1 := by
    rw [← hxy, ← pow_two]
    simpa only [cardCTwo] using (show χ x ^ Nat.card CTwo = 1 from pow_card_eq_one')
  simp [h2,hx,hy,← pow_two,hz]

def Extra (X : Type) [Group X] (a : MulAut X) : Prop :=
  a ^ 2 = 1 ∧ (∀ z ∈ center X, z ^ 2 = 1 → a z = z) ∧
    (∀ x, Commute (MulAut.conj x) a)

theorem inner_trivial (x : X) (m : Shear K X) : action K X (MulAut.conj x) m = m := by
  ext k
  change x * (m k : X) * x⁻¹ = (m k : X)
  exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp (m k).property x)

theorem kerCopy (E : Subgroup X) (hb : Binary E) (χ : K →* CTwo)
    (hχ : Function.Surjective χ) :
    let f := (MulAut.conj : X →* MulAut X).comp E.subtype
    ∃ b : f.ker →* Shear K X, Function.Injective b := by
  intro f
  have hc (x : f.ker) : (x.val : X) ∈ center X := by
    have h : MulAut.conj (x.val : X) = 1 := x.property
    exact mem_center_iff.mpr fun y =>
      (mul_inv_eq_iff_eq_mul.mp (show (x.val : X) * y * (x.val : X)⁻¹ = y from
        DFunLike.congr_fun h y)).symm
  let z (x : f.ker) : center X := ⟨x.val,hc x⟩
  have hz (x : f.ker) : z x ^ 2 = 1 := Subtype.ext (congrArg E.subtype (hb x.val))
  choose b h using fun x => bitHom χ (z x) (hz x)
  refine ⟨{ toFun := b
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · apply MonoidHom.ext
    intro k
    rw [h]
    split <;> rfl
  · intro x y
    apply MonoidHom.ext
    intro k
    rw [MonoidHom.mul_apply,h,h,h]
    split
    · rw [one_mul]
    · rfl
  · intro x y e
    obtain ⟨t,ht⟩ := exists_ne (1 : CTwo)
    obtain ⟨k,rfl⟩ := hχ t
    have he : b x k = b y k := DFunLike.congr_fun e k
    rw [h,h,if_neg ht,if_neg ht] at he
    exact Subtype.ext (Subtype.ext (congrArg (center X).subtype he))

/- Conjugation sends E into Aut X. A single binary character of K copies its
kernel into the shears, recovering all of |E|. At equality any extra commuting
involution must already be in this product. -/
theorem growth [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) ∧
    (eaSize (Next K X) ≤ eaSize X → ∀ a : MulAut X, Extra X a → ∃ x, MulAut.conj x = a) := by
  let E := (largest X).choose
  have hb : Binary E := (largest X).choose_spec.1
  let f := (MulAut.conj : X →* MulAut X).comp E.subtype
  obtain ⟨χ,hχ⟩ := character he
  obtain ⟨b,hi⟩ := kerCopy E hb χ hχ
  have hr : Binary f.range := by
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change f x ^ 2 = 1
    rw [← map_pow,hb,map_one]
  have hk : Binary f.ker := fun x => Subtype.ext (hb x.val)
  have ht (u : f.range) (m : Shear K X) : action K X u.val m = m := by
    obtain ⟨_,x,rfl⟩ := u
    exact inner_trivial _ _
  let j : f.range × f.ker →* Next K X :=
    { toFun := fun x => ⟨b x.2,x.1.val⟩
      map_one' := SemidirectProduct.ext (map_one b) rfl
      map_mul' := by
        intro x y
        apply SemidirectProduct.ext
        · change b (x.2 * y.2) = b x.2 * action K X x.1.val (b y.2)
          rw [map_mul,ht]
        · rfl }
  have hj : Function.Injective j := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg SemidirectProduct.right e)) (hi (congrArg SemidirectProduct.left e))
  have hc : Nat.card (f.range × f.ker) = eaSize X := by
    rw [Nat.card_prod, ← index_ker, index_mul_card]
    rfl
  refine ⟨hc ▸ ea_le j hj (binary_prod hr hk), ?_⟩
  intro h a ha
  have ha' : (inr a : Next K X) ^ 2 = 1 := by rw [← map_pow,ha.1,map_one]
  have comm (w : f.range × f.ker) : Commute (j w) (inr a) := by
    show j w * inr a = inr a * j w
    apply SemidirectProduct.ext
    · change b w.2 * action K X w.1.val 1 = 1 * action K X a (b w.2)
      rw [map_one,mul_one,one_mul]
      ext k
      have hh : b w.2 ^ 2 = 1 := by rw [← map_pow,hk,map_one]
      have hz : (b w.2 k : X) ^ 2 = 1 := by
        have e := DFunLike.congr_fun hh k
        rw [MonoidHom.pow_apply] at e
        exact congrArg Subtype.val e
      exact (ha.2.1 _ (b w.2 k).property hz).symm
    · obtain ⟨x,hx⟩ := w.1.property
      change w.1.val * a = a * w.1.val
      rw [← hx]
      exact ha.2.2 _
  obtain ⟨w,hw⟩ := ea_rigid j hj (binary_prod hr hk) (h.trans_eq hc.symm) _ ha' comm
  obtain ⟨x,hx⟩ := w.1.property
  exact ⟨x,hx.trans (congrArg SemidirectProduct.right hw)⟩

def Abel (X : Type) [Group X] := ∀ x y : X, x * y = y * x

theorem centralBit [Finite X] (hp : IsPGroup 2 X) (M : Subgroup X)
    [M.Normal] [Nontrivial M] : ∃ z ∈ M, z ∈ center X ∧ z ^ 2 = 1 ∧ z ≠ 1 := by
  obtain ⟨n,hn,hn'⟩ := (hp.to_subgroup M).nontrivial_iff_card.mp inferInstance
  have hd : 2 ∣ Nat.card M := hn'.symm ▸ dvd_pow_self _ hn.ne'
  obtain ⟨x,hx,hnx⟩ := (hp.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    M hd (a := 1) (fun g => smul_one g)
  have hc : (x : X) ∈ center X := by
    change x.val ∈ (center X : Set X)
    rw [← ConjAct.fixedPoints_eq_center]
    exact fun g => congrArg M.subtype (hx g)
  have hne : (x : X) ≠ 1 := fun h => hnx (Subtype.ext h.symm)
  let m := orderOf (x : X) / 2
  have he : orderOf ((x : X) ^ m) = 2 := orderOf_pow_orderOf_div
    (hp.isOfFinOrder Nat.prime_two.ne_zero x.val).orderOf_pos.ne' (hp.dvd_orderOf hne)
  exact ⟨_,M.pow_mem x.property m,(center X).pow_mem hc m,orderOf_eq_prime_iff.mp he⟩

theorem extra_of_shift (f : X →* X) (hc : ∀ x, f x ∈ center X)
    (hk : ∀ x ∈ center X, f x = 1) (ht : ∀ x, f x ^ 2 = 1) :
    ∃ a : MulAut X, Extra X a ∧ ∀ x, a x = x * f x := by
  obtain ⟨a,ha,hax⟩ := PrimeReduction.shear f hc (fun x => hk _ (hc x)) ht
  refine ⟨a,⟨ha,fun z hz _ => by rw [hax,hk z hz,mul_one],?_⟩,hax⟩
  intro x
  show MulAut.conj x * a = a * MulAut.conj x
  apply MulEquiv.ext
  intro y
  have hh : f (MulAut.conj x y) = f y := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mem_center_iff.mp (hc y) (f x),
      mul_inv_cancel_right]
  rw [MulAut.mul_apply,MulAut.mul_apply,hax,hax,hh,map_mul]
  rw [MulAut.conj_apply x (f y),mem_center_iff.mp (hc y) x,mul_inv_cancel_right]

/- If every such shift is inner, it must preserve the normal subgroup M.
A character killing D is nonzero on M, so its central displacement lies in M. -/
theorem extra_inner [Finite X] (hp : IsPGroup 2 X)
    (hr : ∀ a : MulAut X, Extra X a → ∃ x, MulAut.conj x = a)
    (D M : Subgroup X) [M.Normal] (hd : D ≠ ⊤) (hZ : center X ≤ D)
    (hs : M ⊔ D = ⊤) (z : X) (hz : z ∈ center X) (hz2 : z ^ 2 = 1) : z ∈ M := by
  by_contra hn
  have hz1 : z ≠ 1 := by rintro rfl; exact hn M.one_mem
  have ho : orderOf z = 2 := orderOf_eq_prime_iff.mpr ⟨hz2,hz1⟩
  have hcard := (Nat.card_zpowers z).trans ho
  obtain ⟨L,hL,hle⟩ := (eq_top_or_exists_le_coatom D).resolve_left hd
  have : Group.IsNilpotent X := hp.isNilpotent
  have : L.Normal := NormalizerCondition.normal_of_coatom L Group.normalizerCondition_of_isNilpotent hL
  have : Nontrivial (X ⧸ L) := not_subsingleton_iff_nontrivial.mp
    (fun h => hL.1 (QuotientGroup.subgroup_eq_top_of_subsingleton L h))
  obtain ⟨u,hu⟩ := PrimeReduction.primeQuotient (hp.to_quotient L) hcard
  let v := u.comp (QuotientGroup.mk' L)
  let f := (zpowers z).subtype.comp v
  have fm (x : X) : f x ∈ zpowers z := (v x).property
  have fk (x : X) (hx : x ∈ D) : f x = 1 := by
    have hx' : QuotientGroup.mk' L x = 1 := (QuotientGroup.eq_one_iff x).mpr (hle hx)
    change (zpowers z).subtype (u (QuotientGroup.mk' L x)) = 1
    rw [hx',map_one,map_one]
  obtain ⟨a,ha,hax⟩ := extra_of_shift f (fun x => zpowers_le.mpr hz (fm x))
    (fun x hx => fk x (hZ hx)) (fun x => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (fm x)).trans ho.dvd))
  obtain ⟨b,rfl⟩ := hr a ha
  have hl : M ≤ f.ker := by
    intro x hx
    have hmem : f x ∈ M := by
      have h : MulAut.conj b x ∈ M := Subgroup.Normal.conj_mem inferInstance x hx b
      rw [hax] at h
      simpa only [inv_mul_cancel_left] using M.mul_mem (M.inv_mem hx) h
    change f x = 1
    by_contra hne
    have eq : v x = ⟨z,mem_zpowers _⟩ := ((Nat.card_eq_two_iff' (1 : zpowers z)).mp hcard).unique
      (fun h => hne (congrArg (zpowers z).subtype h)) (fun h => hz1 (congrArg (zpowers z).subtype h))
    apply hn
    have : f x = z := congrArg (zpowers z).subtype eq
    rwa [← this]
  have htop : ⊤ ≤ f.ker := hs ▸ sup_le hl (show D ≤ f.ker from fun x hx => fk x hx)
  obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective L)) ⟨z,mem_zpowers _⟩
  exact hz1 ((congrArg (zpowers z).subtype hx).symm.trans (show f x = 1 from htop (mem_top _)))

theorem innerBit [Finite X] (hp : IsPGroup 2 (MulAut X)) (hx : ¬ Abel X) :
    ∃ a : MulAut X, a ∈ center (MulAut X) ∧ a ^ 2 = 1 ∧ a ≠ 1 ∧ ∃ x, MulAut.conj x = a := by
  let I := (MulAut.conj : X →* MulAut X).range
  have : I.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ a
    refine ⟨a x, ?_⟩
    apply MulEquiv.ext
    intro y
    obtain ⟨w,rfl⟩ := a.surjective y
    change a x * a w * (a x)⁻¹ = a (x * a.symm (a w) * x⁻¹)
    rw [a.symm_apply_apply,map_mul,map_mul,map_inv]
  have : Nontrivial I := not_subsingleton_iff_nontrivial.mp fun h => by
    apply hx
    intro x y
    have he : MulAut.conj x = 1 := congrArg I.subtype
      (h.elim (⟨_,x,rfl⟩ : I) 1)
    exact mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from DFunLike.congr_fun he y)
  obtain ⟨a,ha,hc,ht,hn⟩ := centralBit hp I
  exact ⟨a,hc,ht,hn,ha⟩

theorem shearNontrivial [Finite K] [Finite X] [Nontrivial X]
    (he : Even (Nat.card (Abelianization K))) (hp : IsPGroup 2 X) :
    Nontrivial (Shear K X) := by
  obtain ⟨χ,hχ⟩ := character he
  have : Nontrivial (center X) := hp.center_nontrivial
  obtain ⟨n,hn,he'⟩ := (hp.to_subgroup (center X)).nontrivial_iff_card.mp inferInstance
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2
    (show 2 ∣ Nat.card (center X) by rw [he']; exact dvd_pow_self _ hn.ne')
  obtain ⟨hz2,hz1⟩ := orderOf_eq_prime_iff.mp hz
  obtain ⟨b,hb⟩ := bitHom χ z hz2
  obtain ⟨t,ht⟩ := exists_ne (1 : CTwo)
  obtain ⟨k,rfl⟩ := hχ t
  refine ⟨b,1,fun e => hz1 ?_⟩
  have hh := hb k
  rw [if_neg ht,e] at hh
  exact hh.symm

theorem strict [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X)) (hx : ¬ Abel X)
    (hny : ¬ Abel (Next K X)) :
    eaSize (Next K X) < eaSize (Next K (Next K X)) := by
  by_contra! h
  have hr := (growth (X := Next K X) he).2 h
  let B := (inr : MulAut X →* Next K X).range
  let M := (inl : Shear K X →* Next K X).range
  let Z := center (Next K X)
  have : M.Normal := by
    dsimp only [M]
    rw [range_inl_eq_ker_rightHom]
    infer_instance
  -- If B generates modulo the centre it is normal. Otherwise kill B and Z together.
  by_cases ht : B ⊔ Z = ⊤
  · have : B.Normal := normalizer_eq_top_iff.mp (eq_top_iff.mpr
      (ht ▸ (show B ⊔ Z ≤ normalizer B from sup_le le_normalizer (center_le_normalizer _))))
    have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun h => hx (fun _ _ => h.elim _ _)
    have : Nontrivial (Shear K X) := shearNontrivial he hp
    have : Nontrivial M := by
      obtain ⟨m,hm⟩ := exists_ne (1 : Shear K X)
      exact ⟨⟨inl m,m,rfl⟩,1,fun e => hm (congrArg (fun x : M => x.val.left) e)⟩
    obtain ⟨z,⟨m,hm⟩,hc,hz,hne⟩ := centralBit hy M
    have hzt : Z ≠ ⊤ := fun e => hny fun x y =>
      mem_center_iff.mp (show y ∈ Z by rw [e]; exact mem_top _) x
    obtain ⟨b,hb⟩ := extra_inner hy hr Z B hzt le_rfl ht z hc hz
    exact hne (SemidirectProduct.ext (by rw [← hb]; rfl) (by rw [← hm]; rfl))
  · have hs : M ⊔ (B ⊔ Z) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      exact inl_left_mul_inr_right x ▸ mul_mem_sup
        (show inl x.left ∈ M from ⟨_,rfl⟩) (show inr x.right ∈ B ⊔ Z from
          (show B ≤ B ⊔ Z from le_sup_left) (show inr x.right ∈ B from ⟨_,rfl⟩))
    obtain ⟨a,ha,ha2,ha1,x,rfl⟩ := innerBit (hy.of_injective inr inr_injective) hx
    have hc : (inr (MulAut.conj x) : Next K X) ∈ Z := by
      apply mem_center_iff.mpr
      intro w
      apply SemidirectProduct.ext
      · change w.left * action K X w.right 1 = 1 * action K X (MulAut.conj x) w.left
        rw [map_one,mul_one,one_mul,inner_trivial]
      · exact mem_center_iff.mp ha w.right
    obtain ⟨b,hb⟩ := extra_inner hy hr (B ⊔ Z) M ht le_sup_right hs _ hc
      (by rw [← map_pow,ha2,map_one])
    exact ha1 (congrArg SemidirectProduct.right hb).symm

theorem binary_card [Finite X] (hx : Binary X) : eaSize X = Nat.card X :=
  le_antisymm (Nat.card_le_card_of_injective _ (largest X).choose.subtype_injective)
    (ea_le (MonoidHom.id X) Function.injective_id hx)

theorem dualBit {A : Type} [CommGroup A] (hb : Binary A) (x : A) (hx : x ≠ 1) :
    ∃ f : A →* CTwo, f x ≠ 1 := by
  let _ : Module (ZMod 2) (Additive A) := AddCommGroup.zmodModule
    (fun a => congrArg Additive.ofMul (hb a.toMul))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
    (show Additive.ofMul x ≠ 0 from hx)
  exact ⟨f.toAddMonoidHom.toMultiplicativeRight,hf⟩

/- The automorphism 2-group fixes a nonidentity vector x. A functional
nonzero on x must be injective: a nonzero kernel vector gives a shift moving x. -/
theorem tiny [Finite X] (hp : IsPGroup 2 X) (ha : IsPGroup 2 (MulAut X))
    (hc : Abel X) (hb : Binary X) : Nat.card X ≤ 2 := by
  by_cases h : Nontrivial X
  · let _ : CommGroup X := { ‹Group X› with mul_comm := fun x y => hc x y }
    obtain ⟨n,hn,hn'⟩ := hp.nontrivial_iff_card.mp h
    have hd : 2 ∣ Nat.card X := hn'.symm ▸ dvd_pow_self _ hn.ne'
    obtain ⟨x,hx,hx1⟩ := ha.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      X hd (a := 1) (fun g => smul_one g)
    obtain ⟨χ,hχ⟩ := dualBit hb x (Ne.symm hx1)
    suffices hi : Function.Injective χ by
      exact (Nat.card_le_card_of_injective _ hi).trans_eq cardCTwo
    apply (injective_iff_map_eq_one χ).mpr
    intro z hz
    obtain ⟨f,hf⟩ := bitHom χ z (hb z)
    have hk (y : X) : f (f y) = 1 := by
      rw [hf y]
      split
      · exact map_one _
      · rw [hf,if_pos hz]
    obtain ⟨a,_,hax⟩ := PrimeReduction.shear f (fun y => mem_center_iff.mpr fun _ => hc _ _) hk (fun _ => hb _)
    have h' : a x = x := hx a
    rw [hax,hf,if_neg hχ,mul_eq_left] at h'
    exact h'
  have := not_nontrivial_iff_subsingleton.mp h
  simp

theorem abel_tiny [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X))
    (hr : eaSize (Next K X) ≤ eaSize X) (hx : Abel X) :
    Binary X ∧ Nat.card X ≤ 2 := by
  let a : MulAut X :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => (mul_inv_rev x y).trans (hx _ _) }
  have hi (x : X) : MulAut.conj x = 1 := by
    apply MulEquiv.ext
    intro y
    exact mul_inv_eq_iff_eq_mul.mpr (hx x y)
  have ha : Extra X a := by
    refine ⟨by rw [sq]; exact MulEquiv.ext inv_inv,?_,?_⟩
    · intro z _ hz
      exact inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
    · intro x
      rw [hi]
      exact Commute.one_left _
  obtain ⟨x,heq⟩ := (growth he).2 hr a ha
  have hb : Binary X := by
    intro y
    rw [sq,mul_eq_one_iff_inv_eq]
    exact DFunLike.congr_fun (heq.symm.trans (hi x)) y
  exact ⟨hb,tiny hp (hy.of_injective inr inr_injective) hx hb⟩

theorem small_aut [Finite X] (hx : Nat.card X ≤ 2) (a : MulAut X) : a = 1 := by
  apply MulEquiv.ext
  intro x
  by_cases he : x = 1
  · rw [he,map_one,MulAut.one_apply]
  have : Nontrivial X := ⟨x,1,he⟩
  have heq : Nat.card X = 2 := le_antisymm hx (Finite.one_lt_card (α := X))
  exact ((Nat.card_eq_two_iff' (1 : X)).mp heq).unique (a.map_ne_one_iff.mpr he) he

theorem binary_fixed [Finite K] [Finite X] (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X))
    (hz : IsPGroup 2 (Next K (Next K X)))
    (hxy : eaSize (Next K X) = eaSize X)
    (hyz : eaSize (Next K (Next K X)) ≤ eaSize (Next K X)) :
    Nonempty (Next K X ≃* X) := by
  have hY : Abel (Next K X) := by
    by_contra hh
    have hx : ¬ Abel X := by
      intro hc
      have ht := (abel_tiny he hp hy hxy.le hc).2
      apply hh
      intro a b
      apply SemidirectProduct.ext
      · simp only [mul_left,small_aut ht a.right,small_aut ht b.right,map_one,MulAut.one_apply]
        exact mul_comm _ _
      · rw [mul_right,mul_right,small_aut ht a.right,one_mul,mul_one]
    exact (not_lt_of_ge hyz) (strict he hp hy hx hh)
  obtain ⟨hby,hty⟩ := abel_tiny he hy hz hyz hY
  have hx : Abel X := by
    by_contra hn
    have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun h => hn fun _ _ => h.elim _ _
    have : Nontrivial (Shear K X) := shearNontrivial he hp
    obtain ⟨a,_,_,ha,_⟩ := innerBit (hy.of_injective inr inr_injective) hn
    have : Nontrivial (MulAut X) := ⟨a,1,ha⟩
    have : Finite (Shear K X) := Finite.of_injective
      (inl : Shear K X → Next K X) inl_injective
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod] at hty
    have h4 : 2 * 2 ≤ Nat.card (Shear K X) * Nat.card (MulAut X) :=
      Nat.mul_le_mul Finite.one_lt_card Finite.one_lt_card
    exact (by decide : ¬ 2 * 2 ≤ 2) (h4.trans hty)
  obtain ⟨hbx,htx⟩ := abel_tiny he hp hy hxy.le hx
  rw [binary_card hby,binary_card hbx] at hxy
  by_cases h : Nat.card X = 2
  · exact ⟨mulEquivOfPrimeCardEq (hxy.trans h) h⟩
  have h1 : Nat.card X = 1 := by have := Nat.card_pos (α := X); omega
  have := (Nat.card_eq_one_iff_unique.mp h1).1
  have := (Nat.card_eq_one_iff_unique.mp (hxy.trans h1)).1
  let _ : Unique X := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  let _ : Unique (Next K X) := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  exact ⟨MulEquiv.ofUnique⟩

theorem splitNil [Finite N] (hn : Group.IsNilpotent N) :
    ∃ (P T : Type) (_ : Group P) (_ : Group T), Finite P ∧ Finite T ∧
      IsPGroup 2 P ∧ Odd (Nat.card T) ∧ Nonempty (N ≃* P × T) := by
  classical
  by_cases hd : 2 ∣ Nat.card N
  · let i : PrimeReduction.Pr N := ⟨2,Nat.prime_two.mem_primeFactors' hd⟩
    let T := (j : {j : PrimeReduction.Pr N // j ≠ i}) → ↥(PrimeReduction.Syl N j.val)
    obtain ⟨e⟩ := PrimeReduction.sylPi N
    let a : ((j : PrimeReduction.Pr N) → ↥(PrimeReduction.Syl N j)) ≃* ↥(PrimeReduction.Syl N i) × T :=
      { toEquiv := Equiv.piSplitAt i (fun j => ↥(PrimeReduction.Syl N j))
        map_mul' := fun _ _ => rfl }
    let b := e.symm.trans a
    refine ⟨PrimeReduction.Syl N i,T,inferInstance,inferInstance,inferInstance,inferInstance,
      (default : Sylow 2 N).isPGroup',?_,⟨b⟩⟩
    have hc := Nat.card_congr b.toEquiv
    rw [Nat.card_prod] at hc
    have hi : Nat.card T = (PrimeReduction.Syl N i).index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hc.symm.trans (PrimeReduction.Syl N i).card_mul_index.symm)
    rw [hi,← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact (default : Sylow 2 N).not_dvd_index
  exact ⟨PUnit,N,inferInstance,inferInstance,inferInstance,inferInstance,
    IsPGroup.of_subsingleton _ _,Nat.not_even_iff_odd.mp (mt Even.two_dvd hd),
    ⟨(MulEquiv.uniqueProd : PUnit × N ≃* N).symm⟩⟩

theorem off (e : X × Y ≃* P × T) (hc : (Nat.card X).Coprime (Nat.card T)) (x : X) :
    (e (x,1)).2 = 1 := by
  let f := (MonoidHom.snd P T).comp (e.toMonoidHom.comp (MonoidHom.inl X Y))
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard _))

theorem separate (e : X × Y ≃* P × T) (h : (Nat.card X).Coprime (Nat.card T))
    (k : (Nat.card P).Coprime (Nat.card Y)) :
    ∃ a : X ≃* P, ∀ x, e (x,1) = (a x,1) := by
  refine ⟨{ toFun := fun x => (e (x,1)).1
            invFun := fun y => (e.symm (y,1)).1
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ },fun x => Prod.ext rfl (off e h x)⟩
  · intro x
    have he : e (x,1) = ((e (x,1)).1,1) := Prod.ext rfl (off e h x)
    exact congrArg Prod.fst ((congrArg e.symm he.symm).trans (e.symm_apply_apply _))
  · intro y
    have he : e.symm (y,1) = ((e.symm (y,1)).1,1) := Prod.ext rfl (off e.symm k y)
    exact congrArg Prod.fst ((congrArg e he.symm).trans (e.apply_symm_apply _))
  · intro x y
    simpa using congrArg Prod.fst (map_mul e (x,1) (y,1))

theorem splitEquiv (e : X × Y ≃* P × T) (h : (Nat.card X).Coprime (Nat.card T))
    (k : (Nat.card P).Coprime (Nat.card Y)) :
    ∃ (a : X ≃* P) (b : Y ≃* T), e = MulEquiv.prodCongr a b := by
  obtain ⟨a,ha⟩ := separate e h k
  obtain ⟨b,hb⟩ := separate ((MulEquiv.prodComm.trans e).trans MulEquiv.prodComm) k.symm h.symm
  refine ⟨a,b,MulEquiv.ext ?_⟩
  rintro ⟨x,y⟩
  have hby : e (1,y) = (1,b y) := congrArg Prod.swap (hb y)
  have he : (x,y) = ((x,1) : X × Y) * (1,y) := by simp
  change e (x,y) = (a x,b y)
  rw [he,map_mul,ha,hby]
  simp

def joint (u : Shear K X) (v : Shear K Y) : Shear K (X × Y) where
  toFun k := ⟨(u k,v k),by
    rw [Subgroup.center_prod]
    exact ⟨(u k).property,(v k).property⟩⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := by intro a b; apply Subtype.ext; simp

theorem splitNext (K : Type) [Group K] (h : (Nat.card X).Coprime (Nat.card Y)) :
    Nonempty (Next K (X × Y) ≃* Next K X × Next K Y) := by
  let f : Next K X × Next K Y →* Next K (X × Y) :=
    { toFun := fun w => ⟨joint w.1.left w.2.left,MulEquiv.prodCongr w.1.right w.2.right⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(MulEquiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · apply (injective_iff_map_eq_one f).mpr
    rintro ⟨⟨u,a⟩,⟨v,b⟩⟩ he
    have ht : joint u v = 1 := congrArg SemidirectProduct.left he
    have hs : (MulEquiv.prodCongr a b : MulAut (X × Y)) = 1 :=
      congrArg SemidirectProduct.right he
    apply Prod.ext
    · apply SemidirectProduct.ext
      · exact MonoidHom.ext fun k => Subtype.ext
          (congrArg (fun z : center (X × Y) => z.val.1) (DFunLike.congr_fun ht k))
      · exact MulEquiv.ext fun x => congrArg Prod.fst (DFunLike.congr_fun hs (x,1))
    · apply SemidirectProduct.ext
      · exact MonoidHom.ext fun k => Subtype.ext
          (congrArg (fun z : center (X × Y) => z.val.2) (DFunLike.congr_fun ht k))
      · exact MulEquiv.ext fun y => congrArg Prod.snd (DFunLike.congr_fun hs (1,y))
  · rintro ⟨m,g⟩
    obtain ⟨a,b,rfl⟩ := splitEquiv g h h
    let p := (center (X × Y)).subtype.comp m
    have hm (k : K) : p k ∈ (center X).prod (center Y) := by
      rw [← Subgroup.center_prod]
      exact (m k).property
    let u := ((MonoidHom.fst X Y).comp p).codRestrict (center X) (fun k => (hm k).1)
    let v := ((MonoidHom.snd X Y).comp p).codRestrict (center Y) (fun k => (hm k).2)
    exact ⟨(⟨u,a⟩,⟨v,b⟩),rfl⟩

theorem odd_square (ho : Odd (Nat.card X)) (x : X) (h : x ^ 2 = 1) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ho.coprime_two_right
    (orderOf_dvd_natCard _) (orderOf_dvd_of_pow_eq_one h))

theorem pair_ea [Finite X] [Finite Y] (ho : Odd (Nat.card Y)) :
    eaSize (X × Y) = eaSize X := by
  refine le_antisymm ?_ (ea_mono (MonoidHom.inl X Y) (fun _ _ e => congrArg Prod.fst e))
  let E := (largest (X × Y)).choose
  have hb : Binary E := (largest (X × Y)).choose_spec.1
  apply ea_le ((MonoidHom.fst X Y).comp E.subtype) _ hb
  intro x y h
  have he (w : E) : w.val.2 = 1 := odd_square ho _ (congrArg (fun z : E => z.val.2) (hb w))
  exact Subtype.ext (Prod.ext h ((he x).trans (he y).symm))

theorem odd_of_ea [Finite X] [Finite Y] (h : eaSize (X × Y) ≤ eaSize X) :
    Odd (Nat.card Y) := by
  by_contra hn
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 (Nat.not_odd_iff_even.mp hn).two_dvd
  let E := (largest X).choose
  let f := (MonoidHom.inl X Y).comp E.subtype
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
  have hb : Binary E := (largest X).choose_spec.1
  have ht : ((1,y) : X × Y) ^ 2 = 1 := Prod.ext (one_pow _) (orderOf_eq_prime_iff.mp hy).1
  obtain ⟨x,hx⟩ := ea_rigid f hi hb h (1,y) ht (fun x => by
    show (x.val,(1 : Y)) * (1,y) = (1,y) * (x.val,1)
    simp)
  exact (orderOf_eq_prime_iff.mp hy).2 (congrArg Prod.snd hx).symm

theorem eaBound [Finite K] [Finite N] [Finite X] {d : ℕ} (hk : IsCompleteGroup K)
    (he : Even (Nat.card (Abelianization K))) (hn : Group.IsNilpotent N)
    (hx : Group.IsNilpotent X) (hc : Loop (K × N) d) (i : ℕ)
    (e : Level (K × N) i ≃* K × X) : eaSize N ≤ eaSize X := by
  induction i generalizing N with
  | zero =>
    obtain ⟨a⟩ := cancel hk hx (show K × N ≃* K × X from e)
    exact (ea_congr a).le
  | succ i ih =>
    obtain ⟨a⟩ := formula hk hn
    obtain ⟨hl,hy⟩ := step_nil hk hn hc a
    obtain ⟨s⟩ := shift a i
    exact (growth he).1.trans (ih hy hl (s.symm.trans e))

omit [Group T] in
theorem evenOddCop [Finite P] (hp : IsPGroup 2 P) (ho : Odd (Nat.card T)) :
    (Nat.card P).Coprime (Nat.card T) := by
  obtain ⟨n,hn⟩ := hp.exists_card_eq
  rw [hn]
  exact ho.coprime_two_left.pow_left _

theorem nextTwo [Finite K] [Finite P] (hp : IsPGroup 2 P)
    (hy : Group.IsNilpotent (Next K P)) : IsPGroup 2 (Next K P) := by
  have : Group.IsNilpotent (MulAut P) :=
    Group.nilpotent_of_surjective (rightHom : Next K P →* MulAut P) rightHom_surjective
  have : Finite (Shear K P) := Finite.of_injective
    (inl : Shear K P → Next K P) inl_injective
  have hm : IsPGroup 2 (Shear K P) := by
    obtain ⟨n,hn⟩ := hp.exists_card_eq
    intro m
    refine ⟨n,MonoidHom.ext fun k => ?_⟩
    rw [MonoidHom.pow_apply,← hn]
    apply Subtype.ext
    exact pow_card_eq_one'
  obtain ⟨m,hm'⟩ := hm.exists_card_eq
  obtain ⟨n,hn'⟩ := (primaryTwo hp).exists_card_eq
  apply IsPGroup.of_card (n := m+n)
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,hm',hn',pow_add]

/- Apply the weak bound along the return path. Any involution from the odd
factor's successor would add a direction beyond the starting maximum. -/
theorem pairStep [Finite K] [Finite P] [Finite T] {d : ℕ} (hk : IsCompleteGroup K)
    (he : Even (Nat.card (Abelianization K))) (hp : IsPGroup 2 P) (ho : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (hc : Loop (K × (P × T)) d) :
    Nonempty (MulAut (K × (P × T)) ≃* K × (Next K P × Next K T)) ∧
    Group.IsNilpotent (Next K P × Next K T) ∧ Loop (K × (Next K P × Next K T)) d ∧
    IsPGroup 2 (Next K P) ∧ Odd (Nat.card (Next K T)) ∧ eaSize (Next K P) = eaSize P := by
  obtain ⟨e⟩ := formula hk hn
  obtain ⟨a⟩ := splitNext K (evenOddCop hp ho)
  let b := e.trans (MulEquiv.prodCongr (MulEquiv.refl K) a)
  obtain ⟨hl,hy⟩ := step_nil hk hn hc b
  have hp' : Group.IsNilpotent (Next K P) := Group.nilpotent_of_surjective
    (MonoidHom.fst (Next K P) (Next K T)) (fun x => ⟨(x,1),rfl⟩)
  obtain ⟨r⟩ := (loop_step hc b).2
  have h := eaBound hk he hy hn hl d r
  rw [pair_ea ho] at h
  have ho' := odd_of_ea (h.trans (growth (X := P) he).1)
  rw [pair_ea ho'] at h
  exact ⟨⟨b⟩,hy,hl,nextTwo hp hp',ho',le_antisymm h (growth he).1⟩

theorem oddOrdinary (ho : Odd (Nat.card (Next K T)))
    (ho' : Odd (Nat.card (Next K (Next K T)))) :
    Nonempty (Next K T ≃* MulAut T) := by
  have h2 : flipShear K T ^ 2 = 1 := by
    rw [sq]
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (inv_inv x.left) rfl
  have ha : flipShear K T = 1 := inr_injective (φ := action K (Next K T))
    ((odd_square ho' (inr (flipShear K T)) (by rw [← map_pow,h2,map_one])).trans (map_one inr).symm)
  have hu (u : Shear K T) : u = 1 := by
    have he : (inl u : Next K T)⁻¹ = inl u := by
      rw [← map_inv]
      exact DFunLike.congr_fun ha (inl u)
    have h : (inl u : Next K T) ^ 2 = 1 := by rw [sq,mul_eq_one_iff_inv_eq]; exact he
    exact congrArg SemidirectProduct.left (odd_square ho _ h)
  refine ⟨MulEquiv.ofBijective rightHom ⟨?_,rightHom_surjective⟩⟩
  intro a b h
  exact SemidirectProduct.ext ((hu a.left).trans (hu b.left).symm) h

theorem oddStep [Finite K] [Finite P] [Finite T] {d : ℕ} (hk : IsCompleteGroup K)
    (he : Even (Nat.card (Abelianization K))) (hp : IsPGroup 2 P) (ho : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (hc : Loop (K × (P × T)) d) :
    Nonempty (MulAut (K × (P × T)) ≃* K × (P × MulAut T)) ∧ Odd (Nat.card (MulAut T)) := by
  obtain ⟨⟨a⟩,h₁,l₁,p₁,o₁,r₁⟩ := pairStep hk he hp ho hn hc
  obtain ⟨_,_,_,p₂,o₂,r₂⟩ := pairStep hk he p₁ o₁ h₁ l₁
  obtain ⟨b⟩ := binary_fixed he hp p₁ p₂ r₁ r₂.le
  obtain ⟨t⟩ := oddOrdinary o₁ o₂
  exact ⟨⟨a.trans (MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr b t))⟩,
    (Nat.card_congr t.toEquiv) ▸ o₁⟩

theorem oddLevels [Finite K] [Finite P] [Finite T] {d : ℕ} (hk : IsCompleteGroup K)
    (he : Even (Nat.card (Abelianization K))) (hp : IsPGroup 2 P) (ho : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (hc : Loop (K × (P × T)) d) (i : ℕ) :
    Nonempty (Level (K × (P × T)) i ≃* K × (P × Level T i)) ∧ Odd (Nat.card (Level T i)) := by
  induction i generalizing T with
  | zero => exact ⟨⟨MulEquiv.refl _⟩,ho⟩
  | succ i ih =>
    obtain ⟨⟨e⟩,ho'⟩ := oddStep hk he hp ho hn hc
    obtain ⟨hl,h₁⟩ := step_nil hk hn hc e
    obtain ⟨⟨r⟩,hr⟩ := ih ho' h₁ hl
    obtain ⟨s⟩ := shift e i
    obtain ⟨t⟩ := shift (MulEquiv.refl (MulAut T)) i
    refine ⟨⟨(s.trans r).trans
      (MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr (MulEquiv.refl P) t.symm))⟩,?_⟩
    rw [Nat.card_congr t.toEquiv]
    exact hr

theorem oddCycle [Finite K] [Finite P] [Finite T] (hk : IsCompleteGroup K)
    (he : Even (Nat.card (Abelianization K))) (hp : IsPGroup 2 P) (ho : Odd (Nat.card T))
    (hn : Group.IsNilpotent (P × T)) (e : G ≃* K × (P × T)) (hc : OnCycle G) :
    OnCycle T := by
  obtain ⟨_,hem,d,hd,⟨r⟩⟩ := hc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨s⟩ := level_congr e (d+1)
    have hl : Loop (K × (P × T)) d := ⟨s.symm.trans (r.trans e)⟩
    obtain ⟨⟨a⟩,_⟩ := oddStep hk he hp ho hn hl
    obtain ⟨⟨b⟩,ho'⟩ := oddLevels hk he hp ho hn hl (d+1)
    have : Finite (Level T (d+1)) := level_finite _
    obtain ⟨f⟩ := cancel hk hn (b.symm.trans hl.some)
    obtain ⟨_,t,_⟩ := splitEquiv f (evenOddCop hp ho) (evenOddCop hp ho')
    refine ⟨inferInstance,⟨fun g => hem.false ?_⟩,d+1,hd,⟨t⟩⟩
    exact ((MulAut.congr e).trans a).trans ((MulEquiv.prodCongr (MulEquiv.refl K)
      (MulEquiv.prodCongr (MulEquiv.refl P) g)).trans e.symm)


end Direct

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G)
    (hd : DirectShape G K N) (heven : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H := by
  obtain ⟨⟨e⟩, hk, hn⟩ := hd
  have : Finite G := hG.1
  have : Finite (K × N) := Finite.of_equiv G e.toEquiv
  have : Finite K := Finite.of_injective (fun k : K => (k, (1 : N))) (by simp [Function.Injective])
  have : Finite N := Finite.of_injective (fun n : N => ((1 : K), n)) (by simp [Function.Injective])
  obtain ⟨P,T,_,_,_,_,hp,ho,⟨a⟩⟩ := Direct.splitNil hn
  have hpt := Group.nilpotent_of_mulEquiv a
  have ht : Group.IsNilpotent T := Group.nilpotent_of_surjective (MonoidHom.snd P T)
    (fun x => ⟨(1,x),rfl⟩)
  have hc := Direct.oddCycle hk heven hp ho hpt
    (e.trans (MulEquiv.prodCongr (MulEquiv.refl K) a)) hG
  exact Direct.PrimeReduction.odd_case ho ht hc

/-! ## Nondirect case (nexus r24, NdA): `nondirect_false` -/

namespace NdA
open Subgroup
open scoped commutatorElement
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

theorem pull_conj {X : Type} [Group X] (d : ℕ) (x : X)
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


section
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

end

theorem around (P : ∀ X : Type, [Group X] → Prop)
    (step : ∀ (X : Type) [Group X], OnCycle X → P X → P (MulAut X))
    (hc : OnCycle G) (h : P (MulAut G)) :
    ∃ (X : Type) (_ : Group X), OnCycle X ∧ P X ∧ Nonempty (X ≃* G) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hc.2.2
  refine ⟨Level G n, inferInstance, levelCycle hc n, ?_, ⟨e⟩⟩
  suffices ∀ i, 1 ≤ i → P (Level G i) from this n (by omega)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro _
    cases i with
    | zero => exact h
    | succ i => exact step _ (levelCycle hc (i+1)) (ih (by omega))

section
variable (X : Type) [Group X] [Finite X]

theorem upperExists : ∃ n, ∀ i, Subgroup.upperCentralSeries X i ≤ Subgroup.upperCentralSeries X n := by
  obtain ⟨_, ⟨n,rfl⟩, hm⟩ := (Set.toFinite (Set.range (Subgroup.upperCentralSeries X))).exists_maximal
    (Set.range_nonempty _)
  refine ⟨n, fun i => ?_⟩
  rcases le_total i n with h|h
  · exact Subgroup.upperCentralSeries_mono X h
  · exact hm (Set.mem_range_self i) (Subgroup.upperCentralSeries_mono X h)

theorem lowerExists : ∃ n, ∀ i, (⊤ : Subgroup X).lowerCentralSeries n ≤
    (⊤ : Subgroup X).lowerCentralSeries i := by
  obtain ⟨_, ⟨n,rfl⟩, hm⟩ := (Set.toFinite (Set.range (⊤ : Subgroup X).lowerCentralSeries)).exists_minimal
    (Set.range_nonempty _)
  refine ⟨n, fun i => ?_⟩
  rcases le_total n i with h|h
  · exact hm (Set.mem_range_self i) (Subgroup.lowerCentralSeries_antitone _ h)
  · exact Subgroup.lowerCentralSeries_antitone _ h

noncomputable abbrev hyper := Subgroup.upperCentralSeries X (upperExists X).choose
noncomputable abbrev res := (⊤ : Subgroup X).lowerCentralSeries (lowerExists X).choose
abbrev Core := X ⧸ hyper X
noncomputable abbrev quo := QuotientGroup.mk' (hyper X)
end

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

section
variable [Finite G]

theorem quo_one {x : G} : quo G x = 1 ↔ x ∈ hyper G := QuotientGroup.eq_one_iff _

theorem quo_onto : Function.Surjective (quo G) := QuotientGroup.mk'_surjective _

theorem hyper_image [Finite H] (e : G ≃* H) {x : G} (hx : x ∈ hyper G) : e x ∈ hyper H :=
  (upperExists H).choose_spec _ (Subgroup.upperCentralSeries.map
    (f := e.toMonoidHom) e.surjective _ (mem_map_of_mem _ hx))

theorem core_bound [Finite H] (f : G →* Core H) (hk : f.ker ≤ hyper G) :
    Nat.card (Core G) ≤ Nat.card (Core H) := by
  have a := index_antitone hk
  rw [index_ker] at a
  exact a.trans (Nat.card_le_card_of_injective _ (f.range.subtype_injective))

theorem core_iso_le [Finite H] (e : G ≃* H) : Nat.card (Core G) ≤ Nat.card (Core H) := by
  apply core_bound ((quo H).comp e.toMonoidHom)
  intro x hx
  simpa using hyper_image e.symm (quo_one.mp (show quo H (e x) = 1 from hx))

theorem conjKer : ((quo (MulAut G)).comp MulAut.conj).ker ≤ hyper G := by
  intro x hx
  exact (upperExists G).choose_spec _ (pull_conj _ x (quo_one.mp hx))

theorem coreStep (hc : OnCycle G) :
    ∃ e : Core G ≃* Core (MulAut G), ∀ x, e (quo G x) = quo (MulAut G) (MulAut.conj x) := by
  let f := (quo (MulAut G)).comp (MulAut.conj : G →* MulAut G)
  have hle : Nat.card (Core (MulAut G)) ≤ Nat.card (Core G) := by
    obtain ⟨X,_,hX,h,⟨e⟩⟩ := around
      (fun Y _ => ∀ [Finite Y], Nat.card (Core (MulAut G)) ≤ Nat.card (Core Y))
      (by
        intro Y _ hy ih _
        have := hy.1
        exact ih.trans (core_bound _ conjKer)) hc le_rfl
    have := hX.1
    exact h.trans (core_iso_le e)
  have he : hyper G = f.ker := by
    refine (eq_of_le_of_not_lt (show f.ker ≤ hyper G from conjKer) ?_).symm
    intro h
    have a := index_strictAnti h
    rw [index_ker] at a
    exact a.not_ge ((Nat.card_le_card_of_injective _ f.range.subtype_injective).trans hle)
  let g := QuotientGroup.lift (hyper G) f he.le
  have hb := (Nat.bijective_iff_injective_and_card g).mpr
    ⟨(QuotientGroup.injective_lift_iff _ _ _).mpr he, le_antisymm (core_bound _ conjKer) hle⟩
  exact ⟨MulEquiv.ofBijective g hb,fun _ => rfl⟩

omit [Finite G] in
theorem conjugates (a : MulAut G) (x : G) :
    a * MulAut.conj x * a⁻¹ = MulAut.conj (a x) := by
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem coreProjection (hc : OnCycle G) : ∃ f : MulAut G →* Core G,
    Function.Surjective f ∧ (∀ x, f (MulAut.conj x) = quo G x) ∧
    (∀ a, f a = 1 ↔ a ∈ hyper (MulAut G)) ∧
    (∀ a x, quo G (a x) = MulAut.conj (f a) (quo G x)) := by
  obtain ⟨e,he⟩ := coreStep hc
  let f := e.symm.toMonoidHom.comp (quo (MulAut G))
  have c (x) : f (MulAut.conj x) = quo G x := by
    change e.symm _ = _
    rw [← he, e.symm_apply_apply]
  refine ⟨f,e.symm.surjective.comp quo_onto,c,?_,?_⟩
  · intro a
    change e.symm _ = 1 ↔ _
    rw [← map_one e.symm, e.symm.injective.eq_iff, quo_one]
  intro a x
  rw [← c, ← conjugates, map_mul, map_mul, map_inv, c, MulAut.conj_apply]

theorem resMap [Finite H] (f : G →* H) (hf : Function.Surjective f) :
    (res G).map f = res H := by
  have m (n) : ((⊤ : Subgroup G).lowerCentralSeries n).map f =
      (⊤ : Subgroup H).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries, map_top_of_surjective _ hf]
  apply le_antisymm
  · exact (map_mono ((lowerExists G).choose_spec _)).trans_eq (m (lowerExists H).choose)
  · unfold res
    rw [m]
    exact (lowerExists H).choose_spec _

theorem resStep (hc : OnCycle G) :
    res (MulAut G) ≤ (res G).map MulAut.conj := by
  obtain ⟨f,hf,c,k,_⟩ := coreProjection hc
  let B := (res G).map MulAut.conj
  have : B.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ a
    rw [conjugates]
    exact mem_map_of_mem _ ((characteristic_iff_le_comap.mp
      (inferInstance : (res G).Characteristic)) a hx)
  let b := QuotientGroup.mk' B
  have base : (res (MulAut G)).map b ≤ Subgroup.upperCentralSeries _ (upperExists (MulAut G)).choose := by
    rintro _ ⟨a,ha,rfl⟩
    have h : f a ∈ (res G).map (quo G) := by
      rw [resMap _ quo_onto, ← resMap f hf]
      exact mem_map_of_mem _ ha
    obtain ⟨x,hx,hxa⟩ := h
    have hz : a / MulAut.conj x ∈ hyper (MulAut G) :=
      (k _).mp (by rw [map_div, c, hxa, div_self'])
    have ht := Subgroup.upperCentralSeries.map (f := b) (QuotientGroup.mk'_surjective B) _
      (mem_map_of_mem _ hz)
    have hb : b (MulAut.conj x) = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem _ hx)
    rwa [map_div, hb, div_one] at ht
  have drop (n : ℕ) (h : (res (MulAut G)).map b ≤ Subgroup.upperCentralSeries _ n) :
      (res (MulAut G)).map b ≤ ⊥ := by
    induction n with
    | zero => exact h
    | succ n ih =>
      apply ih
      have hs : res (MulAut G) ≤ ⁅res (MulAut G), ⊤⁆ :=
        (lowerExists (MulAut G)).choose_spec ((lowerExists (MulAut G)).choose + 1)
      refine (map_mono (f := b) hs).trans ?_
      rw [Subgroup.map_commutator]
      exact (commutator_mono h le_top).trans (Subgroup.commutator_upperCentralSeries_top_le _ _)
  intro a ha
  exact (QuotientGroup.eq_one_iff _).mp (mem_bot.mp (drop _ base (mem_map_of_mem _ ha)))

theorem resOnto (hc : OnCycle G) :
    ∃ f : res G → res (MulAut G), Function.Surjective f ∧ ∀ x, (f x).val = MulAut.conj x.val := by
  have hs : (res G).map MulAut.conj ≤ res (MulAut G) := by
    refine (map_mono ((lowerExists G).choose_spec (lowerExists (MulAut G)).choose)).trans ?_
    rw [Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono _ le_top
  refine ⟨fun x => ⟨_,hs (mem_map_of_mem _ x.property)⟩,?_,fun _ => rfl⟩
  intro a
  obtain ⟨x,hx,hxa⟩ := resStep hc a.property
  exact ⟨⟨x,hx⟩,Subtype.ext hxa⟩

theorem separate (hc : OnCycle G) : ∀ x ∈ hyper G, x ∈ res G → x = 1 := by
  obtain ⟨f,hf,fc⟩ := resOnto hc
  have hle : Nat.card (res G) ≤ Nat.card (res (MulAut G)) := by
    obtain ⟨X,_,hX,h,⟨e⟩⟩ := around
      (fun Y _ => ∀ [Finite Y], Nat.card (res Y) ≤ Nat.card (res (MulAut G)))
      (by
        intro Y _ hy ih _
        have := hy.1
        obtain ⟨g,hg,_⟩ := resOnto hy
        exact (Nat.card_le_card_of_surjective _ hg).trans ih) hc le_rfl
    have := hX.1
    rw [← resMap e.toMonoidHom e.surjective,card_map_of_injective e.injective]
    exact h
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hf,le_antisymm hle (Nat.card_le_card_of_surjective _ hf)⟩).1
  suffices ∀ n, ∀ x ∈ Subgroup.upperCentralSeries G n, x ∈ res G → x = 1 from
    this (upperExists G).choose
  intro n
  induction n with
  | zero => exact fun _ hx _ => mem_bot.mp hx
  | succ n ih =>
    intro x hx hxr
    have h : f ⟨x,hxr⟩ = f 1 := by
      apply Subtype.ext
      rw [fc,fc]
      change MulAut.conj x = MulAut.conj (1 : G)
      rw [map_one]
      apply MulEquiv.ext
      intro y
      rw [conj_eq_commutatorElement_mul, ih _ (hx y) (commutator_le_left (res G) ⊤
        (commutator_mem_commutator hxr (mem_top y))), one_mul, MulAut.one_apply]
    exact congrArg Subtype.val (hi h)

theorem coreFree : center (Core G) = ⊥ := by
  apply eq_bot_iff.mpr
  intro k hk
  obtain ⟨x,rfl⟩ := quo_onto k
  apply mem_bot.mpr
  apply quo_one.mpr
  apply (upperExists G).choose_spec ((upperExists G).choose + 1)
  intro y
  apply quo_one.mp
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp hk _).symm

theorem conj_inj : Function.Injective (MulAut.conj : Core G →* MulAut (Core G)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have h : x ∈ center (Core G) := by
    rw [← Subgroup.upperCentralSeries_one]
    exact pull_conj 0 x (mem_bot.mpr hx)
  rwa [coreFree,mem_bot] at h

theorem hyperNil : Group.IsNilpotent (hyper G) := by
  refine ⟨⟨(upperExists G).choose,eq_top_iff.mpr ?_⟩⟩
  have sub (n : ℕ) (x : hyper G) (h : x.val ∈ Subgroup.upperCentralSeries G n) :
      x ∈ Subgroup.upperCentralSeries (hyper G) n := by
    induction n generalizing x with
    | zero => exact Subtype.ext (mem_bot.mp h)
    | succ n ih =>
      intro y
      exact ih _ (h y.val)
  exact fun x _ => sub _ x x.property

theorem centralPrime (p : ℕ) [hp : Fact p.Prime] (hd : p ∣ Nat.card (hyper G)) :
    ∃ z ∈ center G, z ^ p = 1 ∧ z ≠ 1 := by
  have := hyperNil (G := G)
  let S : Sylow p (hyper G) := default
  have hchar := S.characteristic_of_normal (by infer_instance)
  have hclose (x : hyper G) (hx : x ∈ S) (y : G) :
      ∃ w : hyper G, w ∈ S ∧ w.val = ⁅x.val,y⁆ := by
    have hy : MulAut.conjNormal y x ∈ S :=
      characteristic_iff_le_comap.mp hchar (MulAut.conjNormal y) hx
    exact ⟨_,S.toSubgroup.mul_mem hx (S.toSubgroup.inv_mem hy),
      by simp [MulAut.conjNormal_apply,commutatorElement_def,mul_assoc]⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (S.dvd_card_of_dvd_card hd)
  have exists_c : ∃ w : hyper G, w ∈ S ∧ w.val ∈ center G ∧ w.val ≠ 1 := by
    by_contra hn
    have trivial (n : ℕ) (w : hyper G) (hw : w ∈ S)
        (h : w.val ∈ Subgroup.upperCentralSeries G n) : w.val = 1 := by
      induction n generalizing w with
      | zero => exact mem_bot.mp h
      | succ n ih =>
        by_contra hne
        apply hn
        refine ⟨w,hw,?_,hne⟩
        rw [← Subgroup.upperCentralSeries_one]
        intro y
        obtain ⟨u,hu,he⟩ := hclose w hw y
        rw [← he]
        exact ih u hu (he.symm ▸ h y)
    exact (orderOf_eq_prime_iff.mp hx).2 (Subtype.ext (Subtype.ext
      (trivial _ x.val x.property x.val.property)))
  obtain ⟨w,hw,hc,hn⟩ := exists_c
  have hd' : p ∣ orderOf w.val := by
    let z : S := ⟨w,hw⟩
    have hz : z ≠ 1 := fun h => hn (congrArg (fun a : S => a.val.val) h)
    rw [Subgroup.orderOf_coe, ← Subgroup.orderOf_mk w hw]
    exact S.isPGroup'.dvd_orderOf hz
  have he : orderOf (w.val ^ (orderOf w.val / p)) = p :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne' hd'
  exact ⟨_,(center G).pow_mem hc _,orderOf_eq_prime_iff.mp he⟩

local instance centerComm (X : Type) [Group X] : CommGroup (center X) where
  mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.mp b.property a)

abbrev V (G : Type) [Group G] (p : ℕ) := (powMonoidHom p : center G →* center G).ker
abbrev Sh (G : Type) [Group G] [Finite G] (p : ℕ) := Core G →* V G p

local instance finiteSh (p : ℕ) : Finite (Sh G p) :=
  Finite.of_injective (fun u : Sh G p => (u : Core G → V G p)) DFunLike.coe_injective

theorem center_quo {z : G} (hz : z ∈ center G) : quo G z = 1 :=
  quo_one.mpr ((upperExists G).choose_spec 1 (by rwa [Subgroup.upperCentralSeries_one]))

variable {p : ℕ}

def Good (p : ℕ) (E : Subgroup G) : Prop :=
  (∀ x ∈ E, quo G x = 1 ∧ x ^ p = 1) ∧
  ∀ k : Core G, ∃ y : G, quo G y = k ∧ ∀ x ∈ E, Commute x y

theorem maxGood (G : Type) [Group G] [Finite G] (p : ℕ) :
    ∃ E : Subgroup G, Good p E ∧ ∀ B : Subgroup G, Good p B → Nat.card B ≤ Nat.card E := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let s := Finset.univ.filter (fun E : Subgroup G => Good p E)
  have hb : Good p (⊥ : Subgroup G) := by
    constructor
    · intro x hx
      simp [mem_bot.mp hx]
    intro k
    obtain ⟨y,rfl⟩ := quo_onto k
    exact ⟨y,rfl,fun x hx => by simp [mem_bot.mp hx]⟩
  obtain ⟨E,hE,hm⟩ := s.exists_max_image (fun E => Nat.card E)
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  exact ⟨E,(Finset.mem_filter.mp hE).2,fun B hB => hm B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩)⟩

noncomputable def shear (G : Type) [Group G] [Finite G] (p : ℕ) : Sh G p →* MulAut G where
  toFun u :=
    { toFun := fun x => x * (u (quo G x)).val.val
      invFun := fun x => x / (u (quo G x)).val.val
      left_inv := by
        intro x
        dsimp only
        rw [map_mul, center_quo (u _).val.property, mul_one, mul_div_cancel_right]
      right_inv := by
        intro x
        dsimp only
        rw [map_div, center_quo (u _).val.property, div_one, div_mul_cancel]
      map_mul' := by
        intro x y
        rw [map_mul, map_mul]
        change x * y * ((u (quo G x)).val.val * (u (quo G y)).val.val) = _
        rw [mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (u _).val.property y, mul_assoc] }
  map_one' := MulEquiv.ext fun x => mul_one x
  map_mul' := by
    intro u v
    apply MulEquiv.ext
    intro x
    change x * ((u (quo G x)).val.val * (v (quo G x)).val.val) =
      x * (v (quo G x)).val.val * (u (quo G (x * (v (quo G x)).val.val))).val.val
    rw [map_mul, center_quo (v _).val.property, mul_one, mul_assoc,
      mem_center_iff.mp (v _).val.property]

theorem shearComm (x : G) (u : Sh G p) : Commute (MulAut.conj x) (shear G p u) := by
  have h := conjugates (shear G p u) x
  change _ = MulAut.conj (x * (u (quo G x)).val.val) at h
  have hz : MulAut.conj (u (quo G x)).val.val = 1 := by
    ext y
    rw [MulAut.conj_apply, ← mem_center_iff.mp (u _).val.property, mul_inv_cancel_right]
    rfl
  rw [map_mul,hz,mul_one,mul_inv_eq_iff_eq_mul] at h
  exact h.symm

theorem shSize [hp : Fact p.Prime] (χ : Core G →* Cp p × Cp p) (hχ : Function.Surjective χ) :
    Nat.card (V G p) * Nat.card (V G p) ≤ Nat.card (Sh G p) := by
  have hcard : Nat.card (Cp p) = p := Nat.card_zmod _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hcard.symm)
  have ht : zpowers g = ⊤ := (zpowers g).eq_top_of_card_eq ((Nat.card_zpowers g).trans (hg.trans hcard.symm))
  have gen : ∀ x, x ∈ zpowers g := fun x => ht.ge (mem_top x)
  have d (v : V G p) : orderOf v ∣ orderOf g := by
    rw [hg,orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (show v.val ^ p = 1 from v.property)
  let u (v : V G p) := monoidHomOfForallMemZpowers gen (d v)
  let b (v : V G p × V G p) : Sh G p :=
    (u v.1).comp ((MonoidHom.fst _ _).comp χ) * (u v.2).comp ((MonoidHom.snd _ _).comp χ)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective b
  intro a c h
  obtain ⟨x,hx⟩ := hχ (g,1)
  obtain ⟨y,hy⟩ := hχ (1,g)
  exact Prod.ext (by simpa [b,hx,u] using DFunLike.congr_fun h x)
    (by simpa [b,hy,u] using DFunLike.congr_fun h y)

/- The diagonal and shifts of Lnd3b can be taken in Aut G itself. The kernel
of the core projection identifies the kernel of the next nilpotent cover.
Centralizer surjectivity over the core is exactly what separates the factors. -/
theorem grow [Fact p.Prime] (hc : OnCycle G) (χ : Core G →* Cp p × Cp p)
    (hχ : Function.Surjective χ) (E : Subgroup G) (he : Good p E) :
    ∃ B : Subgroup (MulAut G), Good p B ∧ Nat.card E * Nat.card (V G p) ≤ Nat.card B := by
  obtain ⟨f,hf,c,k,act⟩ := coreProjection hc
  have hs (u : Sh G p) : f (shear G p u) = 1 := by
    apply conj_inj
    rw [map_one]
    apply MulEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := quo_onto z
    rw [← act]
    change quo G (x * (u (quo G x)).val.val) = quo G x
    rw [map_mul,center_quo (u _).val.property,mul_one]
  let d := (MulAut.conj : G →* MulAut G).comp E.subtype
  have hd (a : d.range) : ∃ x ∈ E, MulAut.conj x = a.val := by
    obtain ⟨x,hx⟩ := a.property
    exact ⟨_,x.property,hx⟩
  let j := d.range.subtype.noncommCoprod (shear G p) (by
    intro a u
    obtain ⟨x,hx,h⟩ := hd a
    change Commute a.val _
    rw [← h]
    exact shearComm _ _)
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨a,u⟩ h
    change a.val * shear G p u = 1 at h
    obtain ⟨x,hx,ha⟩ := hd a
    have hu : u = 1 := by
      apply MonoidHom.ext
      intro z
      obtain ⟨y,rfl,hy⟩ := he.2 z
      have hfix : a.val y = y := by
        rw [← ha,MulAut.conj_apply,(hy _ hx).eq,mul_inv_cancel_right]
      have eq : a.val (shear G p u y) = y := DFunLike.congr_fun h y
      have hu' := a.val.injective (eq.trans hfix.symm)
      change y * (u (quo G y)).val.val = y at hu'
      exact Subtype.ext (Subtype.ext (mul_left_cancel (hu'.trans (mul_one y).symm)))
    rw [hu,map_one,mul_one] at h
    exact Prod.ext (Subtype.ext h) hu
  refine ⟨j.range, ⟨?_,?_⟩,?_⟩
  · rintro _ ⟨⟨a,u⟩,rfl⟩
    obtain ⟨x,hx,ha⟩ := hd a
    constructor
    · apply quo_one.mpr
      apply (k _).mp
      change f (a.val * shear G p u) = 1
      rw [map_mul,hs,← ha,c,(he.1 _ hx).1,mul_one]
    · have hp : (a,u) ^ p = 1 := by
        apply Prod.ext
        · apply Subtype.ext
          change a.val ^ p = 1
          rw [← ha,← map_pow,(he.1 _ hx).2,map_one]
        · change u ^ p = 1
          apply MonoidHom.ext
          intro z
          rw [MonoidHom.pow_apply]
          exact Subtype.ext (show (u z).val ^ p = 1 from (u z).property)
      rw [← map_pow,hp,map_one]
  · obtain ⟨e,h⟩ := coreStep hc
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    obtain ⟨y,rfl,hy⟩ := he.2 w
    refine ⟨MulAut.conj y,(h y).symm,?_⟩
    rintro _ ⟨⟨a,u⟩,rfl⟩
    obtain ⟨x,hx,ha⟩ := hd a
    change Commute (a.val * shear G p u) _
    rw [← ha]
    exact ((hy x hx).map MulAut.conj).mul_left (shearComm y u).symm
  · have bound : Nat.card d.ker ≤ Nat.card (V G p) := by
      have hz (x : d.ker) : x.val.val ∈ center G := by
        rw [← Subgroup.upperCentralSeries_one]
        exact pull_conj 0 _ (mem_bot.mpr (show MulAut.conj x.val.val = 1 from x.property))
      let i (x : d.ker) : V G p :=
        ⟨⟨_,hz x⟩,show (⟨_,hz x⟩ : center G) ^ p = 1 from Subtype.ext (he.1 _ x.val.property).2⟩
      exact Nat.card_le_card_of_injective i (fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun z : V G p => z.val.val) h)))
    have hc' : Nat.card d.range * Nat.card d.ker = Nat.card E := by
      rw [← index_ker,index_mul_card]
    rw [← hc',Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ bound).trans (shSize χ hχ))).trans ?_
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective j.rangeRestrict
      (fun _ _ h => hj (congrArg Subtype.val h))

theorem goodIso [Finite H] (e : G ≃* H) (E : Subgroup G) (he : Good p E) :
    Good p (E.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨quo_one.mpr (hyper_image e (quo_one.mp (he.1 _ hx).1)),?_⟩
    rw [← map_pow, (he.1 _ hx).2,map_one]
  intro z
  obtain ⟨w,rfl⟩ := quo_onto z
  obtain ⟨x,rfl⟩ := e.surjective w
  obtain ⟨y,hy,hy'⟩ := he.2 (quo G x)
  refine ⟨e y,?_,?_⟩
  · have h := quo_one.mpr (hyper_image e (quo_one.mp
      (show quo G (y / x) = 1 by rw [map_div,hy,div_self'])))
    rwa [map_div,map_div,div_eq_one] at h
  · rintro _ ⟨u,hu,rfl⟩
    exact (hy' _ hu).map e

theorem noTwo (hc : OnCycle G) (p : ℕ) [Fact p.Prime] (hd : p ∣ Nat.card (hyper G))
    (χ : Core G →* Cp p × Cp p) : ¬ Function.Surjective χ := by
  intro hχ
  obtain ⟨E,he,hm⟩ := maxGood G p
  let P (Y : Type) [Group Y] : Prop := ∀ [Finite Y], ∃ (B : Subgroup Y)
    (b : Core Y →* Cp p × Cp p), Good p B ∧ Nat.card E < Nat.card B ∧ Function.Surjective b
  have step (Y : Type) [Group Y] (hy : OnCycle Y) : P Y → P (MulAut Y) := by
    intro h _
    have := hy.1
    obtain ⟨B,b,hB,hc',hb⟩ := h
    obtain ⟨C,hC,hl⟩ := grow hy b hb B hB
    obtain ⟨e,_⟩ := coreStep hy
    exact ⟨C,b.comp e.symm.toMonoidHom,hC,hc'.trans_le
      ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans hl),hb.comp e.symm.surjective⟩
  have start : P (MulAut G) := by
    intro _
    obtain ⟨B,hB,hl⟩ := grow hc χ hχ E he
    obtain ⟨e,_⟩ := coreStep hc
    obtain ⟨z,hz,hp,hne⟩ := centralPrime p hd
    let v : V G p := ⟨⟨z,hz⟩,show (⟨z,hz⟩ : center G) ^ p = 1 from Subtype.ext hp⟩
    have : Nontrivial (V G p) := ⟨v,1,fun h => hne (congrArg (fun a : V G p => a.val.val) h)⟩
    exact ⟨B,χ.comp e.symm.toMonoidHom,hB,
      (lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card).trans_le hl,
      hχ.comp e.symm.surjective⟩
  obtain ⟨X,_,hx,h,⟨e⟩⟩ := around P step hc start
  have := hx.1
  obtain ⟨B,_,hB,hl,_⟩ := h
  exact hl.not_ge ((card_map_of_injective (K := B) e.injective).symm.le.trans (hm _ (goodIso e B hB)))

theorem twoChars [hp : Fact p.Prime] (hg : IsPGroup p G) (hn : ¬ IsCyclic G) :
    ∃ χ : G →* Cp p × Cp p, Function.Surjective χ := by
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp (fun hs =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨1,Subsingleton.elim _ _⟩))
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  obtain ⟨f,hf⟩ := primeQuotient hg hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨M,hm,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩)).elim
  have := hg.isNilpotent
  have : M.Normal := NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient M) hc
  let b := g.comp (QuotientGroup.mk' M)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective M)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  refine ⟨f.prod b,?_⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]

theorem abelianImage [Finite H] [Group.IsNilpotent H] (hc : OnCycle G)
    (b : Core G →* H) (hb : Function.Surjective b)
    (support : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∣ Nat.card (hyper G)) :
    ∀ x y : H, x * y = y * x := by
  classical
  obtain ⟨e⟩ := sylPi H
  intro x y
  apply e.symm.injective
  rw [map_mul,map_mul]
  funext i
  have hp := Nat.prime_of_mem_primeFactors i.property
  have : Fact i.val.Prime := ⟨hp⟩
  have hcy : IsCyclic (Syl H i) := by
    by_contra hn
    obtain ⟨χ,hχ⟩ := twoChars (default : Sylow i.val H).isPGroup' hn
    let a : H →* Syl H i :=
      { toFun := fun z => e.symm z i
        map_one' := by simp
        map_mul' := by simp }
    have ha : Function.Surjective a := by
      intro z
      refine ⟨e (Pi.mulSingle i z),?_⟩
      change e.symm _ i = _
      simp
    exact noTwo hc _ (support _ hp (Nat.dvd_of_mem_primeFactors i.property))
      (χ.comp (a.comp b)) (hχ.comp (ha.comp hb))
  exact hcy.isMulCommutative.is_comm.comm _ _

theorem residualNil : Group.IsNilpotent (G ⧸ res G) := by
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨(lowerExists G).choose,?_⟩
  have h : (res G).map (QuotientGroup.mk' (res G)) = ⊥ := QuotientGroup.map_mk'_self _
  unfold res at h
  rw [Subgroup.map_lowerCentralSeries, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  exact h

/- Retain only the primes dividing H in P = G/D. To make the kernel visibly
characteristic, take all automorphic translates of these projections together.
No choice of labels on the successive bases then enters the return argument. -/
theorem nilProjection (hc : OnCycle G) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (_ : Group.IsNilpotent P) (f : G →* P),
      Function.Surjective f ∧
      (∀ x ∈ hyper G, f x = 1 → x = 1) ∧
      (∀ a : MulAut G, ∀ x, f x = 1 → f (a x) = 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card P → p ∣ Nat.card (hyper G)) := by
  classical
  let A := G ⧸ res G
  have : Group.IsNilpotent A := residualNil
  let r : G →* A := QuotientGroup.mk' (res G)
  obtain ⟨e⟩ := sylPi A
  let I := {i : Pr A // i.val ∣ Nat.card (hyper G)}
  let T := (i : I) → ↥(Syl A i.val)
  let F : G →* (MulAut G → T) :=
    { toFun := fun x a i => e.symm (r (a x)) i.val
      map_one' := by funext a i; simp; rfl
      map_mul' := by intro x y; funext a i; simp }
  have : Group.IsNilpotent (MulAut G → T) := by
    unfold T
    infer_instance
  refine ⟨F.range,inferInstance,inferInstance,inferInstance,F.rangeRestrict,
    F.rangeRestrict_surjective,?_,?_,?_⟩
  · intro x hx h
    have hF : F x = 1 := congrArg Subtype.val h
    apply separate hc x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change r x = 1
    apply e.symm.injective
    rw [map_one]
    funext i
    by_cases hi : i.val ∣ Nat.card (hyper G)
    · exact congrFun (congrFun hF 1) ⟨i,hi⟩
    let v : hyper G := ⟨x,hx⟩
    let f : hyper G →* Syl A i :=
      { toFun := fun z => e.symm (r z.val) i
        map_one' := by simp
        map_mul' := by simp }
    have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    change f v = 1
    by_contra hn
    exact hi (((default : Sylow i.val A).isPGroup'.dvd_orderOf hn).trans
      ((orderOf_map_dvd f v).trans (orderOf_dvd_natCard _)))
  · intro a x hx
    have h : F x = 1 := congrArg Subtype.val hx
    apply Subtype.ext
    change F (a x) = 1
    funext b
    exact congrFun h (b * a)
  · intro q hq h
    have hh := h.trans F.range.card_subgroup_dvd_card
    rw [Nat.card_fun] at hh
    have ht := hq.dvd_of_dvd_pow hh
    unfold T at ht
    rw [Nat.card_pi] at ht
    obtain ⟨i,_,hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp ht
    have hp := Nat.prime_of_mem_primeFactors i.val.property
    have : Fact i.val.val.Prime := ⟨hp⟩
    obtain ⟨n,hn⟩ := (default : Sylow i.val.val A).isPGroup'.exists_card_eq
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (hi.trans (dvd_of_eq hn)))
    exact eq.symm ▸ i.property

theorem directQuot (hc : OnCycle G) :
    ∃ (P : Type) (_ : Group P) (f : G →* P),
      (∀ x ∈ hyper G, f x = 1 → x = 1) ∧
      (∀ a : MulAut G, ∀ x, f x = 1 → f (a x) = 1) ∧
      (∀ x y : G, ∃ h ∈ hyper G, f ⁅x,y⁆ = f h) := by
  obtain ⟨P,_,_,_,f,hf,sep,stable,support⟩ := nilProjection hc
  let N := (hyper G).map f
  have : N.Normal := (inferInstance : (hyper G).Normal).map f hf
  let a := (QuotientGroup.mk' N).comp f
  have hk : hyper G ≤ a.ker := fun x hx =>
    (QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem _ hx)
  let b := QuotientGroup.lift (hyper G) a hk
  have hb : Function.Surjective b := QuotientGroup.lift_surjective_of_surjective (hyper G) a
    ((QuotientGroup.mk'_surjective N).comp hf) hk
  have h := abelianImage hc b hb (fun p hp hd => support p hp (hd.trans N.card_quotient_dvd_card))
  refine ⟨P,_,f,sep,stable,?_⟩
  intro x y
  have hm : f ⁅x,y⁆ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change a ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact h _ _
  obtain ⟨z,hz,he⟩ := hm
  exact ⟨z,hz,he.symm⟩

/- The reduced nilpotent base is abelian. In the fibre product the pair
(conjugation by k, identity) therefore preserves compatibility, and commutes
with every automorphism acting trivially on the core. -/
theorem sectionAut {P : Type} [Group P] (f : G →* P)
    (sep : ∀ x ∈ hyper G, f x = 1 → x = 1)
    (comm : ∀ x y : G, ∃ h ∈ hyper G, f ⁅x,y⁆ = f h) :
    ∃ s : Core G →* MulAut G,
      (∀ k x, quo G (s k x) = MulAut.conj k (quo G x)) ∧ (∀ k x, f (s k x) = f x) := by
  have uniq (x y : G) (hq : quo G x = quo G y) (hf : f x = f y) : x = y := by
    apply div_eq_one.mp
    apply sep
    · apply quo_one.mp
      rw [map_div,hq,div_self']
    · rw [map_div,hf,div_self']
  have ex (k : Core G) (y : G) : ∃ z : G,
      quo G z = MulAut.conj k (quo G y) ∧ f z = f y := by
    obtain ⟨x,rfl⟩ := quo_onto k
    obtain ⟨h,hh,he⟩ := comm x y
    refine ⟨h⁻¹ * MulAut.conj x y,?_,?_⟩
    · rw [map_mul,map_inv,quo_one.mpr hh,inv_one,one_mul,MulAut.conj_apply,
        map_mul,map_mul,map_inv,MulAut.conj_apply]
    · rw [map_mul,map_inv,conj_eq_commutatorElement_mul,map_mul,he,inv_mul_cancel_left]
  choose t ht hf using ex
  let a (k : Core G) : MulAut G :=
    { toFun := t k
      invFun := t k⁻¹
      left_inv := fun x => uniq _ _ (by
        rw [ht,ht,map_inv,MulAut.inv_apply_self]) (by rw [hf,hf])
      right_inv := fun x => uniq _ _ (by
        rw [ht,ht,map_inv,MulAut.apply_inv_self]) (by rw [hf,hf])
      map_mul' := fun x y => uniq _ _ (by rw [ht,map_mul,map_mul,map_mul,ht,ht])
        (by rw [hf,map_mul,map_mul,hf,hf]) }
  refine ⟨{ toFun := a, map_one' := ?_, map_mul' := ?_ },ht,hf⟩
  · apply MulEquiv.ext
    intro x
    change t 1 x = x
    exact uniq _ _ (by rw [ht,map_one,MulAut.one_apply]) (hf _ _)
  intro k l
  apply MulEquiv.ext
  intro x
  change t (k*l) x = t k (t l x)
  exact uniq _ _ (by rw [ht,ht,ht,map_mul,MulAut.mul_apply]) (by rw [hf,hf,hf])

theorem directAut (hc : OnCycle G) :
    Nonempty (MulAut G ≃* Core G × hyper (MulAut G)) := by
  obtain ⟨P,_,f,sep,stable,comm⟩ := directQuot hc
  obtain ⟨s,hq,hf⟩ := sectionAut f sep comm
  obtain ⟨b,_,_,hk,ha⟩ := coreProjection hc
  have bs (k) : b (s k) = k := by
    apply conj_inj
    apply MulEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := quo_onto y
    rw [← ha,hq]
  have acts (a : hyper (MulAut G)) (x : G) : quo G (a.val x) = quo G x := by
    rw [ha,(hk _).mpr a.property,map_one,MulAut.one_apply]
  have centralizes (k) (a : hyper (MulAut G)) :
      Commute (s k) ((hyper (MulAut G)).subtype a) := by
    apply MulEquiv.ext
    intro x
    change s k (a.val x) = a.val (s k x)
    apply div_eq_one.mp
    apply sep
    · apply quo_one.mp
      rw [map_div,hq,acts,acts,hq,div_self']
    have he := stable a.val (s k x / x) (by rw [map_div,hf,div_self'])
    rw [map_div,map_div,div_eq_one] at he
    rw [map_div,hf,he,div_self']
  let j := s.noncommCoprod (hyper (MulAut G)).subtype centralizes
  have hj : Function.Bijective j := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      rintro ⟨k,a⟩ h
      change s k * a.val = 1 at h
      have he := congrArg b h
      rw [map_mul,bs,(hk _).mpr a.property,mul_one,map_one] at he
      rw [he,map_one,one_mul] at h
      exact Prod.ext he (Subtype.ext h)
    intro a
    have he : (s (b a))⁻¹ * a ∈ hyper (MulAut G) := by
      apply (hk _).mp
      rw [map_mul,map_inv,bs,inv_mul_cancel]
    exact ⟨(b a,⟨_,he⟩),mul_inv_cancel_left _ _⟩
  exact ⟨(MulEquiv.ofBijective j hj).symm⟩

theorem innerOnQuot [Finite H] (hc : OnCycle G) (π : G →* H)
    (hp : Function.Surjective π) (hz : center H = ⊥) (a : MulAut G) :
    ∃ k : H, ∀ x, π (a x) = MulAut.conj k (π x) := by
  have trivial (n : ℕ) (x : H) (hx : x ∈ Subgroup.upperCentralSeries H n) : x = 1 := by
    induction n generalizing x with
    | zero => exact mem_bot.mp hx
    | succ n ih =>
      apply mem_bot.mp
      rw [← hz,← Subgroup.upperCentralSeries_one]
      exact fun y => mem_bot.mpr (ih _ (hx y))
  have hk : hyper G ≤ π.ker := by
    intro x hx
    exact trivial _ _ (Subgroup.upperCentralSeries.map hp _ (mem_map_of_mem π hx))
  let b := QuotientGroup.lift (hyper G) π hk
  obtain ⟨f,_,_,_,ha⟩ := coreProjection hc
  refine ⟨b (f a),fun x => ?_⟩
  change b (quo G (a x)) = MulAut.conj (b (f a)) (b (quo G x))
  rw [ha,MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]

theorem complete (hc : OnCycle G)
    (e : MulAut G ≃* Core G × hyper (MulAut G)) : IsCompleteGroup (Core G) := by
  refine ⟨coreFree,?_⟩
  intro a
  let π := (MonoidHom.fst _ _).comp e.toMonoidHom
  have hp : Function.Surjective π := by
    intro k
    exact ⟨e.symm (k,1),congrArg Prod.fst (e.apply_symm_apply _)⟩
  let b : MulAut (MulAut G) :=
    (e.trans (MulEquiv.prodCongr a (MulEquiv.refl _))).trans e.symm
  have he (x) : π (b x) = a (π x) := by
    change (e (e.symm (a (e x).1, (e x).2))).1 = a (e x).1
    rw [e.apply_symm_apply]
  obtain ⟨k,hk⟩ := innerOnQuot (autCycle hc) π hp coreFree b
  refine ⟨k,MulEquiv.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hp y
  exact (hk x).symm.trans (he x)

end
end NdA

theorem nondirect_false (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  obtain ⟨n,hn,⟨e⟩⟩ := hG.2.2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := NdA.levelCycle hG m
  let _ := NdA.levelGroup G m
  have := h.1
  change MulAut (NdA.Level G m) ≃* G at e
  obtain ⟨a⟩ := NdA.directAut h
  exact hnd _ _ ⟨⟨e.symm.trans a⟩, NdA.complete h a, NdA.hyperNil⟩

/-! ## Research leaves (OPEN) -/

/-- No nonconstant periodic tower of finite 2-groups. Known: every member has order ≥ 2048 (P7), ≥ 4096 pending P8. -/
theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G := by
  sorry

/-- No nonconstant periodic tower of finite odd `p`-groups. Known: members ≥ p⁸, ≥ 3⁹ for p = 3 (O8). -/
theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G := by
  sorry

/-- No all-direct member `K × N` with `|K^ab|` even on a cycle. CLOSED (nexus r23): reduces to `L_odd` via `twist_to_odd`. -/
theorem L_twist (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (heven : Even (Nat.card (Abelianization K))) : False := by
  obtain ⟨p, H, _, hp, hp2, hH, hP⟩ := twist_to_odd G K N hG hd heven
  exact L_odd p H hp hp2 hH hP

/-- No non-nilpotent cycle member outside the all-direct shape. CLOSED (nexus r24): `nondirect_false` (Lnd3b §4). -/
theorem L_nondirect (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False :=
  nondirect_false G hG hnil hnd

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
