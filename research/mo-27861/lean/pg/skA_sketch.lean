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

/-!
# The finite p-group case (Lp5b, revision 1)

The centre-exponent invariant of P3 §1 does double duty: it eliminates
abelian levels and propagates elementary centres. We need the class bound
only at prime centre, *after* proving that centres are elementary. There
the local class-two alternative from P1 §1 suffices. We use Müller again
in place of Gaschütz for the weak order inequality. In §5 the fixed-space
test is applied twice to three consecutive large-centralizer levels.

## Local leaves (P finite, A = Aut P)

* cyclic_back (medium): cyclic A implies cyclic P by the shear test.
* centre_exponent (medium): exp Z decreases weakly, strictly for noncyclic abelian P.
* rank_mono (hard-needs-cohomology): the elementary rank cannot drop for nonabelian P.
* rank_strict (hard-needs-cohomology): an abelian factor makes the inequality strict.
* rank_bounds (medium): Frattini shifts give dr ≤ a and the line bound (2).
* realization (hard-needs-cohomology): (3) realizes all restrictions killing the projected line.
* hyperplane_construction (hard-needs-cohomology): an invariant hyperplane gives a normal maximum.
* extending_character (medium): on rank equality, extending characters give h₀ ≤ 1.
* choose_envelope (medium): choose a minimal characteristic envelope with nonzero projections.
* one_line (medium): for m = 1 the derived order loses a central factor.
* many_lines (medium): for m ≥ 2 exchange forces a normal maximum I_N.
* central_line (hard-needs-cohomology): for C > M, choose T and prove D_M maximal in rank.
* split_restriction (hard-needs-cohomology): on every other line the action is free.
* unique_normal (medium): realization and freeness exclude competing normal maxima.
* hyperplane_intersection (medium): for r ≥ 2 and C = M the intersection is I_M.
* evaluation (medium): a split line gives too many fixed dimensions on D_M.
* quotient_cyclic (medium): two single-line quotients force P/M cyclic.
* power_obstruction (medium): the cyclic case produces a second line in A/D_M.
* class_two (medium): class two with prime centre gives growth or a fixed group.
* muller (hard-needs-cohomology): class ≥ 3 supplies an outer Frattini-trivial automorphism.
* large_product (hard-needs-cohomology): (6), d(V) ≥ 2 and h ≤ r for C > M.
* drop_cohomology (hard-needs-cohomology): the two exact sequences bound b from both sides.
* drop_factor (medium): simultaneous equality yields a central direct factor in A.
* central_shifts (medium): at prime centre the outer kernel makes the d shifts central.
* jordan (medium): on a cyclic quotient, the fixed Hom space has rank at least min(d(V),r).
-/

namespace PG

/- Reused from Skeleton.NilReduction: level transport, nilpotence and prime separation. -/
section Reuse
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

end Separation
end Reuse

attribute [local instance] levelGroup
open Subgroup
noncomputable section
variable {P Q : Type} [Group P] [Group Q] {p : ℕ}

/-! ## Basic invariants.  All ranks are logarithms of orders. -/

def Elementary (p : ℕ) (M : Subgroup P) : Prop :=
  (∀ x ∈ M, x ^ p = 1) ∧ M ≤ centralizer (M : Set P)

def ranks (p : ℕ) (P : Type) [Group P] : Set ℕ :=
  {n | ∃ M : Subgroup P, Elementary p M ∧ Nat.log p (Nat.card M) = n}

def a (p : ℕ) (P : Type) [Group P] := sSup (ranks p P)

def Maximum (p : ℕ) (M : Subgroup P) : Prop :=
  Elementary p M ∧ Nat.log p (Nat.card M) = a p P

def NormalMax (p : ℕ) (M : Subgroup P) : Prop := Maximum p M ∧ M.Normal

def cost (p : ℕ) (M : Subgroup P) :=
  let N := normalClosure (M : Set P)
  Nat.log p (Nat.card (⁅N, N⁆ : Subgroup P))

def costs (p : ℕ) (P : Type) [Group P] : Set ℕ :=
  {n | ∃ M : Subgroup P, Maximum p M ∧ cost p M = n}

def q (p : ℕ) (P : Type) [Group P] := sInf (costs p P)

def S (p : ℕ) (P : Type) [Group P] : Subgroup P where
  carrier := {x | x ∈ center P ∧ x ^ p = 1}
  one_mem' := ⟨(center P).one_mem, one_pow _⟩
  mul_mem' := by
    intro x y hx hy
    have hc : Commute x y := mem_center_iff.mp hy.1 x
    exact ⟨(center P).mul_mem hx.1 hy.1, by rw [hc.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' := by
    intro x hx
    exact ⟨(center P).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

def r (p : ℕ) (P : Type) [Group P] := Nat.log p (Nat.card (S p P))
def d (p : ℕ) (P : Type) [Group P] := Nat.log p (frattini P).index
def zexp (P : Type) [Group P] := Monoid.exponent (center P)
def C (M : Subgroup P) := centralizer (M : Set P)
def I (M : Subgroup P) := M.map (MulAut.conj : P →* MulAut P)
def Inn (P : Type) [Group P] := (MulAut.conj : P →* MulAut P).range

theorem elementary_map (e : P ≃* Q) {M : Subgroup P} (hm : Elementary p M) :
    Elementary p (M.map e.toMonoidHom) := by
  obtain ⟨ht,hc⟩ := hm
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow, ht x hx, map_one]
  · rintro _ ⟨x,hx,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp (hc hx) y hy]

theorem ranks_map (e : P ≃* Q) : ranks p P ⊆ ranks p Q := by
  rintro n ⟨M, hm, rfl⟩
  exact ⟨_, elementary_map e hm, congrArg (Nat.log p) (Nat.card_congr (e.subgroupMap M).toEquiv).symm⟩

theorem a_congr (p : ℕ) (e : P ≃* Q) : a p P = a p Q :=
  congrArg sSup (Set.Subset.antisymm (ranks_map e) (ranks_map e.symm))

theorem maximum_map (e : P ≃* Q) {M : Subgroup P} (hM : Maximum p M) :
    Maximum p (M.map e.toMonoidHom) := by
  exact ⟨elementary_map e hM.1,
    (congrArg (Nat.log p) (Nat.card_congr (e.subgroupMap M).toEquiv).symm).trans
      (hM.2.trans (a_congr p e))⟩

theorem costs_map (e : P ≃* Q) : costs p P ⊆ costs p Q := by
  rintro n ⟨M, hM, rfl⟩
  refine ⟨_, maximum_map e hM, ?_⟩
  let N := normalClosure (M : Set P)
  have h := Nat.card_congr (e.subgroupMap ⁅N, N⁆).toEquiv
  change Nat.card (⁅N, N⁆ : Subgroup P) = Nat.card (map e.toMonoidHom ⁅N, N⁆) at h
  rw [map_commutator, show N = normalClosure (M : Set P) from rfl,
    map_normalClosure _ _ e.surjective] at h
  exact congrArg (Nat.log p) h.symm

theorem q_congr (p : ℕ) (e : P ≃* Q) : q p P = q p Q :=
  congrArg sInf (Set.Subset.antisymm (costs_map e) (costs_map e.symm))

theorem ranks_bdd (p : ℕ) (P : Type) [Group P] [Finite P] : BddAbove (ranks p P) := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro n ⟨M, _, rfl⟩
  exact Nat.log_monotone (Nat.card_le_card_of_injective M.subtype M.subtype_injective)

theorem minimizer (p : ℕ) (P : Type) [Group P] [Finite P] :
    ∃ M : Subgroup P, Maximum p M ∧ cost p M = q p P := by
  have hne : (ranks p P).Nonempty := by
    refine ⟨_, ⊥, ⟨?_, bot_le⟩, rfl⟩
    intro x hx
    rw [mem_bot.mp hx, one_pow]
  obtain ⟨M, hm⟩ := Nat.sSup_mem hne (ranks_bdd p P)
  exact Nat.sInf_mem (s := costs p P) ⟨cost p M, M, hm, rfl⟩

section Local
variable [Finite P] [hp : Fact p.Prime]

theorem log_order (h : IsPGroup p P) (M : Subgroup P) :
    p ^ Nat.log p (Nat.card M) = Nat.card M := by
  obtain ⟨n, hn⟩ := (h.to_subgroup M).exists_card_eq
  rw [hn, Nat.log_pow hp.out.one_lt]

omit [Finite P] hp in
theorem q_of_normal {M : Subgroup P} (hm : NormalMax p M) : q p P = 0 := by
  have : M.Normal := hm.2
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le (s := costs p P) ⟨M, hm.1, ?_⟩
  simp [cost, normalClosure_eq_self, commutator_eq_bot_iff_le_centralizer.mpr hm.1.1.2]

/-- §3. A minimizing maximum of zero cost equals its abelian normal closure. -/
theorem normal_of_zero (h : IsPGroup p P) (hz : q p P = 0) :
    ∃ M : Subgroup P, NormalMax p M := by
  obtain ⟨M, hm, hcost⟩ := minimizer p P
  let N := normalClosure (M : Set P)
  have hle : M ≤ N := subset_normalClosure
  have he : Nat.log p (Nat.card (⁅N, N⁆ : Subgroup P)) = 0 := hcost.trans hz
  have hab : N ≤ centralizer (N : Set P) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply card_eq_one.mp
    exact (log_order h ⁅N, N⁆).symm.trans (by rw [he, pow_zero])
  let T : Subgroup P :=
    { carrier := {x | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow _⟩
      mul_mem' := by
        intro x y hx hy
        have hc : Commute x y := mem_centralizer_iff.mp (hab hy.1) x hx.1
        exact ⟨N.mul_mem hx.1 hy.1, by rw [hc.mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := by
        intro x hx
        exact ⟨N.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have : T.Normal := by
    constructor
    intro x hx y
    refine ⟨(show N.Normal from inferInstance).conj_mem x hx.1 y, ?_⟩
    change (MulAut.conj y x) ^ p = 1
    rw [← map_pow, hx.2, map_one]
  have ht : N ≤ T := normalClosure_le_normal (fun x hx => ⟨hle hx, hm.1.1 x hx⟩)
  have hn : Elementary p N := ⟨fun _ hx => (ht hx).2, hab⟩
  have hr : Nat.log p (Nat.card N) ≤ a p P :=
    le_csSup (ranks_bdd p P) ⟨N, hn, rfl⟩
  have hmn : M = N := by
    apply eq_of_le_of_card_ge hle
    calc
      _ = p ^ Nat.log p (Nat.card N) := (log_order h N).symm
      _ ≤ p ^ Nat.log p (Nat.card M) := Nat.pow_le_pow_right hp.out.pos (hr.trans_eq hm.2.symm)
      _ = _ := log_order h M
  exact ⟨M, hm, hmn.symm ▸ (show N.Normal from inferInstance)⟩

theorem small_centre {M : Subgroup P} (h : IsPGroup p P) (hn : ¬ IsCyclic P)
    (hm : Maximum p M) (hc : C M = M) : zexp P = p := by
  have : Nontrivial P := Nontrivial.of_not_isCyclic hn
  have : Nontrivial (center P) := h.center_nontrivial
  have hle : center P ≤ M := (center_le_centralizer (M : Set P)).trans_eq hc
  have hd : zexp P ∣ p := Monoid.exponent_dvd_of_forall_pow_eq_one
    (fun x : center P => Subtype.ext (hm.1.1 x (hle x.property)))
  rcases (Nat.dvd_prime hp.out).mp hd with he | he
  · obtain ⟨x,hx⟩ := exists_ne (1 : center P)
    exact (hx (by simpa [show Monoid.exponent (center P) = 1 from he] using
      Monoid.pow_exponent_eq_one x)).elim
  · exact he

omit [Finite P] hp in
theorem socle_eq (he : zexp P = p) : S p P = center P := by
  apply le_antisymm (fun _ hx => hx.1)
  intro x hx
  refine ⟨hx, ?_⟩
  rw [← he]
  exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨x,hx⟩ : center P))

theorem r_pos (h : IsPGroup p P) (hn : ¬ IsCyclic P) (he : zexp P = p) : 0 < r p P := by
  have : Nontrivial P := Nontrivial.of_not_isCyclic hn
  obtain ⟨n, hn', hc⟩ := (h.to_subgroup (center P)).nontrivial_iff_card.mp h.center_nontrivial
  rw [r, socle_eq he, hc, Nat.log_pow hp.out.one_lt]
  exact hn'
end Local

/-! ## The orbit calculus. -/

/-- Lp5b §0: cyclic automorphisms force a cyclic source (opposite shears). -/
theorem cyclic_back [Finite P] (h : IsCyclic (MulAut P)) : IsCyclic P := by sorry

theorem cycle_nontrivial (h : OnCycle P) : Nontrivial P := by
  by_contra hc
  have : Subsingleton P := not_nontrivial_iff_subsingleton.mp hc
  let : Unique P := uniqueOfSubsingleton 1
  let : Unique (MulAut P) := uniqueOfSubsingleton 1
  exact h.2.1.false MulEquiv.ofUnique

theorem cycle_noncyclic (h : OnCycle P) : ¬ IsCyclic P := by
  have : Finite P := h.1
  have aux : ∀ n, IsCyclic (Level P n) → IsCyclic P ∧ Nat.card (Level P n) + n ≤ Nat.card P := by
    intro n
    induction n with
    | zero => exact fun hn => ⟨hn, le_rfl⟩
    | succ n ih =>
      intro hn
      have : Finite (Level P n) := (levelCycle h n).1
      have : Nontrivial (Level P n) := cycle_nontrivial (levelCycle h n)
      have ht : IsCyclic (Level P n) := cyclic_back (P := Level P n) hn
      have hs : Nat.card (Level P (n+1)) < Nat.card (Level P n) := by
        change Nat.card (MulAut (Level P n)) < _
        rw [IsCyclic.card_mulAut]
        exact Nat.totient_lt _ Finite.one_lt_card
      exact ⟨(ih ht).1, by have := (ih ht).2; omega⟩
  intro hc
  obtain ⟨_, _, n, hn, ⟨e⟩⟩ := h
  have he := (aux n (e.isCyclic.mpr hc)).2
  rw [Nat.card_congr e.toEquiv] at he
  omega

theorem level_primary [Fact p.Prime] (hc : OnCycle P) (h : IsPGroup p P) (i : ℕ) :
    IsPGroup p (Level P i) := by
  have : Finite P := hc.1
  induction i with
  | zero => exact h
  | succ i ih =>
    have : Finite (Level P i) := (levelCycle hc i).1
    have : Group.IsNilpotent (MulAut (Level P i)) := levelNil hc h.isNilpotent (i+1)
    exact autPrimary ih (cycle_noncyclic (levelCycle hc i))

/-- Transport over a full period, then squeeze each individual step. -/
theorem constant (hc : OnCycle P) (f : (X : Type) → [Group X] → ℕ)
    (iso : ∀ {X Y : Type} [Group X] [Group Y], (X ≃* Y) → f X = f Y)
    (mono : Monotone (fun i => f (Level P i)) ∨ Antitone (fun i => f (Level P i))) :
    ∀ i, f (Level P i) = f P := by
  obtain ⟨_, _, n, hn, ⟨e⟩⟩ := hc
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨s⟩ := levelAdd P n i
    obtain ⟨t⟩ := levelCongr e i
    have ht := iso (s.trans t)
    have hle : i + 1 ≤ n + i := by omega
    apply Eq.trans _ ih
    rcases mono with hm | hm
    · exact le_antisymm ((hm hle).trans_eq ht) (hm (Nat.le_succ i))
    · exact le_antisymm (hm (Nat.le_succ i)) (ht.symm.trans_le (hm hle))

/-! ## Local hypotheses and the constructions of §§1–2. -/

structure Edge (p : ℕ) (P : Type) [Group P] : Prop where
  src : IsPGroup p P
  dst : IsPGroup p (MulAut P)
  nonab : ¬ IsMulCommutative P
  eq : a p (MulAut P) = a p P

def AbelianFactor (P : Type) [Group P] : Prop :=
  ∃ B H : Subgroup P, B ≠ ⊥ ∧ IsMulCommutative B ∧ B.Normal ∧ H.Normal ∧ IsCompl B H

def ProjectionBound (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, Maximum p M → Nat.log p ((frattini P).relIndex M) ≤ 1

def L (p : ℕ) (N : Subgroup P) := (S p N).map N.subtype

def K (p : ℕ) (N : Subgroup P) :=
  ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {x : P | ∃ y ∈ N, y ^ p = x} ⊔ L p N

def m (p : ℕ) (N : Subgroup P) := Nat.log p ((K p N).relIndex N)

/-- The unrestricted shifts of §2; the closure just packages the generating automorphisms. -/
def allShifts (p : ℕ) (N : Subgroup P) : Subgroup (MulAut P) :=
  closure {u | (∀ x : P, u x * x⁻¹ ∈ L p N) ∧
    (∀ x ∈ N, u x * x⁻¹ ∈ S p P) ∧ (∀ x ∈ K p N, u x = x)}

def Realizes (p : ℕ) (M N : Subgroup P) : Prop :=
  ∀ f : N →* P, (∀ x, f x ∈ S p P) →
    (∀ x : N, (x : P) ∈ K p N → f x = 1) →
    (∀ x : N, (x : P) ∈ M → f x = 1) →
    ∃ y ∈ M, (∀ z : P, y * z * y⁻¹ * z⁻¹ ∈ L p N) ∧
      ∀ x : N, y * (x : P) * y⁻¹ * (x : P)⁻¹ = f x

def Rule (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M N : Subgroup P, Maximum p M → N.Normal → M ≤ N → ¬ M ≤ K p N →
    Nat.log p ((K p N).relIndex M) = 1 ∧ Realizes p M N ∧
    Maximum p (I M ⊔ allShifts p N)

/-- Inflated 1-cocycles for P/N with coefficients in B, trivial on N.
Only used when B is normal elementary and N centralizes B. -/
def Z1 (N B : Subgroup P) :=
  {f : P → P // (∀ x, f x ∈ B) ∧ (∀ x ∈ N, f x = 1) ∧
    ∀ x y, f (x * y) = f x * (x * f y * x⁻¹)}

def h1 (p : ℕ) (N B : Subgroup P) :=
  Nat.log p (Nat.card (Z1 N B)) - Nat.log p ((center P).relIndex B)

/-- L is the kernel on M of a nonzero restriction of a character on P. -/
def ExtKernel (p : ℕ) (M B : Subgroup P) : Prop :=
  S p P ≤ B ∧ B.relIndex M = p ∧ ∃ H : Subgroup P, H.Normal ∧ H.index = p ∧ B = M ⊓ H

def ExtensionBound (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M B : Subgroup P, NormalMax p M → ExtKernel p M B → h1 p M B ≤ 1

/-- A maximum obtained by the hyperplane construction (not in general D_M). -/
def HyperplaneShifts (p : ℕ) (M : Subgroup P) (D : Subgroup (MulAut P)) : Prop :=
  I M ≤ D ∧ ∃ B : Subgroup P, B.Normal ∧ B ≤ M ∧ S p P ≤ B ∧ B.relIndex M = p ∧
    ∀ u ∈ D, (∀ x : P, u x * x⁻¹ ∈ B) ∧ (∀ x ∈ B, u x = x) ∧ (∀ x ∈ M, u x * x⁻¹ ∈ S p P)

section Facts
variable [Finite P] [Fact p.Prime]

/-- P3 §1, (1), used by L2p4 §5 and Lp5b §1: the centre exponent does not
increase (central displacements); for an abelian source it strictly drops. -/
theorem centre_exponent (h : IsPGroup p P) (ha : IsPGroup p (MulAut P)) (hn : ¬ IsCyclic P) :
    zexp (MulAut P) ≤ zexp P ∧ (IsMulCommutative P → zexp (MulAut P) < zexp P) := by sorry

/-- L2p4 §§1–4, (6), Lp5b §1: obstruction matrix bound for a single character. -/
theorem rank_mono (h : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    a p P ≤ a p (MulAut P) := by sorry

/-- L2p4 §5, Lp5b §1: strictness via shifts into a nontrivial abelian factor. -/
theorem rank_strict (h : IsPGroup p P) (hn : ¬ IsMulCommutative P) (hb : AbelianFactor P) :
    a p P < a p (MulAut P) := by sorry

/-- Lp5b §1: a central line outside the Frattini subgroup complements a maximal subgroup. -/
theorem socle_frattini (hb : ¬ AbelianFactor P) :
    S p P ≤ frattini P := by
  unfold frattini Order.radical
  refine le_iInf (fun H => le_iInf (fun hH => ?_))
  change IsCoatom H at hH
  intro x hx
  by_contra hn
  have hx1 : x ≠ 1 := fun he => hn (he.symm ▸ H.one_mem)
  have hz : zpowers x ≤ center P := zpowers_le.mpr hx.1
  have hsup : zpowers x ⊔ H = ⊤ :=
    hH.lt_iff.mp (lt_of_le_of_ne le_sup_right (fun he =>
      hn ((show zpowers x ≤ H from le_sup_left.trans_eq he.symm) (mem_zpowers x))))
  have hnorm : (zpowers x).Normal := by
    constructor
    intro y hy z
    rw [mem_center_iff.mp (hz hy) z, mul_assoc, mul_inv_cancel, mul_one]
    exact hy
  have hnormal : H.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hsup]
    exact sup_le (hz.trans (center_le_normalizer _)) le_normalizer
  have hcard := (Nat.card_zpowers x).trans (orderOf_eq_prime_iff.mpr ⟨hx.2,hx1⟩)
  have hd : Disjoint (zpowers x) H := by
    rw [disjoint_iff]
    have hdiv : Nat.card (zpowers x ⊓ H : Subgroup P) ∣ p :=
      (card_dvd_of_le inf_le_left).trans (dvd_of_eq hcard)
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdiv with he | he
    · exact card_eq_one.mp he
    · have hle : zpowers x ≤ H :=
        (eq_of_le_of_card_ge inf_le_left (hcard.trans he.symm).le).symm.trans_le inf_le_right
      exact (hn (hle (mem_zpowers x))).elim
  exact hb ⟨zpowers x, H, fun he => hx1 (mem_bot.mp (he ▸ mem_zpowers x)),
    IsCyclic.isMulCommutative, hnorm, hnormal, hd, codisjoint_iff.mpr hsup⟩

/-- Lp5b §1, (2): count Frattini shifts and their intersection with I_M
using the Burnside basis theorem. -/
theorem rank_bounds (e : Edge p P) (hs : S p P ≤ frattini P) :
    d p P * r p P ≤ a p P ∧ r p P < a p P ∧ ProjectionBound p P := by sorry

/-- Lp5b §2, (3): the equality case gives one-dimensional images, all
displacements vanishing on that line, and a maximum in I_N times the shifts. -/
theorem realization (e : Edge p P) : Rule p P := by sorry

/-- Lp5b §2, L2p4 (4)–(6): choose an invariant hyperplane containing S
in a characteristic maximum to obtain a normal maximum in the target. -/
theorem hyperplane_construction (e : Edge p P) (hr : r p P < a p P) {M : Subgroup P}
    (hm : NormalMax p M) (hc : M.Characteristic) :
    ∃ D, NormalMax p D ∧ HyperplaneShifts p M D := by sorry

/-- Lp5b §2, revision 1: an extending character has zero obstruction;
the rank equality in e bounds the resulting H¹ by ONE from above. -/
theorem extending_character (e : Edge p P) : ExtensionBound p P := by sorry

theorem no_factor (e : Edge p P) : ¬ AbelianFactor P :=
  fun hb => (rank_strict e.src e.nonab hb).ne e.eq.symm

theorem socle (e : Edge p P) : S p P ≤ frattini P := socle_frattini (no_factor e)

theorem bounds (e : Edge p P) : r p P < a p P ∧ ProjectionBound p P :=
  (rank_bounds e (socle e)).2
end Facts

/-! ## The two cases of the derived-closure potential. -/

def ContainsBest (p : ℕ) (N : Subgroup P) : Prop :=
  ∃ M : Subgroup P, Maximum p M ∧ cost p M = q p P ∧ M ≤ N

def Envelope (p : ℕ) (N : Subgroup P) : Prop :=
  N.Characteristic ∧ ContainsBest p N ∧
    ∀ H : Subgroup P, H.Characteristic → ContainsBest p H → H ≤ N → N ≤ H

section Potential
variable [Finite P] [Fact p.Prime]

/-- Lp5b §3: a minimal characteristic envelope is itself a maximum or
is nonabelian, with its minimizing maxima projecting nontrivially. -/
theorem choose_envelope (h : IsPGroup p P) :
    (∃ M : Subgroup P, NormalMax p M ∧ M.Characteristic) ∨
    ∃ N : Subgroup P, Envelope p N ∧ ¬ IsMulCommutative N ∧ 0 < m p N ∧
      ∀ M : Subgroup P, Maximum p M → cost p M = q p P → M ≤ N → ¬ M ≤ K p N := by sorry

/-- Lp5b §3, m = 1: N is normally generated by M.  The derived order
of the automorphism-side normal container drops by the central intersection. -/
theorem one_line (e : Edge p P) {M N : Subgroup P} (hen : Envelope p N)
    (hn : ¬ IsMulCommutative N) (hd : m p N = 1) (hm : Maximum p M)
    (hc : cost p M = q p P) (hle : M ≤ N) (hk : ¬ M ≤ K p N)
    (ha : Maximum p (I M ⊔ allShifts p N)) :
    q p (MulAut P) ≤ q p P - 1 := by sorry

/-- Lp5b §3, m ≥ 2: exchanging a realizer inside K would lower the envelope;
injectivity forces m = 2, r = 1, and I_N is a normal maximum. -/
theorem many_lines (e : Edge p P) (hu : Rule p P) {N : Subgroup P} (hen : Envelope p N)
    (hn : ¬ IsMulCommutative N) (hd : 2 ≤ m p N)
    (hk : ∀ M : Subgroup P, Maximum p M → cost p M = q p P → M ≤ N → ¬ M ≤ K p N) :
    NormalMax p (I N) := by sorry

theorem potential (e : Edge p P) : q p (MulAut P) ≤ q p P - 1 := by
  rcases choose_envelope e.src with ⟨M,hm,hc⟩ | ⟨N,hen,hn,hd,hk⟩
  · obtain ⟨D,hd,_⟩ := hyperplane_construction e (bounds e).1 hm hc
    exact (q_of_normal hd).trans_le (Nat.zero_le _)
  have hu := realization e
  by_cases h1 : m p N = 1
  · obtain ⟨M,hm,hc,hle⟩ := hen.2.1
    have hkn := hk M hm hc hle
    have : N.Characteristic := hen.1
    exact one_line e hen hn h1 hm hc hle hkn (hu M N hm inferInstance hle hkn).2.2
  · exact (q_of_normal (many_lines e hu hen hn (by omega) hk)).trans_le (Nat.zero_le _)
end Potential

/-! ## §4. The canonical shifts and the distinguished central line.
All conditions on P/M are stated in terms of preimages in P. -/

def D (M : Subgroup P) : Subgroup (MulAut P) where
  carrier := {u | (∀ x ∈ M, u x = x) ∧ (∀ x : P, u x * x⁻¹ ∈ M)}
  one_mem' := ⟨fun _ _ => rfl, fun x => by simp⟩
  mul_mem' := by
    intro u v hu hv
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [MulAut.mul_apply, hv.1 x hx, hu.1 x hx]
    · simpa [mul_assoc] using M.mul_mem (hu.2 (v x)) (hv.2 x)
  inv_mem' := by
    intro u hu
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · exact (congrArg (fun y => u⁻¹ y) (hu.1 x hx)).symm.trans (MulAut.inv_apply_self _ _ _)
    · simpa using M.inv_mem (hu.2 (u⁻¹ x))

structure Line (p : ℕ) (M N : Subgroup P) : Prop where
  normal : N.Normal
  le : M ≤ N
  index : M.relIndex N = p
  central : ⁅(⊤ : Subgroup P), N⁆ ≤ M
  trivialAction : N ≤ C M

def fixedRank (p : ℕ) (M : Subgroup P) (x : P) :=
  Nat.log p (Nat.card (M ⊓ centralizer ({x} : Set P) : Subgroup P))

/-- For a cyclic action of order p, all Jordan blocks have size p iff the
fixed dimension times p is the dimension of the module. -/
def FreeOff (p : ℕ) (M N : Subgroup P) : Prop :=
  ∀ x : P, x ^ p ∈ M → x ∉ N → p * fixedRank p M x = Nat.log p (Nat.card M)

structure LargeData (p : ℕ) (M N : Subgroup P) : Prop where
  max : NormalMax p M
  large : C M ≠ M
  line : Line p M N
  shifts : Maximum p (D M)
  free : FreeOff p M N

def SingleLine (p : ℕ) (M N : Subgroup P) : Prop := ∀ x : P, x ^ p ∈ M → x ∈ N

def Large (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, NormalMax p M ∧ C M ≠ M

def CyclicMod (M : Subgroup P) : Prop := ∃ x : P, M ⊔ zpowers x = ⊤

section Centralizers
variable [Finite P] [Fact p.Prime] {M N : Subgroup P}

/-- Lp5b §4, (4): choose a central line T=N/M in C/M; (3) forces
the full cocycle group D_M to be a maximum. -/
theorem central_line (e : Edge p P) (hm : NormalMax p M) (hc : C M ≠ M) :
    ∃ N, Line p M N ∧ Maximum p (D M) := by sorry

/-- Lp5b §1 splitting lemma, specialized as in §4.  The extremal size of D_M
means rank Uβ = h.  Every other line splits the extension over its image. -/
theorem split_restriction (h : IsPGroup p P) (hm : NormalMax p M)
    (ht : Line p M N) (he : Nat.log p (Nat.card (D M)) = Nat.log p (Nat.card M)) :
    FreeOff p M N := by sorry

theorem large_data (e : Edge p P) (hm : NormalMax p M) (hc : C M ≠ M) :
    ∃ N, LargeData p M N := by
  obtain ⟨N, ht, hd⟩ := central_line e hm hc
  exact ⟨N, hm, hc, ht, hd, split_restriction e.src hm ht
    (hd.2.trans (e.eq.trans hm.1.2.symm))⟩

/-- Lp5b §4: the realizers for a competing normal maximum force r ≤ 1;
in the large case freeness and the cyclic norm also exclude that competition. -/
theorem unique_normal (e : Edge p P) (hu : Rule p P) (hm : NormalMax p M)
    (ht : 2 ≤ r p P ∨ ∃ N, LargeData p M N) :
    ∀ B : Subgroup P, NormalMax p B → B = M := by sorry

theorem characteristic_max (e : Edge p P) (hm : NormalMax p M)
    (ht : 2 ≤ r p P ∨ ∃ N, LargeData p M N) : M.Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro f
  exact unique_normal e (realization e) hm ht _ ⟨maximum_map f hm.1, hm.2.map _ f.surjective⟩

/-- Lp5b §4, (5): applying realization to M⟨x⟩ rules out extra inner shifts. -/
theorem hyperplane_intersection (e : Edge p P) (hu : Rule p P) (hm : NormalMax p M)
    (hr : 2 ≤ r p P) (hc : C M = M) {B : Subgroup (MulAut P)}
    (hb : NormalMax p B) (hh : HyperplaneShifts p M B) :
    Inn P ⊓ B = I M := by sorry

omit [Finite P] in
/-- §4: characteristicity of M makes both defining conditions invariant. -/
theorem shifts_normal (hc : M.Characteristic) : (D M).Normal := by
  constructor
  intro u hu v
  have hv (w : MulAut P) {x : P} (hx : x ∈ M) : w x ∈ M :=
    characteristic_iff_le_comap.mp hc w hx
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [MulAut.mul_apply, MulAut.mul_apply, hu.1 _ (hv v⁻¹ hx), MulAut.apply_inv_self]
  · simpa only [map_mul, map_inv, MulAut.apply_inv_self, MulAut.mul_apply] using
      hv v (hu.2 (v⁻¹ x))

theorem normal_shifts (e : Edge p P) (t : LargeData p M N) : NormalMax p (D M) :=
  ⟨t.shifts, shifts_normal (characteristic_max e t.max (.inr ⟨N,t⟩))⟩

/-! ## §5. Two successive fixed-space tests and a quotient obstruction. -/

/-- Lp5b §5: lift a split line and evaluate cocycles. The conjugating
automorphism acts nontrivially on D_M but has a/p + r fixed dimensions. -/
theorem evaluation (e : Edge p P) (t : LargeData p M N) {x : P}
    (hx : x ^ p ∈ M) (hn : x ∉ N) :
    ∃ v : MulAut P, v ^ p = 1 ∧ v ∉ C (D M) ∧
      p * fixedRank p (D M) v = a p P + p * r p P ∧ 0 < r p P := by sorry

theorem single_of_free (e : Edge p P) (t : LargeData p M N)
    {B : Subgroup (MulAut P)} (t' : LargeData p (D M) B) : SingleLine p M N := by
  intro x hx
  by_contra hn
  obtain ⟨v, hv, hn', hfix, hr⟩ := evaluation e t hx hn
  have hv' : v ^ p ∈ D M := hv.symm ▸ (D M).one_mem
  have he := t'.free v hv' (fun h => hn' (t'.line.trivialAction h))
  have hf := he.trans (t.shifts.2.trans e.eq)
  exact (Nat.ne_of_gt (Nat.lt_add_of_pos_right
    (Nat.mul_pos (Fact.out : p.Prime).pos hr))) (hfix.symm.trans hf)

/-- Lp5b §5: W/J embeds in A/D_M. A minimal noncyclic subgroup
would have a noncyclic abelian image, impossible by the two uniqueness tests. -/
theorem quotient_cyclic (e : Edge p P) (t : LargeData p M N) (hs : SingleLine p M N)
    (hd : NormalMax p (D M)) {B : Subgroup (MulAut P)} (hb : Line p (D M) B)
    (hs' : SingleLine p (D M) B) : CyclicMod M := by sorry

/-- Lp5b §5: on cyclic W, a power automorphism and an inner one supply
independent order-p directions in A/D_M. -/
theorem power_obstruction (e : Edge p P) (t : LargeData p M N) (hc : M.Characteristic)
    (hw : CyclicMod M) {B : Subgroup (MulAut P)} (hb : Line p (D M) B) :
    ¬ SingleLine p (D M) B := by sorry
end Centralizers

/-- This is the only place requiring the large alternative at successive
levels.  Identify the distinguished normal maximum at each next level. -/
theorem no_large_run [Fact p.Prime] (hc : OnCycle P)
    (edges : ∀ i, Edge p (Level P i)) (i : ℕ) (hl : Large p (Level P i))
    (hl' : Large p (Level P (i+1))) (hl'' : Large p (Level P (i+2))) : False := by
  have : Finite (Level P i) := (levelCycle hc i).1
  have e := edges i
  have e' : Edge p (MulAut (Level P i)) := edges (i+1)
  have e'' : Edge p (MulAut (MulAut (Level P i))) := edges (i+2)
  obtain ⟨M, hm, hmc⟩ := hl
  obtain ⟨N, t⟩ := large_data e hm hmc
  have hm' := normal_shifts e t
  have next {Q : Type} [Group Q] [Finite Q] (f : Edge p Q) (h : Large p Q)
      {B : Subgroup Q} (hb : NormalMax p B) : ∃ J, LargeData p B J := by
    obtain ⟨B', hb', hlb⟩ := h
    have ht := large_data f hb' hlb
    rw [unique_normal f (realization f) hb' (.inr ht) B hb]
    exact ht
  obtain ⟨B, t'⟩ := next e' hl' hm'
  obtain ⟨J, t''⟩ := next e'' hl'' (normal_shifts e' t')
  have hs := single_of_free e t t'
  have hs' := single_of_free e' t' t''
  have hw := quotient_cyclic e t hs hm' t'.line hs'
  exact power_obstruction e t (characteristic_max e hm (.inr ⟨N,t⟩)) hw t'.line hs'

/-! ## §6. Orders on the elementary-centre locus. -/

/-- d(P/N) by Burnside's basis theorem. -/
def quotientRank (p : ℕ) (N : Subgroup P) := Nat.log p (N ⊔ frattini P).index

/-- Dimension of (M/S)^(P/N) via the preimage in M. -/
def b (p : ℕ) (M : Subgroup P) :=
  Nat.log p (Nat.card {x : M // ∀ y : P, y * (x : P) * y⁻¹ * (x : P)⁻¹ ∈ S p P}) - r p P

structure ProductInfo (p : ℕ) (M N : Subgroup P) : Prop where
  inter : Inn P ⊓ D M = I N
  size : p * Nat.card (Inn P ⊔ D M : Subgroup (MulAut P)) = Nat.card P
  generators : 2 ≤ quotientRank p N
  hbound : h1 p N M ≤ r p P

section Orders
variable [Finite P] [hp : Fact p.Prime] {M N : Subgroup P}

/- Only the r=1 case needs a class bound. Delay it until the centre is
elementary, so the modular exceptions disappear. -/

/-- P1 §1 / O2 §2, used in Lp5b §§1,7: a class-two group of prime
centre has strict order growth unless it is the fixed dihedral group D₈. -/
theorem class_two (e : Edge p P) (hz : zexp P = p) (hr : r p P = 1)
    (hc : Group.nilpotencyClass P ≤ 2) :
    Nat.card P < Nat.card (MulAut P) ∨ Nonempty (MulAut P ≃* P) := by sorry

/-- Lp5b §7: Müller's theorem (Singh–Garg, Arch. Math. 119 (2022)),
specialized to class at least three, avoiding both exceptions. -/
theorem muller (h : IsPGroup p P) (hc : 3 ≤ Group.nilpotencyClass P) :
    ∃ u : MulAut P, u ∉ Inn P ∧ ∀ x : P, u x * x⁻¹ ∈ frattini P := by sorry

omit [Finite P] in
theorem conj_kernel (P : Type) [Group P] :
    (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h y
    exact (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · intro h
    exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm

theorem inner_card (e : Edge p P) (hz : zexp P = p) :
    Nat.card (Inn P) * p ^ r p P = Nat.card P := by
  rw [r, log_order e.src, socle_eq hz, Inn, ← index_ker, conj_kernel, index_mul_card]

omit [Finite P] in
theorem inner_normal (P : Type) [Group P] : (Inn P).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ v
  refine ⟨v x, MulEquiv.ext fun y => ?_⟩
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_inv, map_mul, MulAut.apply_inv_self]

omit [Finite P] in
theorem relative_size {A B : Subgroup P} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ A B bot_le h

theorem socle_in_max (h : IsPGroup p P) (hm : NormalMax p M) : S p P ≤ M := by
  have : M.Normal := hm.2
  let H := M ⊔ S p P
  have hc : H ≤ C H := by
    apply sup_le _ (show S p P ≤ C H from fun _ hx => center_le_centralizer _ hx.1)
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_left.mp hy
    exact (show Commute u x from mem_centralizer_iff.mp (hm.1.1.2 hx) u hu).mul_left
      (show Commute v x from (mem_center_iff.mp hv.1 x).symm)
  have hel : Elementary p H := by
    refine ⟨?_,hc⟩
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_left.mp hy
    rw [(show Commute u v from mem_center_iff.mp hv.1 u).mul_pow, hm.1.1.1 u hu, hv.2, one_mul]
  have hr : Nat.log p (Nat.card H) ≤ a p P := le_csSup (ranks_bdd p P) ⟨H, hel, rfl⟩
  have he : M = H := eq_of_le_of_card_ge le_sup_left (by
    calc
      _ = p ^ Nat.log p (Nat.card H) := (log_order h H).symm
      _ ≤ p ^ Nat.log p (Nat.card M) := Nat.pow_le_pow_right hp.out.pos (hr.trans_eq hm.1.2.symm)
      _ = _ := log_order h M)
  exact le_sup_right.trans_eq he.symm

/-- If an elementary maximum generates modulo a proper normal J, its
one-dimensional Frattini image supplies a *single* generator modulo J. -/
theorem projection_index (h : IsPGroup p P) (ha : ProjectionBound p P)
    (hm : Maximum p M) {J : Subgroup P} [J.Normal] (hj : J ≠ ⊤) (ht : J ⊔ M = ⊤) :
    J.index = p := by
  let F := frattini P
  have hn : ¬ M ≤ F := fun he => hj (frattini_nongenerating (top_unique
    (ht.symm.trans_le (sup_le_sup_left he J))))
  obtain ⟨x,hx,hfx⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ F from hn)
  have horder := (Nat.card_zpowers x).trans (orderOf_eq_prime_iff.mpr
    ⟨hm.1.1 x hx, fun he => hfx (he.symm ▸ F.one_mem)⟩)
  have hf : F.relIndex M = p := by
    obtain ⟨k, hk⟩ := (h.to_subgroup M).exists_card_eq
    have hd := F.relIndex_dvd_card M
    rw [hk] at hd
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    have hpos : i ≠ 0 := fun he => hn (relIndex_eq_one.mp (by rw [hi,he,pow_zero]))
    have hi1 : Nat.log p (F.relIndex M) ≤ 1 := ha M hm
    rw [hi,Nat.log_pow hp.out.one_lt] at hi1
    rw [hi,show i = 1 by omega,pow_one]
  let Y := F ⊔ zpowers x
  have hfy : F ≤ Y := le_sup_left
  have hmul := relIndex_inf_mul_relIndex F Y M
  rw [inf_of_le_left hfy,hf] at hmul
  have hmy : M ≤ Y := by
    rcases (Nat.dvd_prime hp.out).mp (dvd_of_mul_left_eq _ hmul) with he | he
    · exact relIndex_eq_one.mp he
    · rw [he] at hmul
      have hy : Y ⊓ M ≤ F := relIndex_eq_one.mp
        (Nat.eq_of_mul_eq_mul_right hp.out.pos (hmul.trans (one_mul p).symm))
      exact (hfx (hy ⟨(show zpowers x ≤ Y from le_sup_right) (mem_zpowers _),hx⟩)).elim
  have hgen : J ⊔ zpowers x = ⊤ := by
    apply frattini_nongenerating
    apply top_unique
    rw [← ht]
    exact sup_le (le_sup_left.trans le_sup_left)
      (hmy.trans (sup_le le_sup_right (le_sup_right.trans le_sup_left)))
  have hi := J.relIndex_dvd_card (zpowers x)
  rw [← relIndex_sup_left, hgen, relIndex_top_right, horder] at hi
  exact ((Nat.dvd_prime hp.out).mp hi).resolve_left (fun h1 => hj (index_eq_one.mp h1))

omit [Finite P] in
theorem prime_coatom {J : Subgroup P} (hi : J.index = p) : IsCoatom J := by
  refine ⟨fun he => hp.out.ne_one (hi.symm.trans (index_eq_one.mpr he)), ?_⟩
  intro H hH
  have hm := (relIndex_mul_index hH.le).trans hi
  rcases (Nat.dvd_prime hp.out).mp (dvd_of_mul_left_eq _ hm) with he | he
  · exact index_eq_one.mp he
  · rw [he] at hm
    exact (hH.not_ge (relIndex_eq_one.mp
      (Nat.eq_of_mul_eq_mul_right hp.out.pos (hm.trans (one_mul p).symm)))).elim

theorem prime_centre_order (e : Edge p P) (hz : zexp P = p) (hr : r p P = 1) :
    Nat.card P ≤ Nat.card (MulAut P) := by
  by_cases hc : Group.nilpotencyClass P ≤ 2
  · rcases class_two e hz hr hc with hgt | heq
    · exact hgt.le
    · obtain ⟨f⟩ := heq
      exact (Nat.card_congr f.toEquiv).symm.le
  obtain ⟨u,hu,_⟩ := muller e.src (by omega)
  have hi : (Inn P).index ≠ 1 := fun h => hu (by rw [index_eq_one.mp h]; trivial)
  have hdiv := (Inn P).index_dvd_card
  obtain ⟨n,hn⟩ := e.dst.exists_card_eq
  rw [hn] at hdiv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdiv
  have hle : p ≤ (Inn P).index := by
    have hk0 : k ≠ 0 := fun h => hi (by rw [hk,h,pow_zero])
    rw [hk]
    exact Nat.le_self_pow hk0 _
  rw [← inner_card e hz, hr, pow_one]
  exact (Nat.mul_le_mul_left _ hle).trans_eq (Inn P).card_mul_index

/-- Lp5b §6, C = M: (5) gives |I_P B| = |P|; equality of orders
would project the maximum B onto an elementary quotient of rank r ≥ 2. -/
theorem small_growth (e : Edge p P) (hz : zexp P = p) (hr : 2 ≤ r p P)
    (hm : NormalMax p M) (hc : C M = M) {B : Subgroup (MulAut P)}
    (hb : NormalMax p B) (hi : Inn P ⊓ B = I M) (ha : ProjectionBound p (MulAut P)) :
    Nat.card P < Nat.card (MulAut P) := by
  have : (Inn P).Normal := inner_normal P
  have hzm : center P ≤ M := (center_le_centralizer (M : Set P)).trans_eq hc
  have hmcard : Nat.card M = Nat.card B := by
    exact (log_order e.src M).symm.trans ((congrArg (fun i => p ^ i)
      (hm.1.2.trans (hb.1.2.trans e.eq).symm)).trans (log_order e.dst B))
  have him := relative_size hzm
  rw [← conj_kernel P, relIndex_ker, conj_kernel, hmcard] at him
  have hbig := relative_size (show Inn P ⊓ B ≤ B from inf_le_right)
  rw [inf_relIndex_right, hi] at hbig
  have hrank : (Inn P).relIndex B = p ^ r p P := by
    rw [r,log_order e.src,socle_eq hz]
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I M))
      (hbig.trans (him.symm.trans (Nat.mul_comm _ _)))
  have ht : Inn P ⊔ B ≠ ⊤ := by
    intro hfull
    have hin : Inn P ≠ ⊤ := by
      intro h
      rw [h,relIndex_top_left] at hrank
      exact (Nat.one_lt_pow (show r p P ≠ 0 by omega) hp.out.one_lt).ne hrank
    have hi' := projection_index e.dst ha hb.1 hin hfull
    rw [← relIndex_sup_left, hfull, relIndex_top_right, hi'] at hrank
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt |>.mpr
      (show 1 < r p P by omega)).ne (by rw [pow_one]; exact hrank)
  have hs := relative_size (show Inn P ≤ Inn P ⊔ B from le_sup_left)
  rw [relIndex_sup_left,hrank,inner_card e hz] at hs
  rw [hs]
  exact lt_of_le_of_ne (card_le_card_group _) fun he =>
    ht (eq_of_le_of_card_ge le_top ((card_le_card_group _).trans_eq he.symm))

/-- Lp5b §§4,6, (4),(6): J=T gives the intersection and product order;
the nonzero inflated cocycle I_N/I_M prevents V=P/N from being cyclic. -/
theorem large_product (e : Edge p P) (hz : zexp P = p) (hr : 2 ≤ r p P)
    (t : LargeData p M N) : ProductInfo p M N := by sorry

/-- Lp5b §6: in the full-product case (2) forces r=2 and the quotient
character induces an extending hyperplane of D_M with kernel I_N. -/
theorem drop_character (e : Edge p P) (hz : zexp P = p) (hr : 2 ≤ r p P)
    (t : LargeData p M N) (hi : ProductInfo p M N) (ht : Inn P ⊔ D M = ⊤)
    (ha : ProjectionBound p (MulAut P)) (hs : S p (MulAut P) ≤ frattini (MulAut P)) :
    r p P = 2 ∧ ExtKernel p (D M) (I N) := by
  have : (Inn P).Normal := inner_normal P
  have hsiz := hi.size
  rw [ht,card_top, ← inner_card e hz, ← (Inn P).card_mul_index, mul_left_comm] at hsiz
  have he := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Inn P)) hsiz
  have hn : Inn P ≠ ⊤ := by
    intro h
    rw [index_eq_one.mpr h,mul_one] at he
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt |>.mpr
      (show 1 < r p P by omega)).ne (by rw [pow_one]; exact he)
  have ho := projection_index e.dst ha t.shifts hn ht
  rw [ho,← sq] at he
  refine ⟨(Nat.pow_right_injective hp.out.one_lt he).symm, ?_, ?_, ?_⟩
  · rw [← hi.inter]
    exact le_inf (hs.trans (frattini_le_coatom (prime_coatom ho))) (socle_in_max e.dst (normal_shifts e t))
  · rw [← hi.inter,inf_relIndex_right,← relIndex_sup_left,ht,relIndex_top_right,ho]
  · exact ⟨Inn P, inferInstance, ho, hi.inter.symm.trans (inf_comm _ _)⟩

/-- Lp5b §6: exact sequences S→M→F and F→I_N→k, with j=h and
dim H²(V,k) ≥ d(V), give the two bounds on b. -/
theorem drop_cohomology (e : Edge p P) (hz : zexp P = p) (hr : r p P = 2)
    (t : LargeData p M N) (hi : ProductInfo p M N) (ht : Inn P ⊔ D M = ⊤)
    (hd : NormalMax p (D M)) (hk : ExtKernel p (D M) (I N)) :
    r p P * quotientRank p N ≤ b p M + h1 p N M ∧ b p M ≤ h1 p (D M) (I N) + 1 := by sorry

/-- Lp5b §6: equality makes the map from H¹(V,S) onto. Inflation then
gives a central order-p shift outside Inn, hence an abelian direct factor. -/
theorem drop_factor (e : Edge p P) (hz : zexp P = p) (hr : r p P = 2)
    (t : LargeData p M N) (hi : ProductInfo p M N) (ht : Inn P ⊔ D M = ⊤)
    (hh : h1 p N M = r p P) (hb : b p M + h1 p N M = r p P * quotientRank p N) :
    AbelianFactor (MulAut P) := by sorry

theorem full_of_drop (e : Edge p P) {J : Subgroup (MulAut P)}
    (hs : p * Nat.card J = Nat.card P) (hdrop : Nat.card (MulAut P) < Nat.card P) :
    J = ⊤ := by
  obtain ⟨i, hi⟩ := e.dst.exists_card_eq
  obtain ⟨j, hj⟩ := (e.dst.to_subgroup J).exists_card_eq
  have hlt : p ^ i < p ^ (j + 1) := by rw [pow_succ', ← hi, ← hj, hs]; exact hdrop
  have hij := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
  apply eq_of_le_of_card_ge le_top
  exact (card_le_card_group _).trans (by rw [hi,hj]; exact Nat.pow_le_pow_right hp.out.pos (by omega))

/-- The next edge is used here, not inside any leaf: in particular the
patched extension estimate is invoked only after rank equality at A. -/
theorem no_large_drop (e : Edge p P) (e' : Edge p (MulAut P)) (hz : zexp P = p)
    (hr : 2 ≤ r p P) (t : LargeData p M N) : Nat.card P ≤ Nat.card (MulAut P) := by
  by_contra! hdrop
  have hi := large_product e hz hr t
  have ht := full_of_drop e hi.size hdrop
  obtain ⟨hr2, hk⟩ := drop_character e hz hr t hi ht (bounds e').2 (socle e')
  have hd := normal_shifts e t
  have hue := extending_character e' _ _ hd hk
  obtain ⟨hlo, hhi⟩ := drop_cohomology e hz hr2 t hi ht hd hk
  have hdv := hi.generators
  have hh := hi.hbound
  rw [hr2] at hlo
  apply no_factor e'
  exact drop_factor e hz hr2 t hi ht (by omega) (by rw [hr2]; omega)

theorem strict_small (e : Edge p P) (e' : Edge p (MulAut P)) (hz : zexp P = p)
    (hr : 2 ≤ r p P) (hm : NormalMax p M) (hc : C M = M) :
    Nat.card P < Nat.card (MulAut P) := by
  obtain ⟨B, hb, hh⟩ := hyperplane_construction e (bounds e).1 hm (characteristic_max e hm (.inl hr))
  have hi := hyperplane_intersection e (realization e) hm hr hc hb hh
  exact small_growth e hz hr hm hc hb hi (bounds e').2

theorem no_drop (e : Edge p P) (e' : Edge p (MulAut P)) (hz : zexp P = p)
    (hn : ¬ IsCyclic P) (hm : NormalMax p M) : Nat.card P ≤ Nat.card (MulAut P) := by
  have hr := r_pos e.src hn hz
  by_cases h : r p P = 1
  · exact prime_centre_order e hz h
  have hr2 : 2 ≤ r p P := by omega
  by_cases hc : C M = M
  · exact (strict_small e e' hz hr2 hm hc).le
  obtain ⟨N,t⟩ := large_data e hm hc
  exact no_large_drop e e' hz hr2 t

/-! ## §7. The two mechanisms increasing or preserving central rank. -/

/-- Lp5b §7, P1 §1: if |Out P|=p and its generator fixes P/Φ,
the d(P) independent shifts into the prime centre are central in Aut P. -/
theorem central_shifts (e : Edge p P) (hz : zexp P = p) (hr : r p P = 1)
    (hs : S p P ≤ frattini P) (ho : Nat.card (MulAut P) = Nat.card P)
    {u : MulAut P} (hu : u ∉ Inn P) (hf : ∀ x : P, u x * x⁻¹ ∈ frattini P) :
    2 ≤ r p (MulAut P) := by sorry

/-- Lp5b §7: the cyclic order-p action on Hom(W/Φ(W),S) has at least
min(d(W),r) fixed dimensions by the unipotent Jordan-block bound. -/
theorem jordan (e : Edge p P) (hz : zexp P = p) (hr : 2 ≤ r p P)
    (t : LargeData p M N) (hc : M.Characteristic) (hi : ProductInfo p M N)
    (ho : Nat.card (MulAut P) = Nat.card P) :
    min (quotientRank p N) (r p P) ≤ r p (MulAut P) := by sorry

theorem force_large (e : Edge p P) (e' : Edge p (MulAut P)) (hz : zexp P = p)
    (hr : 2 ≤ r p P) (hm : NormalMax p M) (ho : Nat.card (MulAut P) = Nat.card P) :
    C M ≠ M := fun hc => (strict_small e e' hz hr hm hc).ne ho.symm

theorem next_rank (hc : OnCycle P) (e : Edge p P) (e' : Edge p (MulAut P))
    (hz : zexp P = p) (hm : NormalMax p M) (ho : Nat.card (MulAut P) = Nat.card P) :
    2 ≤ r p (MulAut P) := by
  have hpos := r_pos e.src (cycle_noncyclic hc) hz
  by_cases hr : r p P = 1
  · have hcl : 3 ≤ Group.nilpotencyClass P := by
      by_contra! hcl
      rcases class_two e hz hr (by omega) with hgt | heq
      · exact hgt.ne ho.symm
      · obtain ⟨f⟩ := heq
        exact hc.2.1.false f
    obtain ⟨u,hu,hf⟩ := muller e.src hcl
    exact central_shifts e hz hr (socle e) ho hu hf
  have hr2 : 2 ≤ r p P := by omega
  obtain ⟨N,t⟩ := large_data e hm (force_large e e' hz hr2 hm ho)
  have hi := large_product e hz hr2 t
  exact (le_min hi.generators hr2).trans
    (jordan e hz hr2 t (characteristic_max e hm (.inl hr2)) hi ho)
end Orders

/-! ## Assembly. No local hypothesis below assumes anything about a return. -/

theorem finish [Fact p.Prime] (hc : OnCycle P) (h : IsPGroup p P) : False := by
  have finite (i : ℕ) : Finite (Level P i) := (levelCycle hc i).1
  have primary := level_primary hc h
  have exps (i : ℕ) := centre_exponent (primary i) (primary (i+1)) (cycle_noncyclic (levelCycle hc i))
  have ce := constant hc zexp (fun e => Monoid.exponent_eq_of_mulEquiv (centerCongr e))
    (.inr (antitone_nat_of_succ_le (fun i => (exps i).1)))
  have nonab (i : ℕ) : ¬ IsMulCommutative (Level P i) :=
    fun ha => ((exps i).2 ha).ne ((ce (i+1)).trans (ce i).symm)
  have ra := constant hc (a p) (a_congr p)
    (.inl (monotone_nat_of_le_succ (fun i => rank_mono (primary i) (nonab i))))
  have edge (i : ℕ) : Edge p (Level P i) :=
    ⟨primary i, primary (i+1), nonab i, (ra (i+1)).trans (ra i).symm⟩
  have cq := constant hc (q p) (q_congr p)
    (.inr (antitone_nat_of_succ_le (fun i => (potential (edge i)).trans (Nat.sub_le _ _))))
  have normal (i : ℕ) : ∃ M : Subgroup (Level P i), NormalMax p M := by
    apply normal_of_zero (primary i)
    have hle : q p (Level P i) ≤ q p (Level P i) - 1 :=
      ((cq i).trans (cq (i+1)).symm).trans_le (potential (edge i))
    omega
  have ze : zexp P = p := by
    by_contra hn
    have all (i : ℕ) : Large p (Level P i) := by
      obtain ⟨M,hm⟩ := normal i
      exact ⟨M, hm, fun hcm => hn ((ce i).symm.trans
        (small_centre (primary i) (cycle_noncyclic (levelCycle hc i)) hm.1 hcm))⟩
    exact no_large_run hc edge 0 (all 0) (all 1) (all 2)
  have elem (i : ℕ) := (ce i).trans ze
  have co := constant hc (fun X => Nat.card X) (fun e => Nat.card_congr e.toEquiv)
    (.inl (monotone_nat_of_le_succ (by
      intro i
      obtain ⟨M,hm⟩ := normal i
      exact no_drop (edge i) (edge (i+1)) (elem i) (cycle_noncyclic (levelCycle hc i)) hm)))
  have same (i : ℕ) : Nat.card (MulAut (Level P i)) = Nat.card (Level P i) :=
    (co (i+1)).trans (co i).symm
  have large (i : ℕ) : Large p (Level P (i+1)) := by
    obtain ⟨M,hm⟩ := normal i
    have hr := next_rank (levelCycle hc i) (edge i) (edge (i+1)) (elem i) hm (same i)
    obtain ⟨B,hb⟩ := normal (i+1)
    exact ⟨B,hb,force_large (edge (i+1)) (edge (i+2)) (elem (i+1)) hr hb (same (i+1))⟩
  exact no_large_run hc edge 1 (large 0) (large 1) (large 2)

end
end PG

theorem pgroup_cycle_false (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hG : OnCycle G)
    (h : IsPGroup p G) : False := by
  have : Fact p.Prime := ⟨hp⟩
  exact PG.finish hG h

end MO27861Skel
