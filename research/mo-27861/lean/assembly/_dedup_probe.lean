import Mathlib

/-!
# Periodic automorphism towers

Source: https://mathoverflow.net/questions/27861/periodic-automorphism-towers
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Question (the one asked on the page): does there exist a finite group `G` such that
`Aut(G) ≇ G` but `Aut⁽ⁿ⁾(G) ≅ G` for some `n ≥ 2`? `main` states the existence.

Encoding: `Aut⁽⁰⁾(G) = G`, `Aut⁽ⁿ⁺¹⁾(G) = Aut(Aut⁽ⁿ⁾(G))` with Mathlib's `MulAut`; the tower is
a sequence of groups packaged as `Σ H : Type, Group H`.
-/

namespace OMA.S_mo_27861

/-- The automorphism tower of `G`. -/
def tower (G : Type) [Group G] : ℕ → Σ H : Type, Group H
  | 0 => ⟨G, inferInstance⟩
  | (n + 1) =>
    letI := (tower G n).2
    ⟨MulAut (tower G n).1, inferInstance⟩

/-- Existence of a finite group with a nontrivially periodic automorphism tower. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsEmpty (MulAut G ≃* G) ∧
      ∃ n : ℕ, 2 ≤ n ∧
        letI := (tower G n).2
        Nonempty ((tower G n).1 ≃* G) := by
  sorry

end OMA.S_mo_27861

/-!
# mo-27861: no finite group has a nonconstant periodic automorphism tower

`OMA.disproof`: there is no finite `G` with `Aut G ≇ G` and `Aut⁽ⁿ⁾ G ≅ G` for some `n ≥ 2`.

Proof outline (all steps proved below):
* reduction of a cycle member to the nilpotent, all-direct (complete × nilpotent), twisted and
  non-direct cases, each reduced to a finite `p`-group on a cycle;
* `pgroup_cycle_false`: no finite `p`-group lies on an automorphism-tower cycle, via monotone
  invariants (elementary-abelian rank, centre exponent, normal-maximum counts) along `P → Aut P → …`
  that must be constant on a cycle, and a case analysis on equality edges.
-/


namespace MO27861Skel
open OMA.S_mo_27861
def OnCycle (G : Type) [Group G] : Prop :=
  Finite G ∧ IsEmpty (MulAut G ≃* G) ∧
    ∃ n : ℕ, 2 ≤ n ∧
      letI := (tower G n).2
      Nonempty ((tower G n).1 ≃* G)
def IsCompleteGroup (K : Type) [Group K] : Prop :=
  Subgroup.center K = ⊥ ∧ Function.Surjective (MulAut.conj : K →* MulAut K)
def DirectShape (G K N : Type) [Group G] [Group K] [Group N] : Prop :=
  Nonempty (G ≃* K × N) ∧ IsCompleteGroup K ∧ Group.IsNilpotent N
namespace PG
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
end NilReduction
open Subgroup
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1
noncomputable def eaRank (p : ℕ) (P : Type) [Group P] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}
def IsMaximum (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsElemAb p M ∧ Nat.card M = p ^ eaRank p P
noncomputable def maxCost (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  Nat.log p (Nat.card ↥⁅normalClosure (M : Set P), normalClosure (M : Set P)⁆)
noncomputable def qInv (p : ℕ) (P : Type) [Group P] : ℕ :=
  sInf {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c}
noncomputable def zExp (P : Type) [Group P] : ℕ := Monoid.exponent (center P)
noncomputable def sCard (p : ℕ) (P : Type) [Group P] : ℕ :=
  Nat.card {z : P // z ∈ center P ∧ z ^ p = 1}
def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1
def SLeFrat (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ z ∈ center P, z ^ p = 1 → z ∈ frattini P
def IsNormalMax (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsMaximum p M ∧ M.Normal
def BigCent (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, IsNormalMax p M ∧ M < centralizer (M : Set P)
def UniqAbove (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsNormalMax p M → M < centralizer (M : Set P) →
    ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M
def Edge (p : ℕ) (P : Type) [Group P] : Prop :=
  IsPGroup p P ∧ IsPGroup p (MulAut P) ∧ ¬ IsMulCommutative P ∧ eaRank p (MulAut P) = eaRank p P
section Proved_aut_noncomm
namespace OppositeShears
theorem cyclic_pi {ι : Type} [Fintype ι] (A : ι → Type)
    [∀ i, Group (A i)] [∀ i, Finite (A i)] [∀ i, IsCyclic (A i)]
    (cop : Pairwise fun i j => Nat.Coprime (Nat.card (A i)) (Nat.card (A j))) :
    IsCyclic (∀ i, A i) := by
  classical
  choose x hx using fun i => IsCyclic.exists_ofOrder_eq_natCard (α := A i)
  apply isCyclic_of_orderOf_eq_card x
  apply Nat.dvd_antisymm (orderOf_dvd_natCard x)
  rw [Nat.card_pi]
  suffices ∀ s : Finset ι, (∏ i ∈ s, Nat.card (A i)) ∣ orderOf x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop : Nat.Coprime (Nat.card (A i)) (∏ j ∈ s, Nat.card (A j)) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => cop (fun e => hi (e.symm ▸ hj))
    apply hcop.mul_dvd_of_dvd_of_dvd _ ih
    rw [← hx i]
    exact orderOf_map_dvd (Pi.evalMonoidHom A i) x
theorem maps (A B : Type) [Group A] [Group B] [Finite B]
    [IsCyclic A] [IsCyclic B] (hn : 1 < Nat.card A) (hd : Nat.card A ∣ Nat.card B) :
    ∃ (f : B →* A) (g : A →* B) (b : B), g (f b) ≠ 1 := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := B)
  rw [← orderOf_eq_card_of_forall_mem_zpowers ha] at hn hd
  rw [← orderOf_eq_card_of_forall_mem_zpowers hb] at hd
  have ht := orderOf_pow_orderOf_div (orderOf_pos b).ne' hd
  refine ⟨monoidHomOfForallMemZpowers hb hd, monoidHomOfForallMemZpowers ha ht.dvd, b, ?_⟩
  rw [monoidHomOfForallMemZpowers_apply_gen, monoidHomOfForallMemZpowers_apply_gen,
    Ne, ← orderOf_eq_one_iff, ht]
  exact hn.ne'
theorem noncomm {ι : Type} (A : ι → Type) [∀ i, CommGroup (A i)]
    {i j : ι} (hij : i ≠ j) (f : A j →* A i) (g : A i →* A j)
    (b : A j) (hb : g (f b) ≠ 1) : ¬ IsMulCommutative (MulAut (∀ i, A i)) := by
  classical
  let shear (k l : ι) (hne : k ≠ l) (u : A l →* A k) : MulAut (∀ i, A i) :=
    { toFun := fun x => x * Pi.mulSingle k (u (x l))
      invFun := fun x => x / Pi.mulSingle k (u (x l))
      left_inv := by intro x; simp [Pi.mulSingle_eq_of_ne hne.symm]
      right_inv := by intro x; simp [Pi.mulSingle_eq_of_ne hne.symm]
      map_mul' := by intro x y; rw [Pi.mul_apply, map_mul, Pi.mulSingle_mul, mul_mul_mul_comm] }
  intro hc
  have he := hc.is_comm.comm (shear j i hij.symm g) (shear i j hij f)
  have h := congrArg (fun u : MulAut (∀ i, A i) => u (Pi.mulSingle j b) j) he
  apply hb
  simpa [MulAut.mul_apply, shear, Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hij.symm]
    using h
end OppositeShears
theorem aut_noncomm {X : Type} [Group X] [Finite X] (hc : IsMulCommutative X) (hn : ¬ IsCyclic X) :
    ¬ IsMulCommutative (MulAut X) := by
  classical
  intro ha
  let : CommGroup X := { ‹Group X› with mul_comm := hc.is_comm.comm }
  obtain ⟨ι, _, p, hp, n, ⟨d⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive X)
  let A (i : ι) := Multiplicative (ZMod (p i ^ n i))
  let e : X ≃* (∀ i, A i) := MulEquiv.toAdditive.symm <|
    d.trans ((DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight)
  have hcomm : IsMulCommutative (MulAut (∀ i, A i)) := by
    apply isMulCommutative_iff.mpr
    intro a b
    apply (MulAut.congr e.symm).injective
    rw [map_mul, map_mul, ha.is_comm.comm]
  have card (i : ι) : Nat.card (A i) = p i ^ n i := Nat.card_zmod _
  have fin (i : ι) : Finite (A i) :=
    (Nat.card_pos_iff.mp (show 0 < Nat.card (A i) by rw [card]; exact pow_pos (hp i).pos _)).2
  have excl (i j : ι) (hij : i ≠ j) (he : p i = p j) (hi : n i ≠ 0) (hle : n i ≤ n j) :
      False := by
    have hn' : 1 < Nat.card (A i) := by rw [card]; exact one_lt_pow₀ (hp i).one_lt hi
    have hd : Nat.card (A i) ∣ Nat.card (A j) := by
      rw [card, card, he]
      exact pow_dvd_pow _ hle
    obtain ⟨f,g,b,hb⟩ := OppositeShears.maps _ _ hn' hd
    exact OppositeShears.noncomm A hij f g b hb hcomm
  apply hn
  apply e.isCyclic.mpr
  apply OppositeShears.cyclic_pi A
  intro i j hij
  rw [card, card]
  by_cases he : p i = p j
  · by_cases hi : n i = 0
    · simp [hi]
    by_cases hj : n j = 0
    · simp [hj]
    exact ((le_total (n i) (n j)).elim (excl i j hij he hi) (excl j i hij.symm he.symm hj)).elim
  exact Nat.coprime_pow_primes _ _ (hp i) (hp j) he
end Proved_aut_noncomm
section Proved_split_central
variable {p : ℕ} {P : Type} [Group P]
private lemma split_central_disjoint [Finite P] (hp : p.Prime) {z : P} (hzp : z ^ p = 1)
    {H : Subgroup P} (hzH : z ∉ H) : Disjoint H (zpowers z) := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : z ≠ 1 := fun h => hzH (h ▸ one_mem _)
  have hcard := (Nat.card_zpowers z).trans (orderOf_eq_prime hzp hz1)
  have hle : H ⊓ zpowers z ≤ zpowers z := inf_le_right
  have hdvd := card_dvd_of_le hle
  rw [hcard, Nat.dvd_prime hp] at hdvd
  rcases hdvd with h | h
  · exact disjoint_iff.mpr (eq_bot_of_card_eq _ h)
  · have heq := eq_of_le_of_card_ge hle (hcard.trans h.symm).le
    have hz : z ∈ H ⊓ zpowers z := heq.symm ▸ mem_zpowers z
    exact (hzH hz.1).elim
theorem split_central [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {z : P} (hz : z ∈ center P)
    (hzp : z ^ p = 1) (hzf : z ∉ frattini P) : ∃ H : Subgroup P, Nonempty (P ≃* H × zpowers z) := by
  have hex : ∃ H : Subgroup P, IsCoatom H ∧ z ∉ H := by
    by_contra h
    apply hzf
    refine mem_iInf.mpr fun H => mem_iInf.mpr fun hH => ?_
    by_contra hzH
    exact h ⟨H, hH, hzH⟩
  obtain ⟨H, hH, hzH⟩ := hex
  have hcomm : ∀ x y, Commute (H.subtype x) ((zpowers z).subtype y) :=
    fun x y => mem_center_iff.mp (zpowers_le.mpr hz y.property) x
  let f := H.subtype.noncommCoprod (zpowers z).subtype hcomm
  refine ⟨H, ⟨(MulEquiv.ofBijective f ⟨mul_injective_of_disjoint
    (split_central_disjoint hp hzp hzH), ?_⟩).symm⟩⟩
  apply MonoidHom.range_eq_top.mp
  refine (MonoidHom.noncommCoprod_range _ _ hcomm).trans ?_
  rw [range_subtype, range_subtype]
  exact hH.2 _ ⟨le_sup_left, fun h => hzH (h (mem_sup_right (mem_zpowers z)))⟩
end Proved_split_central
section Proved_normal_max_of_q_zero
variable {p : ℕ} {P : Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp : p.Prime) :
    ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P := by
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨H, hH⟩ := Nat.sSup_mem hs (rankSet_bddAbove hp)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c})
    ⟨maxCost p H, H, hH, rfl⟩
private lemma elemAb_normalClosure_of_cost_zero [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hM : IsElemAb p M) (hc : maxCost p M = 0) :
    IsElemAb p (normalClosure (M : Set P)) := by
  have : Fact p.Prime := ⟨hp⟩
  let N := normalClosure (M : Set P)
  have hbot : ⁅N, N⁆ = ⊥ := by
    obtain ⟨k, hk⟩ := (hP.to_subgroup ⁅N, N⁆).exists_card_eq
    change Nat.log p (Nat.card ↥⁅N, N⁆) = 0 at hc
    rw [hk, Nat.log_pow hp.one_lt] at hc
    exact eq_bot_of_card_eq _ (by rw [hk, hc, pow_zero])
  have comm (x : P) (hx : x ∈ N) (y : P) (hy : y ∈ N) : Commute x y := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact mem_bot.mp (hbot ▸ commutator_mem_commutator hx hy)
  refine ⟨comm, ?_⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    exact isConj_one_right.mp (hM.2 a ha ▸ hax.pow p)
  | one => exact one_pow _
  | mul x y hx hy ix iy => rw [(comm x hx y hy).mul_pow, ix, iy, one_mul]
  | inv x _ ix => rw [inv_pow, ix, inv_one]
theorem normal_max_of_q_zero [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hq : qInv p P = 0) :
    ∃ M : Subgroup P, IsNormalMax p M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hM, hc⟩ := qInv_attained (P := P) hp
  let N := normalClosure (M : Set P)
  have hN : IsElemAb p N := elemAb_normalClosure_of_cost_zero hp hP hM.1 (hc.trans hq)
  obtain ⟨k, hk⟩ := (hP.to_subgroup N).exists_card_eq
  have hle : k ≤ eaRank p P := le_csSup (rankSet_bddAbove (P := P) hp) ⟨N, hN, hk⟩
  have heq : M = N := eq_of_le_of_card_ge le_normalClosure (by
    rw [hk, hM.2]
    exact pow_le_pow_right₀ hp.one_lt.le hle)
  refine ⟨M, hM, ?_⟩
  rw [heq]
  infer_instance
end Proved_normal_max_of_q_zero
section Proved_zexp_step
namespace ZExpStep
variable {G H : Type} [Group G] [Group H]
variable {p : ℕ} [hp : Fact p.Prime] [Finite G]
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
lemma fixesLine (hA : IsPGroup p (MulAut G)) (a : MulAut G) (D : Subgroup G)
    (hd : Nat.card D = p) (hs : D.map a.toMonoidHom = D) (z : D) : a z = z := by
  let b : MulAut D := (a.subgroupMap D).trans (MulEquiv.subgroupCongr hs)
  have act (n : ℕ) (x : D) : ((b ^ n) x : G) = (a ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ih]
      rfl
  obtain ⟨k, hk⟩ := hA a
  have hb : b ^ p ^ k = 1 := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rw [act, hk]
    rfl
  have : IsCyclic D := isCyclic_of_prime_card hd
  have cop : p.Coprime (Nat.card (MulAut D)) := by
    rw [IsCyclic.card_mulAut, hd, Nat.totient_prime hp.out,
      Nat.coprime_self_sub_right hp.out.one_lt.le]
    exact Nat.coprime_one_right p
  have he : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (cop.pow_left k) (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_natCard b))
  exact congrArg Subtype.val (DFunLike.congr_fun he z)
lemma fixesTorsion (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G))
    (hn : ¬ IsCyclic G) (a : MulAut G) (ha : a ∈ center (MulAut G))
    {z : G} (hc : z ∈ center G) (hz : z ^ p = 1) : a z = z := by
  by_cases hz1 : z = 1
  · rw [hz1, map_one]
  let D := zpowers z
  have hd : Nat.card D = p := (Nat.card_zpowers z).trans (orderOf_eq_prime hz hz1)
  have hdc : D ≤ center G := zpowers_le.mpr hc
  have : D.Normal := by
    constructor
    intro y hy w
    rw [mem_center_iff.mp (hdc hy) w, mul_assoc, mul_inv_cancel, mul_one]
    exact hy
  have : Nontrivial (G ⧸ D) := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨z, QuotientGroup.subgroup_eq_top_of_subsingleton D h⟩)
  obtain ⟨u, hu⟩ := primeQuotient (hG.to_quotient D) hd
  let v := u.comp (QuotientGroup.mk' D)
  let f := D.subtype.comp v
  have fmem (x : G) : f x ∈ D := (v x).property
  have fk (x : G) : f (f x) = 1 := by
    have hx : QuotientGroup.mk' D (f x) = 1 := (QuotientGroup.eq_one_iff _).mpr (fmem x)
    change D.subtype (u (QuotientGroup.mk' D (f x))) = 1
    rw [hx, map_one, map_one]
  obtain ⟨b, _, hbx⟩ := shear f (fun x => hdc (fmem x)) fk
    (p := p) (fun x => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (fmem x)).trans (orderOf_dvd_of_pow_eq_one hz)))
  have hs : D.map a.toMonoidHom ≤ D := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := (hu.comp (QuotientGroup.mk'_surjective D)) ⟨y, hy⟩
    have hx' : f x = y := congrArg Subtype.val hx
    have eq := DFunLike.congr_fun (mem_center_iff.mp ha b).symm x
    simp only [MulAut.mul_apply, hbx, map_mul, mul_right_inj, hx'] at eq
    change a y ∈ D
    rw [eq]
    exact fmem _
  exact fixesLine hA a D hd
    (eq_of_le_of_card_ge hs (Nat.card_congr (a.subgroupMap D).toEquiv).le) ⟨z, mem_zpowers _⟩
omit hp [Finite G] in
lemma displacement (a : MulAut G) (ha : a ∈ center (MulAut G)) (x : G) :
    x⁻¹ * a x ∈ center G := by
  have ce : MulAut.conj (a x) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    obtain ⟨w, rfl⟩ := a.surjective y
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun (mem_center_iff.mp ha (MulAut.conj x)).symm w
  have one : MulAut.conj (x⁻¹ * a x) = 1 := by rw [map_mul, map_inv, ce, inv_mul_cancel]
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show (x⁻¹ * a x) * y * (x⁻¹ * a x)⁻¹ = y from
      DFunLike.congr_fun one y)).symm
omit hp [Finite G] in
lemma displacementPow (a : MulAut G) (ha : a ∈ center (MulAut G)) (x : G) (k : ℕ) :
    a (x ^ k) = x ^ k * (x⁻¹ * a x) ^ k := by
  have h : Commute x (x⁻¹ * a x) := mem_center_iff.mp (displacement a ha x) x
  rw [map_pow, ← h.mul_pow, mul_inv_cancel_left]
omit hp [Finite G] in
lemma fixesPow (n : ℕ) (a : MulAut G) (ha : a ∈ center (MulAut G))
    (hf : ∀ z ∈ center G, z ^ p = 1 → a z = z) (x : G)
    (hx : (x⁻¹ * a x) ^ p ^ n = 1) : (a ^ p ^ n) x = x := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, pow_one, inv_mul_eq_one] at hx
    rw [pow_zero, pow_one, ← hx]
  | succ n ih =>
    rw [pow_succ, pow_mul] at hx
    have hd := hf _ ((center G).pow_mem (displacement a ha x) (p ^ n)) hx
    have he := autPow a (displacementPow a ha x (p ^ n)) hd p
    rw [hx, mul_one] at he
    have hap := (center (MulAut G)).pow_mem ha p
    rw [pow_succ', pow_mul]
    apply ih (a ^ p) hap
    · intro z hz hzp
      have hz' : a z = z * 1 := by rw [hf z hz hzp, mul_one]
      simpa using autPow a hz' (map_one a) p
    · rw [displacementPow _ hap x (p ^ n), mul_eq_left] at he
      exact he
lemma bound (hG : IsPGroup p G) (hA : IsPGroup p (MulAut G)) (hn : ¬ IsCyclic G)
    (n : ℕ) (h : ∀ a ∈ center (MulAut G), ∀ x : G, (x⁻¹ * a x) ^ p ^ n = 1) :
    zExp (MulAut G) ≤ p ^ n := by
  apply Nat.le_of_dvd (pow_pos hp.out.pos n)
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro a
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  exact fixesPow n a.val a.property
    (fun _ => fixesTorsion hG hA hn a.val a.property) x (h a.val a.property x)
end ZExpStep
variable {p : ℕ} {P : Type} [Group P]
theorem zexp_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) :
    zExp (MulAut P) ≤ zExp P ∧ (IsMulCommutative P → zExp (MulAut P) < zExp P) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, he⟩ := isPGroup_iff_exponent_eq_pow.mp (hP.to_subgroup (center P))
  have kill (x : P) (hx : x ∈ center P) : x ^ p ^ n = 1 := by
    rw [← he]
    exact Subgroup.pow_exponent_eq_one hx
  change zExp P = p ^ n at he
  rw [he]
  constructor
  · exact ZExpStep.bound hP hA hn n fun a ha x => kill _ (ZExpStep.displacement a ha x)
  intro hc
  have : Nontrivial P := Nontrivial.of_not_isCyclic hn
  have : Nontrivial (center P) := hP.center_nontrivial
  have hne : n ≠ 0 := by
    intro h
    have hlt : 1 < zExp P := Monoid.one_lt_exponent
    rw [he, h, pow_zero] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine lt_of_le_of_lt (ZExpStep.bound hP hA hn m ?_) (Nat.pow_lt_pow_succ hp.one_lt)
  intro a ha x
  have hx : x ∈ center P := (center_eq_top_iff.mpr hc).symm ▸ mem_top x
  have hpw := kill x hx
  rw [pow_succ, pow_mul] at hpw
  have hf := ZExpStep.fixesTorsion hP hA hn a ha ((center P).pow_mem hx (p ^ m)) hpw
  rw [ZExpStep.displacementPow a ha x (p ^ m), mul_eq_left] at hf
  exact hf
end Proved_zexp_step
section Proved_center_elem_step
variable {p : ℕ} {P : Type} [Group P]
namespace CenterElem
theorem primeQuotient {G H : Type} [Group G] [Group H] [Finite G] [Nontrivial G]
    [hp : Fact p.Prime] (hg : IsPGroup p G) (hh : Nat.card H = p) :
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
theorem displacement {a : MulAut P} (ha : a ∈ center (MulAut P)) (x : P) :
    x⁻¹ * a x ∈ center P := by
  have ce : MulAut.conj (a x) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    obtain ⟨w,rfl⟩ := a.surjective y
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] using
      DFunLike.congr_fun (mem_center_iff.mp ha (MulAut.conj x)).symm w
  have one : MulAut.conj (x⁻¹ * a x) = 1 := by rw [map_mul, map_inv, ce, inv_mul_cancel]
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show (x⁻¹ * a x) * y * (x⁻¹ * a x)⁻¹ = y from
      DFunLike.congr_fun one y)).symm
theorem preserveLine [Finite P] [Fact p.Prime] (hP : IsPGroup p P) (hn : ¬ IsCyclic P)
    {a : MulAut P} (ha : a ∈ center (MulAut P)) {z : P} (hc : z ∈ center P)
    (ho : orderOf z = p) : a z ∈ zpowers z := by
  have hle : zpowers z ≤ center P := zpowers_le.mpr hc
  have : (zpowers z).Normal := by
    constructor
    intro y hy w
    rw [mem_center_iff.mp (hle hy) w, mul_inv_cancel_right]
    exact hy
  have : Nontrivial (P ⧸ zpowers z) := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨z,QuotientGroup.subgroup_eq_top_of_subsingleton (zpowers z) h⟩)
  obtain ⟨u,hu⟩ := primeQuotient (hP.to_quotient (zpowers z)) ((Nat.card_zpowers z).trans ho)
  let v := u.comp (QuotientGroup.mk' (zpowers z))
  let f := (zpowers z).subtype.comp v
  have hf (x : P) : f x ∈ zpowers z := (v x).property
  have hk (x : P) : f (f x) = 1 := by
    have e : QuotientGroup.mk' (zpowers z) (f x) = 1 := (QuotientGroup.eq_one_iff _).mpr (hf x)
    change (zpowers z).subtype (u (QuotientGroup.mk' (zpowers z) (f x))) = 1
    rw [e, map_one, map_one]
  let b : MulAut P :=
    { toFun := fun x => x * f x
      invFun := fun x => x / f x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (hle (hf x)) y,
          mul_assoc] }
  obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective (zpowers z))) ⟨z,mem_zpowers _⟩
  have hx' : f x = z := congrArg Subtype.val hx
  have eq : a x * f (a x) = a (x * f x) := DFunLike.congr_fun (mem_center_iff.mp ha b) x
  rw [hx', map_mul, mul_right_inj] at eq
  rw [← eq]
  exact hf _
theorem fixedLine [Fact p.Prime] (hA : IsPGroup p (MulAut P)) {a : MulAut P} {z : P}
    (ho : orderOf z = p) (h : a z ∈ zpowers z) : a z = z := by
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp h
  have iter (n : ℕ) : (a ^ n) z = z ^ (m ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' a, MulAut.mul_apply, ih, map_zpow, ← hm, ← zpow_mul, pow_succ' m]
  obtain ⟨k,hk⟩ := hA a
  calc
    a z = z ^ m := hm.symm
    _ = z ^ (m ^ (p ^ k)) := by
      rw [zpow_eq_zpow_iff_modEq, ho, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow,
        ZMod.pow_card_pow]
    _ = z := by rw [← iter, hk, MulAut.one_apply]
end CenterElem
theorem center_elem_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) (hz : ZElem p P) : ZElem p (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha
  apply MulEquiv.ext
  intro x
  let z := x⁻¹ * a x
  have hc : z ∈ center P := CenterElem.displacement ha x
  have ht := hz z hc
  have hf : a z = z := by
    by_cases h : z = 1
    · rw [h, map_one]
    have ho : orderOf z = p := orderOf_eq_prime_iff.mpr ⟨ht,h⟩
    exact CenterElem.fixedLine hA ho (CenterElem.preserveLine hP hn ha hc ho)
  have hx : a x = x * z := by simp [z]
  have iter (n : ℕ) : (a ^ n) x = x * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, hx, map_pow, hf, mul_assoc, ← pow_succ']
  rw [iter, ht, mul_one, MulAut.one_apply]
end Proved_center_elem_step
section Proved_gaschutz_order
section GaschutzOrder
variable {p : ℕ} {P : Type} [Group P]
theorem conj_range_normal : (MulAut.conj : P →* MulAut P).range.Normal := by
  refine ⟨fun n hn φ => ?_⟩
  obtain ⟨g, rfl⟩ := hn
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]
theorem conj_ker_eq_center : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := congrArg (fun φ : MulAut P => φ x) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h x]; group
theorem card_inn_mul_center [Finite P] :
    Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) = Nat.card P := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MonoidHom.ker (MulAut.conj : P →* MulAut P))
  have h2 : Nat.card (P ⧸ MonoidHom.ker (MulAut.conj : P →* MulAut P)) =
      Nat.card (MulAut.conj : P →* MulAut P).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have h3 : Nat.card (MonoidHom.ker (MulAut.conj : P →* MulAut P)) = Nat.card (center P) := by
    rw [conj_ker_eq_center]
  rw [h1, h2, h3]
theorem p_mul_inn_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H : Subgroup (MulAut P))
    (hH : IsPGroup p H) (hn : ¬ H ≤ (MulAut.conj : P →* MulAut P).range) :
    p * Nat.card (MulAut.conj : P →* MulAut P).range ≤ Nat.card (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (MulAut.conj : P →* MulAut P).range
  have : I.Normal := conj_range_normal
  have hI : IsPGroup p I :=
    hP.of_surjective (MulAut.conj : P →* MulAut P).rangeRestrict
      (MulAut.conj : P →* MulAut P).rangeRestrict_surjective
  have hS : IsPGroup p (I ⊔ H : Subgroup (MulAut P)) := hI.to_sup_of_normal_left hH
  obtain ⟨n, hn'⟩ := hI.exists_card_eq
  obtain ⟨m, hm⟩ := hS.exists_card_eq
  have hle : I ≤ I ⊔ H := le_sup_left
  have hdvd : Nat.card I ∣ Nat.card (I ⊔ H : Subgroup (MulAut P)) := Subgroup.card_dvd_of_le hle
  have hne : Nat.card I ≠ Nat.card (I ⊔ H : Subgroup (MulAut P)) := by
    intro he
    apply hn
    have := Subgroup.eq_of_le_of_card_ge hle he.ge
    rw [this]; exact le_sup_right
  rw [hn', hm] at hdvd hne
  have hnm : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hnm' : n < m := lt_of_le_of_ne hnm (fun h => hne (h ▸ rfl))
  calc p * Nat.card I = p ^ (n + 1) := by rw [hn', pow_succ, mul_comm]
    _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hnm'
    _ = Nat.card (I ⊔ H : Subgroup (MulAut P)) := hm.symm
    _ ≤ Nat.card (MulAut P) := Subgroup.card_le_card_group _
theorem gz_center_card [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card (center P) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hn ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  have hc : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨k, hk⟩ := (hP.to_subgroup (center P)).exists_card_eq
  have h1 : 1 < Nat.card (center P) := Finite.one_lt_card_iff_nontrivial.mpr hc
  rw [hk] at h1 hz ⊢
  have hk0 : k ≠ 0 := by rintro rfl; simp at h1
  apply le_antisymm hz
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)
theorem gz_central_sq [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P) :
    ∀ x, f (f x) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ := gz_center_card hp hP hn hz
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne
  have hZK : center P ⊓ f.ker = ⊥ := by
    have hle : center P ⊓ f.ker ≤ center P := inf_le_left
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hZ, Nat.dvd_prime hp] at hdvd
    rcases hdvd with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · exfalso
      have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [h, hZ])
      have hm : f x0 ∈ center P ⊓ f.ker := by rw [heq]; exact hf x0
      exact hx0 hm.2
  have hinj : ∀ a ∈ center P, f a = 1 → a = 1 := fun a ha h1 => by
    have hm : a ∈ center P ⊓ f.ker := ⟨ha, h1⟩
    rw [hZK] at hm
    exact hm
  let g : center P → center P := fun a => ⟨f a, hf a⟩
  have ginj : Function.Injective g := by
    intro a b hab
    have hab' : f a = f b := congrArg Subtype.val hab
    apply Subtype.ext
    have hm : (a : P) * (b : P)⁻¹ ∈ center P := (center P).mul_mem a.2 ((center P).inv_mem b.2)
    have := hinj _ hm (by rw [map_mul, map_inv, hab', mul_inv_cancel])
    exact mul_inv_eq_one.mp this
  have gsurj := Finite.injective_iff_surjective.mp ginj
  have hKc : ∀ k ∈ f.ker, (∀ k' ∈ f.ker, k * k' = k' * k) → k = 1 := by
    intro k hk hcomm
    have hkZ : k ∈ center P := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨⟨z, hz⟩, hgz⟩ := gsurj ⟨f x, hf x⟩
      have hfz : f z = f x := congrArg Subtype.val hgz
      have hk' : x * z⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hfz, mul_inv_cancel]
      have h1 := hcomm _ hk'
      have h2 : k * z = z * k := (Subgroup.mem_center_iff.mp hz k)
      calc x * k = (x * z⁻¹) * (z * k) := by group
        _ = (x * z⁻¹) * (k * z) := by rw [h2]
        _ = (k * (x * z⁻¹)) * z := by rw [← mul_assoc, ← h1]
        _ = k * x := by group
    exact hinj k hkZ hk
  have hKbot : f.ker = ⊥ := by
    by_contra hK
    have : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot _).mpr hK
    have hpk : IsPGroup p f.ker := hP.to_subgroup f.ker
    have : Nontrivial (center f.ker) := hpk.center_nontrivial
    obtain ⟨⟨k, hk⟩, hk1⟩ := exists_ne (1 : center f.ker)
    apply hk1
    have hk2 := hKc k k.2 (fun k' hk' =>
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨k', hk'⟩)).symm)
    exact Subtype.ext (Subtype.ext hk2)
  apply hn
  have finj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hKbot
  refine ⟨⟨fun a b => finj ?_⟩⟩
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hf b) (f a)
theorem gz_autPow (a : MulAut P) {x z : P} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']
theorem gz_shear (f : P →* P) (h : ∀ x, f x ∈ center P) (hk : ∀ x, f (f x) = 1)
    (ht : ∀ x, f x ^ p = 1) :
    ∃ a : MulAut P, a ^ p = 1 ∧ ∀ x, a x = x * f x := by
  let a : MulAut P :=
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
  rw [gz_autPow a (x := x) rfl hz, ht, mul_one, MulAut.one_apply]
theorem gz_central_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) (f : P →* P) (hf : ∀ x, f x ∈ center P)
    (hnc : ¬ ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  have hZ := gz_center_card hp hP hn hz
  have ht : ∀ x, f x ^ p = 1 := by
    intro x
    have h1 : (⟨f x, hf x⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
    rw [hZ] at h1
    exact congrArg Subtype.val h1
  obtain ⟨a, hap, ha⟩ := gz_shear f hf (gz_central_sq hp hP hn hz f hf) ht
  refine ⟨Subgroup.zpowers a, IsPGroup.of_card_dvd_pow (n := 1) ?_, ?_⟩
  · rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hap
  · intro hle
    obtain ⟨c, hc⟩ := hle (Subgroup.mem_zpowers a)
    apply hnc
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun φ : MulAut P => φ x) hc
    simp only [MulAut.conj_apply] at this
    rw [this, ha x]; group
def gzSecond (x : P) : Prop := ∀ y : P, ∃ z ∈ center P, MulAut.conj x y = y * z
def gzProbe (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ x y : P, gzSecond x → gzSecond y → x * y = y * x →
    ∃ (A : Subgroup P) (t : P), center P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ gzSecond t ∧ t ∉ A ∧
      ∀ u ∈ A, (u * t) ^ p = t ^ p → u ∈ center P
theorem gz_cpow [Finite P] (hz : Nat.card (center P) = p) {z : P} (h : z ∈ center P) :
    z ^ p = 1 := by
  have e : (⟨z, h⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
  rw [hz] at e
  exact congrArg Subtype.val e
theorem gz_fix {z : P} (h : z ∈ center P) (x : P) : MulAut.conj x z = z := by
  rw [MulAut.conj_apply, mem_center_iff.mp h, mul_inv_cancel_right]
theorem gzSecond.mul {x t : P} (hx : gzSecond x) (ht : gzSecond t) : gzSecond (x*t) := by
  intro a
  obtain ⟨u, hu, eu⟩ := hx a
  obtain ⟨v, hv, ev⟩ := ht a
  refine ⟨u*v, (center P).mul_mem hu hv, ?_⟩
  rw [map_mul, MulAut.mul_apply, ev, map_mul, gz_fix hv, eu, mul_assoc]
theorem gzSecond.one : gzSecond (1 : P) :=
  fun a => ⟨1, (center P).one_mem, by simp⟩
theorem gzSecond.pow {x : P} (hx : gzSecond x) (n : ℕ) : gzSecond (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gzSecond.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx
theorem gzSecond.central [Finite P] {x : P} (hx : gzSecond x) (hz : Nat.card (center P) = p) :
    x ^ p ∈ center P := by
  rw [← conj_ker_eq_center, MonoidHom.mem_ker, map_pow]
  apply MulEquiv.ext
  intro a
  obtain ⟨z, hz', ez⟩ := hx a
  rw [gz_autPow _ ez (gz_fix hz' x), gz_cpow hz hz', mul_one, MulAut.one_apply]
theorem gz_collect {t : P} (ht : gzSecond t) (x : P) :
    ∃ z ∈ center P, MulAut.conj t x = x*z ∧
      ∀ n : ℕ, (x*t)^n = x^n * z^(n.choose 2) * t^n := by
  obtain ⟨z, hz, e⟩ := ht x
  refine ⟨z, hz, e, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hconj := gz_autPow _ e (gz_fix hz t) n
    rw [← map_pow, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hconj
    have hc : Commute x z := mem_center_iff.mp hz x
    have hchoose : (n+1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]
    rw [pow_succ, ih, ← mul_assoc, mul_assoc _ (t^n) x, hconj, ← mul_assoc,
      ← mul_assoc, mul_assoc (x^n) _ x, ← (hc.pow_right (n.choose 2)).eq,
      hchoose, pow_add, pow_succ x, pow_succ t]
    group
theorem gz_odd [Finite P] (hp : p.Prime) (h2 : p ≠ 2) (hz : Nat.card (center P) = p)
    (h : gzProbe p P) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have he : ∀ (x t : P), gzSecond t → (x*t)^p = x^p * t^p := by
    intro x t ht
    obtain ⟨z, hz', _, e⟩ := gz_collect ht x
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) (by have := hp.two_le; omega)
    rw [e, hk, pow_mul, gz_cpow hz hz', one_pow, mul_one]
  have hall : ∀ x : P, gzSecond x → x ^ p = 1 → x ∈ center P := by
    intro x hx hxp
    obtain ⟨A, t, _, ha, _, ht, _, H⟩ := h x x hx hx rfl
    exact H x ha (by rw [he _ _ ht, hxp, one_mul])
  obtain ⟨B, x, hb, _, _, hx, hxB, _⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨A, t, ha, hxA, _, ht, htA, _⟩ := h x x hx hx rfl
  have hn : (⟨x^p, hx.central hz⟩ : center P) ≠ 1 :=
    fun e => hxB (hb (hall x hx (congrArg Subtype.val e)))
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card (g' :=
    (⟨(t^p)⁻¹, (center P).inv_mem (ht.central hz)⟩ : center P)) hz hn
  have hk' : (x^p)^k = (t^p)⁻¹ := congrArg Subtype.val hk
  have hc := hall _ ((hx.pow k).mul ht) (by rw [he _ _ ht, pow_right_comm, hk', inv_mul_cancel])
  exact htA ((A.mul_mem_cancel_left (A.pow_mem hxA k)).mp (ha hc))
theorem gz_two [Finite P] (hz : Nat.card (center P) = 2) (h : gzProbe 2 P) : False := by
  have hu : ∀ a ∈ center P, ∀ b ∈ center P, a ≠ 1 → b ≠ 1 → a = b := by
    intro a ha b hb ha' hb'
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card (g' := (⟨b,hb⟩ : center P)) hz
      (show (⟨a,ha⟩ : center P) ≠ 1 from fun e => ha' (congrArg Subtype.val e))
    have e : a ^ n = b := congrArg Subtype.val hn
    rw [← Nat.mod_add_div n 2, pow_add, pow_mul, gz_cpow hz ha, one_pow, mul_one] at e
    have hn2 := Nat.mod_lt n (by decide : 0 < 2)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0|h1
    · rw [h0, pow_zero] at e; exact (hb' e.symm).elim
    · rwa [h1, pow_one] at e
  have hc : ∀ x t : P, gzSecond x → gzSecond t → x ^ 2 ≠ 1 →
      ((x*t)^2 = t^2 → x ∈ center P) → Commute x t := by
    intro x t hx ht hn hs
    obtain ⟨z, he, ez, e⟩ := gz_collect ht x
    by_cases hh : z = 1
    · rw [hh, mul_one, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ez
      exact ez.symm
    · have eq := hu _ (hx.central hz) _ he hn hh
      have hxz := hs (by rw [e, show Nat.choose 2 2 = 1 by decide, pow_one, eq, ← sq,
        gz_cpow hz he, one_mul])
      exact (mem_center_iff.mp hxz t).symm
  have hall : ∀ x : P, gzSecond x → x^2 = 1 := by
    intro x hx
    by_contra hn
    obtain ⟨A,t,hza,ha,_,ht,htA,hs⟩ := h x x hx hx rfl
    have ht' := hc x t hx ht hn (hs x ha)
    obtain ⟨B,u,hb,hxB,htB,hu',_,hs'⟩ := h x t hx ht ht'.eq
    have hxu := hc x u hx hu' hn (hs' x hxB)
    have hxt := B.mul_mem hxB htB
    by_cases he : t^2 = 1
    · have hne : (x*t)^2 ≠ 1 := by rwa [ht'.mul_pow, he, mul_one]
      have heq := hc _ _ (hx.mul ht) hu' hne (hs' _ hxt)
      have htu : Commute t u := mul_left_cancel (a := x) (by
        rw [← mul_assoc, heq.eq, ← mul_assoc, ← hxu.eq, mul_assoc])
      have htz := hs' t htB (by rw [htu.mul_pow, he, one_mul])
      exact htA (hza htz)
    · have htu := hc _ _ ht hu' he (hs' _ htB)
      have hxtp : (x*t)^2 = 1 := by
        rw [ht'.mul_pow, hu _ (hx.central hz) _ (ht.central hz) hn he, ← sq,
          gz_cpow hz (ht.central hz)]
      have hzt := hs' _ hxt (by rw [(hxu.mul_left htu).mul_pow, hxtp, one_mul])
      exact htA ((A.mul_mem_cancel_left ha).mp (hza hzt))
  obtain ⟨A,x,ha,_,_,hx,hxa,_⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨B,t,_,hb,_,ht,_,hs⟩ := h x x hx hx rfl
  exact hxa (ha (hs x hb (by rw [hall _ (hx.mul ht), hall _ ht])))
theorem gz_finish [Finite P] (hp : p.Prime) (hz : Nat.card (center P) = p)
    (h : gzProbe p P) : False := by
  by_cases h2 : p = 2
  · subst h2; exact gz_two hz h
  · exact gz_odd hp h2 hz h
theorem gz_enlarge (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (x : P) (hx : x ∈ centralizer (A : Set P))
    (he : ∀ g : P, g*x*g⁻¹*x⁻¹ ∈ A) :
    ∃ B : Subgroup P, A ≤ B ∧ x ∈ B ∧ B.Normal ∧ IsMulCommutative B := by
  let B := closure (insert x (A : Set P))
  have ha : A ≤ B := fun _ h => subset_closure (Set.mem_insert_of_mem _ h)
  have hb : x ∈ B := subset_closure (Set.mem_insert _ _)
  refine ⟨B, ha, hb, ⟨fun b h g => ?_⟩, ?_⟩
  · suffices B ≤ B.comap (MulAut.conj g).toMonoidHom from this h
    refine (closure_le _).mpr ?_
    intro a hat
    change g * a * g⁻¹ ∈ B
    rcases Set.mem_insert_iff.mp hat with rfl|hm
    · simpa using B.mul_mem (ha (he g)) hb
    · exact ha (na.conj_mem _ hm _)
  · refine Subgroup.isMulCommutative_closure ?_
    intro a ha' b hb'
    rcases Set.mem_insert_iff.mp ha' with rfl|ha'' <;>
      rcases Set.mem_insert_iff.mp hb' with rfl|hb''
    · rfl
    · exact (mem_centralizer_iff.mp hx _ hb'').symm
    · exact mem_centralizer_iff.mp hx _ ha''
    · exact setLike_mul_comm ha'' hb''
theorem gz_central_hit [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] (hn : A ≠ ⊥) : ∃ x ∈ A, x ∈ center P ∧ x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  obtain ⟨k, hk, e⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp ha
  obtain ⟨x,hx,hnx⟩ := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    A (by rw [e]; exact dvd_pow_self p hk.ne') (a := 1) (fun _ => smul_one _)
  refine ⟨x, x.2, mem_center_iff.mpr fun g => ?_, fun hh => hnx (Subtype.ext hh.symm)⟩
  have e' : g * (x : P) * g⁻¹ = (x : P) := congrArg Subtype.val (hx (ConjAct.toConjAct g))
  exact mul_inv_eq_iff_eq_mul.mp e'
theorem gz_maximal [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (x y : P) (hx : gzSecond x) (hy : gzSecond y) (hxy : x*y = y*x) :
    ∃ A : Subgroup P, center P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ A.Normal ∧
      IsMulCommutative A ∧ centralizer (A : Set P) ≤ A := by
  have hstep : ∀ z : P, gzSecond z → ∀ g : P, g*z*g⁻¹*z⁻¹ ∈ center P := by
    intro z hz g
    obtain ⟨v,hv,e⟩ := hz g
    rw [MulAut.conj_apply, mem_center_iff.mp hv] at e
    have e' : z*g*z⁻¹*g⁻¹ = v := by rw [e, mul_inv_cancel_right]
    rw [show g*z*g⁻¹*z⁻¹ = (z*g*z⁻¹*g⁻¹)⁻¹ by group, e']
    exact (center P).inv_mem hv
  obtain ⟨D,hD,hd,nd,cd⟩ := gz_enlarge (center P) x (by rw [centralizer_center]; trivial)
    (hstep x hx)
  let E := D ⊓ centralizer ({y} : Set P)
  have he : center P ≤ E := le_inf hD (center_le_centralizer _)
  have hxe : x ∈ E := ⟨hd, mem_centralizer_iff.mpr (by
    intro g hg
    obtain rfl : g = y := hg
    exact hxy.symm)⟩
  have ne : E.Normal := by
    refine ⟨fun a ha g => ⟨nd.conj_mem _ ha.1 _, ?_⟩⟩
    have hem : g⁻¹*y*g ∈ centralizer ({a} : Set P) := by
      have hya : y ∈ centralizer ({a} : Set P) := by
        rw [mem_centralizer_iff]
        rintro _ (rfl : _ = a)
        exact (mem_centralizer_iff.mp ha.2 y rfl).symm
      have hj := (center_le_centralizer ({a} : Set P)) (hstep y hy g⁻¹)
      simpa using (centralizer ({a} : Set P)).mul_mem hj hya
    have hcomm := mem_centralizer_iff.mp hem a rfl
    change g * a * g⁻¹ ∈ centralizer ({y} : Set P)
    rw [mem_centralizer_iff]
    intro b hb
    have eb : b = y := hb
    subst b
    calc y * (g * a * g⁻¹) = g * (g⁻¹*y*g * a) * g⁻¹ := by group
      _ = _ := by rw [← hcomm]; group
  have ce : IsMulCommutative E := le_centralizer_iff_isMulCommutative.mp
    ((show E ≤ D from inf_le_left).trans
      ((le_centralizer D).trans (centralizer_le (show (E : Set P) ⊆ D from inf_le_left))))
  obtain ⟨F,hf,hyf,nf,cf⟩ := gz_enlarge E y
    (mem_centralizer_iff.mpr fun a ha => (mem_centralizer_iff.mp ha.2 y rfl).symm)
    (fun g => he (hstep y hy g))
  let s := {A : Subgroup P | F ≤ A ∧ A.Normal ∧ IsMulCommutative A}
  obtain ⟨A,⟨hfa,na,ca⟩,hm⟩ := s.toFinite.exists_maximal
    (show s.Nonempty from ⟨F, le_rfl, nf, cf⟩)
  refine ⟨A, (he.trans hf).trans hfa, hfa (hf hxe), hfa hyf, na, ca, ?_⟩
  let q := QuotientGroup.mk' A
  let C := centralizer (A : Set P)
  have nc : (C.map q).Normal := Normal.map (by infer_instance : C.Normal) q
    (QuotientGroup.mk'_surjective _)
  by_contra hn
  have hne : C.map q ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, show q.ker = A from QuotientGroup.ker_mk' _]
    exact hn
  obtain ⟨_,⟨g,hg,rfl⟩,hc,hg'⟩ := gz_central_hit hp (hP.to_quotient A) (C.map q) hne
  have hstep' : ∀ u : P, u*g*u⁻¹*g⁻¹ ∈ A := by
    intro u
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mem_center_iff.mp hc]
    group
  obtain ⟨B,hab,hgb,nb,cb⟩ := gz_enlarge A g hg hstep'
  exact hg' ((QuotientGroup.eq_one_iff _).mpr ((hm
    (show B ∈ s from ⟨hfa.trans hab, nb, cb⟩) hab) hgb))
def gzGood (A N : Subgroup P) : Prop :=
  ∀ f : P → P, (∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x * f y) →
    (∀ x ∈ N, f x * x⁻¹ ∈ A) → (∀ a ∈ A, f a = a) →
    ∃ a ∈ A, ∀ x ∈ N, f x = a*x*a⁻¹
theorem gz_good [Finite P] (hP : IsPGroup p P) (A : Subgroup P) (ha : centralizer (A : Set P) ≤ A)
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (MulAut.conj : P →* MulAut P).range) :
    gzGood A ⊤ := by
  intro f hf hdisp hfix
  let F : P →* P := MonoidHom.mk' f (fun a b => hf a trivial b trivial)
  have hker : F.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have he : f x = 1 := hx
    have h := hdisp x trivial
    rw [he, one_mul, inv_mem_iff] at h
    exact (hfix _ h).symm.trans he
  have hinj := (MonoidHom.ker_eq_bot_iff F).mp hker
  let e : MulAut P := MulEquiv.ofBijective F ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
  have he : e ^ (p ^ k) = 1 := by
    apply MulEquiv.ext
    intro x
    let u := f x * x⁻¹
    have hu : e u = u := hfix _ (hdisp _ trivial)
    have hx : e x = u*x := by change f x = f x * x⁻¹ * x; group
    have he' : ∀ n : ℕ, (e^n) x = u^n * x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hu, hx, ← mul_assoc, pow_succ]
    rw [he', hk, one_mul, MulAut.one_apply]
  have hp' : IsPGroup p (zpowers e) :=
    IsPGroup.of_card_dvd_pow (n := k) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one he)
  obtain ⟨a,ha'⟩ := hall _ hp' (mem_zpowers e)
  have heq : ∀ x, a*x*a⁻¹ = f x := fun x => DFunLike.congr_fun ha' x
  exact ⟨a, ha (mem_centralizer_iff.mpr fun x hx =>
    (mul_inv_eq_iff_eq_mul.mp ((heq x).trans (hfix x hx))).symm), fun x _ => (heq x).symm⟩
structure GzStep (M N : Subgroup P) (x : P) (p : ℕ) : Prop where
  le : M ≤ N
  mem : x ∈ N
  gen : ∀ n ∈ N, ∃ a ∈ M, ∃ k : ℕ, a * x^k = n
  norm : ∀ m ∈ M, x*m*x⁻¹ ∈ M
  period : ∀ k : ℕ, x^k ∈ M ↔ p ∣ k
theorem GzStep.extend {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (f : P → P) (y : P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hc : ∀ a ∈ M, f (x*a*x⁻¹) = y * f a * y⁻¹) (hp : f (x^p) = y^p) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ M, ∀ k : ℕ, F (a*x^k) = f a * y^k) ∧ (∀ a ∈ M, F a = f a) ∧ F x = y := by
  classical
  have hone : f 1 = 1 := by
    have he := hm _ M.one_mem _ M.one_mem
    simpa using he
  have hpow : ∀ k : ℕ, x^k ∈ M → f (x^k) = y^k := by
    intro k hk
    obtain ⟨n,rfl⟩ := (s.period k).mp hk
    rw [pow_mul, pow_mul, ← hp]
    clear hk
    have hxp := (s.period p).mpr dvd_rfl
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hm _ (M.pow_mem hxp n) _ hxp, ih, pow_succ]
  have hle : ∀ a ∈ M, ∀ b ∈ M, ∀ k l : ℕ, l ≤ k → a*x^k = b*x^l →
      f a*y^k = f b*y^l := by
    intro a ha b hb k l hl he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm, pow_add, ← mul_assoc] at he
    have hd := mul_right_cancel he
    have hm' : x^d ∈ M := (M.mul_mem_cancel_left ha).mp (hd.symm ▸ hb)
    rw [Nat.add_comm, pow_add, ← mul_assoc, ← hpow _ hm', ← hm _ ha _ hm', hd]
  choose a ha k hk using s.gen
  let F : P → P := fun u => if h : u ∈ N then f (a u h) * y ^ (k u h) else 1
  have hF : ∀ b ∈ M, ∀ l : ℕ, F (b*x^l) = f b*y^l := by
    intro b hb l
    have hu := N.mul_mem (s.le hb) (N.pow_mem s.mem l)
    simp only [F, dif_pos hu]
    rcases le_total l (k _ hu) with h|h
    · exact hle _ (ha _ hu) _ hb _ _ h (hk _ hu)
    · exact (hle _ hb _ (ha _ hu) _ _ h (hk _ hu).symm).symm
  refine ⟨F, ?_, hF, fun b hb => by simpa using hF _ hb 0,
    by simpa [hone] using hF _ M.one_mem 1⟩
  intro u hu v hv
  obtain ⟨b,hb,l,rfl⟩ := s.gen _ hu
  obtain ⟨c,hc',j,rfl⟩ := s.gen _ hv
  have hcon : x^l*c*(x^l)⁻¹ ∈ M ∧
      f (x^l*c*(x^l)⁻¹) = y^l*f c*(y^l)⁻¹ := by
    clear hu
    induction l with
    | zero => simpa using hc'
    | succ l ih =>
      rw [pow_succ', pow_succ', show x*x^l*c*(x*x^l)⁻¹ = x*(x^l*c*(x^l)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  rw [show b*x^l*(c*x^j) = b*(x^l*c*(x^l)⁻¹)*x^(l+j) by rw [pow_add]; group,
    hF _ (M.mul_mem hb hcon.1), hm _ hb _ hcon.1, hcon.2, hF _ hb, hF _ hc', pow_add]
  group
theorem gz_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hm : M ≠ ⊤) :
    ∃ (N : Subgroup P) (x : P), GzStep M N x p ∧ M < N := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  let W := normalizer (M : Set P)
  have hl : M ≤ W := le_normalizer
  let D := M.subgroupOf W
  let q := QuotientGroup.mk' D
  have hq : ∀ x : W, q x = 1 ↔ (x : P) ∈ M := fun x => QuotientGroup.eq_one_iff _
  have hnt : Nontrivial (W ⧸ D) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have hw : W ≤ M := fun x hx => (hq ⟨x,hx⟩).mp (Subsingleton.elim _ _)
    exact hm ((normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) M (le_antisymm hw hl))
  obtain ⟨k,hk,he⟩ := ((hP.to_subgroup W).to_quotient D).nontrivial_iff_card.mp hnt
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := W ⧸ D) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  obtain ⟨x,rfl⟩ := (QuotientGroup.mk'_surjective D) g
  let N := ((zpowers (q x)).comap q).map W.subtype
  have hmN : M ≤ N := fun a ha => ⟨⟨a,hl ha⟩, show q ⟨a,hl ha⟩ ∈ zpowers (q x) by
    rw [(hq ⟨a,hl ha⟩).mpr ha]; exact one_mem _, rfl⟩
  have hxN : (x : P) ∈ N := ⟨x, mem_zpowers _, rfl⟩
  change orderOf (q x) = p at hg
  refine ⟨N,x,⟨hmN,hxN,?_,fun m h => (mem_normalizer_iff.mp x.2 m).mp h, ?_⟩,
    lt_of_le_not_ge hmN ?_⟩
  · rintro _ ⟨a,(ha : q a ∈ zpowers (q x)),rfl⟩
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr ha
    change q x ^ n = q a at hn
    refine ⟨(↑(a*(x^n)⁻¹) : P), (hq _).mp ?_, n, ?_⟩
    · rw [map_mul, map_inv, map_pow, hn, mul_inv_cancel]
    · change (a : P) * ((x : P)^n)⁻¹ * (x : P)^n = a
      group
  · intro n
    change (↑(x^n) : P) ∈ M ↔ p ∣ n
    rw [← hq, map_pow, ← orderOf_dvd_iff_pow_eq_one, hg]
  · intro h
    rw [(hq x).mpr (h hxN), orderOf_one] at hg
    exact hp.ne_one hg.symm
theorem GzStep.back [Finite P] {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (m : P) (hm : m ∈ M) : x⁻¹*m*x ∈ M := by
  let c : M → M := fun a => ⟨x*a*x⁻¹,s.norm _ a.2⟩
  have hi : Function.Injective c := fun a b h => Subtype.ext
    (mul_left_cancel (mul_right_cancel (show x*(a:P)*x⁻¹ = x*(b:P)*x⁻¹ from
      congrArg Subtype.val h)))
  obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp hi ⟨m,hm⟩
  have he : x*(a:P)*x⁻¹ = m := congrArg Subtype.val ha
  rw [← he, show x⁻¹*(x*(a:P)*x⁻¹)*x = (a:P) by group]
  exact a.2
theorem gz_swap_count {D : Type} [Group D] [Finite D] (f g : D →* D)
    (h1 : f.ker ≤ g.range) (h2 : f.range ≤ g.ker) : g.ker ≤ f.range := by
  have he := f.ker.index_mul_card
  have he' := g.ker.card_mul_index
  rw [index_ker] at he he'
  have hpos : 0 < Nat.card g.range := Nat.card_pos
  refine (eq_of_le_of_card_ge h2 ?_).ge
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [he', ← he]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le h1)
theorem gz_displace {A : Subgroup P} [A.Normal] {u v : P} (h : u*v⁻¹ ∈ A) :
    QuotientGroup.mk' A u = QuotientGroup.mk' A v := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr h
theorem gz_cross {A : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (x y z : P) (hy : y*x⁻¹ ∈ A) (hz : z ∈ A) (n : ℕ) :
    (z*y)^n * (y^n)⁻¹ = (z*x)^n * (x^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : (z*x)^n * (x^n)⁻¹ ∈ A := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' A _ = 1
      rw [map_mul, map_inv, map_pow, map_mul, map_pow,
        show QuotientGroup.mk' A z = 1 from (QuotientGroup.eq_one_iff _).mpr hz,
        one_mul, mul_inv_cancel]
    have hcomm := setLike_mul_comm hy (na.conj_mem _ hk x)
    calc
      _ = z * (y * ((z*y)^n * (y^n)⁻¹) * y⁻¹) := by rw [pow_succ', pow_succ' y]; group
      _ = z * ((y*x⁻¹) * (x * ((z*x)^n * (x^n)⁻¹) * x⁻¹) * (y*x⁻¹)⁻¹) := by
        rw [ih]; group
      _ = _ := by rw [hcomm, pow_succ' (z*x), pow_succ' x]; group
theorem gz_norm [Finite P] {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (z : P) (hz : z ∈ A ⊓ centralizer (M : Set P)) (hzx : z*x = x*z) :
    ∃ a ∈ A ⊓ centralizer (M : Set P), (a*x)^p * (x^p)⁻¹ = z := by
  let D := A ⊓ centralizer (M : Set P)
  have hxp := (s.period p).mpr dvd_rfl
  have conj : ∀ u ∈ D, x*u*x⁻¹ ∈ D := by
    intro u hu
    refine ⟨na.conj_mem _ hu.1 _, mem_centralizer_iff.mpr fun m hm => ?_⟩
    have h := mem_centralizer_iff.mp hu.2 _ (s.back _ hm)
    calc m * (x*u*x⁻¹) = x * (x⁻¹*m*x * u) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  have norm : ∀ u ∈ D, ∀ k : ℕ, (u*x)^k * (x^k)⁻¹ ∈ D := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (u*x)^(k+1)*(x^(k+1))⁻¹ =
        u * (x * ((u*x)^k * (x^k)⁻¹) * x⁻¹) by rw [pow_succ', pow_succ' x]; group]
      exact D.mul_mem hu (conj _ ih)
  let f : D →* D := MonoidHom.mk' (fun u => ⟨_,norm _ u.2 p⟩) (by
    intro u v
    apply Subtype.ext
    change ((u:P)*v*x)^p*(x^p)⁻¹ = ((u:P)*x)^p*(x^p)⁻¹ * (((v:P)*x)^p*(x^p)⁻¹)
    have he := gz_cross (A := A) x ((v:P)*x) u (by simpa using v.2.1) u.2.1 p
    rw [mul_assoc (u:P), ← he]; group)
  let g : D →* D := MonoidHom.mk' (fun u =>
    ⟨(u:P)*(x*(u:P)⁻¹*x⁻¹), D.mul_mem u.2 (conj _ (D.inv_mem u.2))⟩) (by
    intro u v
    apply Subtype.ext
    change (u:P)*v*(x*((u:P)*v)⁻¹*x⁻¹) = ((u:P)*(x*(u:P)⁻¹*x⁻¹))*((v:P)*(x*(v:P)⁻¹*x⁻¹))
    have hc := setLike_mul_comm (conj _ (D.inv_mem u.2)).1 (D.mul_mem v.2
      (conj _ (D.inv_mem v.2))).1
    rw [mul_assoc (u:P) (x*(u:P)⁻¹*x⁻¹), hc]
    group)
  have ker : ∀ a : D, a ∈ g.ker ↔ (a:P)*x = x*a := by
    intro a
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (a:P)*(x*(a:P)⁻¹*x⁻¹) = 1 ↔ _
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have h1 : f.ker ≤ g.range := by
    intro u hu
    have he : ((u:P)*x)^p = x^p := mul_inv_eq_one.mp
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
    have hc : ∀ a ∈ M, id (x*a*x⁻¹) = ((u:P)*x)*id a*((u:P)*x)⁻¹ := by
      intro a ha
      change x*a*x⁻¹ = ((u:P)*x)*a*((u:P)*x)⁻¹
      have h := mem_centralizer_iff.mp u.2.2 _ (s.norm _ ha)
      calc
        _ = (u:P)*(x*a*x⁻¹)*(u:P)⁻¹ := by rw [← h, mul_inv_cancel_right]
        _ = _ := by group
    obtain ⟨F,hF,form,fix,hx⟩ := s.extend id _ (fun _ _ _ _ => rfl) hc he.symm
    have hd : ∀ a ∈ N, F a * a⁻¹ ∈ A := by
      intro a ha
      obtain ⟨m,hm,k,rfl⟩ := s.gen _ ha
      rw [form _ hm, id_eq, show m*((u:P)*x)^k*(m*x^k)⁻¹ =
        m*(((u:P)*x)^k*(x^k)⁻¹)*m⁻¹ by group]
      exact na.conj_mem _ (norm _ u.2 k).1 _
    obtain ⟨a,ha,e⟩ := hg F hF hd (fun _ h => fix _ (ham h))
    have hda : a ∈ D := ⟨ha,mem_centralizer_iff.mpr fun m hm =>
      (mul_inv_eq_iff_eq_mul.mp ((e m (s.le hm)).symm.trans (fix _ hm))).symm⟩
    refine ⟨⟨a,hda⟩, Subtype.ext ?_⟩
    change a * (x*a⁻¹*x⁻¹) = (u:P)
    rw [← mul_assoc, ← mul_assoc, ← e x s.mem, hx, mul_inv_cancel_right]
  have h2 : f.range ≤ g.ker := by
    rintro _ ⟨u,rfl⟩
    rw [ker]
    let v := ((u:P)*x)^p*(x^p)⁻¹
    have hv := norm _ u.2 p
    have e : Commute ((u:P)*x) (x^p) :=
      (show Commute (u:P) (x^p) from (mem_centralizer_iff.mp u.2.2 _ hxp).symm).mul_left
        ((Commute.refl x).pow_right _)
    have hvc : Commute ((u:P)*x) v := ((Commute.refl _).pow_right _).mul_right e.inv_right
    have he : Commute (u:P) v := setLike_mul_comm u.2.1 hv.1
    change v*x = x*v
    exact mul_left_cancel (show (u:P)*(v*x) = (u:P)*(x*v) by
      rw [← mul_assoc, he.eq, mul_assoc, ← hvc.eq, mul_assoc])
  obtain ⟨a,ea⟩ := gz_swap_count f g h1 h2 ((ker ⟨z,hz⟩).mpr hzx)
  exact ⟨a,a.2,congrArg Subtype.val ea⟩
theorem gz_lift [Finite P] (_hp : p.Prime) (_hP : IsPGroup p P)
    {A M N : Subgroup P} [A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A)
    (hi : ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ N, F a * a⁻¹ ∈ A) ∧ (∀ a ∈ M, F a = f a) := by
  obtain ⟨y,hy,hc⟩ := hi
  let q := QuotientGroup.mk' A
  have eq : ∀ a : P, q a = 1 ↔ a ∈ A := fun a => QuotientGroup.eq_one_iff a
  have ey : q y = q x := gz_displace hy
  have ef : ∀ a ∈ M, q (f a) = q a := fun a ha => gz_displace (hd a ha)
  have hf : ∀ a ∈ M, f a ∈ M := fun a ha => by
    simpa using M.mul_mem (ham (hd a ha)) ha
  have hxp := (s.period p).mpr dvd_rfl
  let z := f (x^p) * (y^p)⁻¹
  have hza : z ∈ A := by
    rw [← eq]
    unfold z
    rw [map_mul, map_inv, ef _ hxp, map_pow, map_pow, ey, mul_inv_cancel]
  have hcx := hc _ hxp
  rw [show x * x^p * x⁻¹ = x^p by group] at hcx
  have ec : Commute y (f (x^p)) := mul_inv_eq_iff_eq_mul.mp hcx.symm
  have eyz : Commute y z := ec.mul_right ((Commute.refl y).pow_right p).inv_right
  have hzx : z*x = x*z := by
    have e : Commute (y*x⁻¹) z := setLike_mul_comm hy hza
    simpa using (e.inv_left.mul_left eyz).symm.eq
  have hc' : ∀ m ∈ M, ∀ n : ℕ, x^n*m*(x^n)⁻¹ ∈ M ∧
      f (x^n*m*(x^n)⁻¹) = y^n*f m*(y^n)⁻¹ := by
    intro m h n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', pow_succ', show x*x^n*m*(x*x^n)⁻¹ = x*(x^n*m*(x^n)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  have hzc : z ∈ centralizer (M : Set P) := by
    rw [mem_centralizer_iff]
    intro m hm'
    have hh := (hc' m hm' p).2
    have eh : f ((x^p)⁻¹) = (f (x^p))⁻¹ := by
      have hone : f 1 = 1 := by simpa using hm _ M.one_mem _ M.one_mem
      apply eq_inv_of_mul_eq_one_left
      rw [← hm _ (M.inv_mem hxp) _ hxp, inv_mul_cancel, hone]
    rw [hm _ (M.mul_mem hxp hm') _ (M.inv_mem hxp), hm _ hxp _ hm', eh] at hh
    have hcom : Commute (f m) z := by
      have hcon : Commute ((f (x^p))⁻¹ * y^p) (f m) := by
        change (f (x^p))⁻¹*y^p*f m = f m*((f (x^p))⁻¹*y^p)
        calc
          _ = (f (x^p))⁻¹*(y^p*f m*(y^p)⁻¹)*y^p := by group
          _ = _ := by rw [← hh]; group
      have ez : (f (x^p))⁻¹ * y^p = z⁻¹ := by
        unfold z
        rw [(ec.pow_left p).inv_right.eq.symm, mul_inv_rev, inv_inv]
      rw [ez] at hcon
      simpa using hcon.inv_left.symm
    have hv : Commute (f m*m⁻¹) z := setLike_mul_comm (hd m hm') hza
    have h' := hv.inv_left.mul_left hcom
    simpa using h'.eq
  obtain ⟨a,ha,ea⟩ := gz_norm ham hg s z ⟨hza,hzc⟩ hzx
  have eap : f (x^p) = (a*y)^p := by
    have h := (gz_cross x y a hy ha.1 p).trans ea
    exact (mul_right_cancel h).symm
  have ea' : ∀ m ∈ M, f (x*m*x⁻¹) = a*y*f m*(a*y)⁻¹ := by
    intro m h
    have hcomm := mem_centralizer_iff.mp ha.2 _ (hf _ (s.norm _ h))
    calc
      _ = a * f (x*m*x⁻¹) * a⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
      _ = _ := by rw [hc _ h]; group
  obtain ⟨F,hF,form,fix,_⟩ := s.extend f (a*y) hm ea' eap
  refine ⟨F,hF,?_,fix⟩
  intro m h
  obtain ⟨b,hb,k,rfl⟩ := s.gen _ h
  rw [form _ hb, ← eq, map_mul, map_inv, map_mul, map_pow, map_mul, (eq _).mpr ha.1,
    one_mul, map_mul, map_pow, ef _ hb, ey, mul_inv_cancel]
section Descent
variable (A M : Subgroup P) [na : A.Normal] [IsMulCommutative A]
def gzDer : Subgroup (P → P) where
  carrier := {d | (∀ m ∈ M, d m ∈ A) ∧ (∀ a ∈ A, d a = 1) ∧
    ∀ m ∈ M, ∀ n ∈ M, d (m*n) = d m * (m * d n * m⁻¹)}
  one_mem' := ⟨fun _ _ => A.one_mem,fun _ _ => rfl,by simp⟩
  mul_mem' := by
    intro d e hd he
    refine ⟨fun m hm => A.mul_mem (hd.1 m hm) (he.1 m hm),
      fun a ha => by simp [hd.2.1 a ha, he.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.mul_apply,hd.2.2 _ hm _ hn,he.2.2 _ hm _ hn]
    rw [mul_assoc (d m), ← mul_assoc _ (e m), setLike_mul_comm
      (na.conj_mem _ (hd.1 _ hn) m) (he.1 _ hm)]
    group
  inv_mem' := by
    intro d hd
    refine ⟨fun m hm => A.inv_mem (hd.1 m hm),fun a ha => by simp [hd.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.inv_apply,hd.2.2 _ hm _ hn]
    rw [setLike_mul_comm (hd.1 _ hm) (na.conj_mem _ (hd.1 _ hn) m)]
    group
def gzB : Subgroup (gzDer A M) where
  carrier := {d | ∃ a ∈ A, ∀ m ∈ M, (d : P → P) m = a*m*a⁻¹*m⁻¹}
  one_mem' := ⟨1,A.one_mem,fun _ _ => by simp⟩
  mul_mem' := by
    rintro d e ⟨a,ha,hd⟩ ⟨b,hb,he⟩
    refine ⟨a*b,A.mul_mem ha hb,fun m hm => ?_⟩
    change (d : P → P) m * (e : P → P) m = _
    rw [hd m hm, he m hm]
    have hcomm := setLike_mul_comm (na.conj_mem _ (A.inv_mem ha) m)
      (A.mul_mem hb (na.conj_mem _ (A.inv_mem hb) m))
    calc
      _ = a * ((m*a⁻¹*m⁻¹) * (b*(m*b⁻¹*m⁻¹))) := by group
      _ = _ := by rw [hcomm]; group
  inv_mem' := by
    rintro d ⟨a,ha,hd⟩
    refine ⟨a⁻¹,A.inv_mem ha,fun m hm => ?_⟩
    change ((d : P → P) m)⁻¹ = _
    rw [hd m hm, show a*m*a⁻¹*m⁻¹ = a*(m*a⁻¹*m⁻¹) by group,
      setLike_mul_comm ha (na.conj_mem _ (A.inv_mem ha) m)]
    group
theorem gzB_normal : (gzB A M).Normal := by
  refine ⟨fun d hd e => ?_⟩
  obtain ⟨a,ha,h⟩ := hd
  refine ⟨a,ha,fun m hm => ?_⟩
  change (e : P → P) m * (d : P → P) m * ((e : P → P) m)⁻¹ = _
  rw [setLike_mul_comm (e.2.1 _ hm) (d.2.1 _ hm), mul_inv_cancel_right, h _ hm]
def gzTurn (g : normalizer (M : Set P)) : gzDer A M →* gzDer A M :=
  MonoidHom.mk' (fun d =>
    ⟨fun m => MulAut.conj (g:P) ((d : P → P) (MulAut.conj (g:P)⁻¹ m)), by
      have hb : ∀ m ∈ M, MulAut.conj (g:P)⁻¹ m ∈ M := fun m hm =>
        (mem_normalizer_iff.mp ((normalizer (M : Set P)).inv_mem g.2) _).mp hm
      refine ⟨fun m hm => na.conj_mem _ (d.2.1 _ (hb m hm)) _, ?_, ?_⟩
      · intro a ha
        dsimp only
        rw [d.2.2.1 (MulAut.conj (g:P)⁻¹ a) (na.conj_mem _ ha (g:P)⁻¹), map_one]
      · intro m hm n hn
        dsimp only
        rw [map_mul, d.2.2.2 _ (hb _ hm) _ (hb _ hn)]
        simp only [MulAut.conj_apply]
        group⟩) (by
      intro d e
      apply Subtype.ext
      funext m
      exact map_mul (MulAut.conj (g:P)) _ _)
theorem gzTurn_pres (g : normalizer (M : Set P)) :
    gzB A M ≤ (gzB A M).comap (gzTurn A M g) := by
  rintro d ⟨a,ha,h⟩
  refine ⟨(g:P)*a*(g:P)⁻¹,na.conj_mem _ ha _, fun m hm => ?_⟩
  change (g:P) * (d : P → P) ((g:P)⁻¹*m*(g:P)⁻¹⁻¹) * (g:P)⁻¹ = _
  rw [inv_inv,h _ ((mem_normalizer_iff''.mp g.2 _).mp hm)]
  group
theorem gz_fixed [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hb : gzB A M ≠ ⊤) (x : normalizer (M : Set P)) :
    ∃ d : gzDer A M, d ∉ gzB A M ∧
      gzTurn A M x d / d ∈ gzB A M := by
  have : Fact p.Prime := ⟨hp⟩
  have := gzB_normal A M
  let D := gzDer A M
  let B := gzB A M
  let W := normalizer (M : Set P)
  let T : W → (D ⧸ B →* D ⧸ B) :=
    fun g => QuotientGroup.map B B (gzTurn A M g) (gzTurn_pres A M g)
  let _ : MulAction W (D ⧸ B) :=
    { smul := fun g q => T g q
      one_smul := by
        intro q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        change T 1 _ = _
        have he : gzTurn A M 1 d = d := by
          apply Subtype.ext
          funext m
          change (1:P) * (d : P → P) ((1:P)⁻¹*m*(1:P)⁻¹⁻¹) * 1⁻¹ = (d : P → P) m
          simp
        exact congrArg (QuotientGroup.mk' B) he
      mul_smul := by
        intro g h q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        suffices gzTurn A M (g*h) d = gzTurn A M g (gzTurn A M h d) from
          congrArg (QuotientGroup.mk' B) this
        apply Subtype.ext
        funext m
        change ((g:P)*h) * (d : P → P) (((g:P)*h)⁻¹*m*((g:P)*h)⁻¹⁻¹) * ((g:P)*h)⁻¹ =
          (g:P)*((h:P)*(d : P → P) ((h:P)⁻¹*((g:P)⁻¹*m*(g:P)⁻¹⁻¹)*(h:P)⁻¹⁻¹)*(h:P)⁻¹)*(g:P)⁻¹
        simp only [mul_inv_rev,inv_inv,mul_assoc] }
  have hpi : IsPGroup p (P → P) := by
    obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
    exact fun f => ⟨k,funext fun a => by rw [Pi.pow_apply, hk, Pi.one_apply]⟩
  have ht : Nontrivial (D ⧸ B) := by
    rw [← not_subsingleton_iff_nontrivial]
    exact fun h => hb (QuotientGroup.subgroup_eq_top_of_subsingleton B h)
  obtain ⟨n,hn,he⟩ := ((hpi.to_subgroup D).to_quotient B).nontrivial_iff_card.mp ht
  obtain ⟨q,hq,hne⟩ := (hP.to_subgroup W).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (D ⧸ B) (by rw [he]; exact dvd_pow_self p hn.ne') (a := 1) (fun g => map_one (T g))
  obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨d,fun h => hne ((QuotientGroup.eq_one_iff d).mpr h).symm,?_⟩
  exact QuotientGroup.eq_iff_div_mem.mp (show (↑(gzTurn A M x d) : D ⧸ B) = ↑d from hq x)
end Descent
theorem gz_down [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p) :
    gzGood A M := by
  have hb : gzB A M = ⊤ := by
    by_contra h
    have hxi : x⁻¹ ∈ normalizer (M : Set P) := by
      apply (normalizer (M : Set P)).inv_mem
      rw [mem_normalizer_iff]
      intro m
      exact ⟨s.norm m,fun hm => by simpa [mul_assoc] using s.back _ hm⟩
    obtain ⟨d,hnd,a,ha,e⟩ := gz_fixed A M hp hP h ⟨x⁻¹,hxi⟩
    let f := fun m => (d : P → P) m * m
    have hm : ∀ m ∈ M, ∀ n ∈ M, f (m*n) = f m*f n := by
      intro m hm n hn
      unfold f
      rw [d.2.2.2 _ hm _ hn]; group
    have hd : ∀ m ∈ M, f m*m⁻¹ ∈ A := fun m hm => by simpa [f] using d.2.1 _ hm
    have hi : ∀ m ∈ M, f (x*m*x⁻¹) = x*a*f m*(x*a)⁻¹ := by
      intro m hmem
      have he := e m hmem
      change (x⁻¹*(d : P → P) (x⁻¹⁻¹*m*x⁻¹⁻¹⁻¹)*x⁻¹⁻¹) / (d : P → P) m = _ at he
      simp only [inv_inv,div_eq_mul_inv] at he
      have hh := mul_inv_eq_iff_eq_mul.mp he
      have hc := setLike_mul_comm (A.mul_mem ha (na.conj_mem _ (A.inv_mem ha) m))
        (d.2.1 _ hmem)
      unfold f
      calc
        _ = x * (x⁻¹*(d : P → P) (x*m*x⁻¹)*x) * m*x⁻¹ := by group
        _ = x * ((a*(m*a⁻¹*m⁻¹)) * (d : P → P) m) * m*x⁻¹ := by rw [hh]; group
        _ = _ := by rw [hc, ← mul_assoc ((d : P → P) m) a,
          setLike_mul_comm (d.2.1 _ hmem) ha]; group
    obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham hg s f hm hd ⟨x*a,na.conj_mem _ ha _,hi⟩
    obtain ⟨b,hb,hbe⟩ := hg F hF dF (fun c hc => by rw [eF _ (ham hc)]; simp [f,d.2.2.1 c hc])
    apply hnd
    refine ⟨b,hb,fun m hm' => ?_⟩
    have hh := (eF m hm').symm.trans (hbe m (s.le hm'))
    change (d : P → P) m * m = b*m*b⁻¹ at hh
    rw [← hh, mul_inv_cancel_right]
  intro f hm hd he
  let d : gzDer A M := ⟨fun m => f m*m⁻¹,hd,fun a ha => by simp [he _ ha],
    fun m hm' n hn => by dsimp only; rw [hm _ hm' _ hn]; group⟩
  have h : d ∈ gzB A M := by rw [hb]; trivial
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,fun m hm' => mul_right_cancel (show f m*m⁻¹ = a*m*a⁻¹*m⁻¹ from e _ hm')⟩
theorem gz_descent [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A] (hg : gzGood A ⊤)
    (N : Subgroup P) (hn : A ≤ N) : gzGood A N := by
  by_contra h
  let S := {M : Subgroup P | A ≤ M ∧ ¬ gzGood A M}
  obtain ⟨M,⟨ham,hbad⟩,hmax⟩ := S.toFinite.exists_maximal ⟨N,hn,h⟩
  have hm : M ≠ ⊤ := fun he => hbad (he.symm ▸ hg)
  obtain ⟨K,x,s,hlt⟩ := gz_step hp hP hm
  apply hbad
  refine gz_down hp hP ham ?_ s
  by_contra hk
  exact hlt.not_ge (hmax (show K ∈ S from ⟨ham.trans s.le,hk⟩) s.le)
theorem gz_compare {A M : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (_ham : A ≤ M) (hg : gzGood A M) {x : P} (hx : ∀ a ∈ M, x*a*x⁻¹ ∈ M)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A) (he : ∀ a ∈ A, f a = 1) :
    ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹ := by
  let g : P → P := fun a => x⁻¹ * f (x*a*x⁻¹) * x
  have gm : ∀ a ∈ M, ∀ b ∈ M, g (a*b) = g a * g b := by
    intro a ha b hb
    unfold g
    rw [show x*(a*b)*x⁻¹ = x*a*x⁻¹*(x*b*x⁻¹) by group, hm _ (hx a ha) _ (hx b hb)]
    group
  have gd : ∀ a ∈ M, g a * a⁻¹ ∈ A := by
    intro a ha
    convert na.conj_mem' _ (hd _ (hx a ha)) x using 1
    unfold g
    group
  have hf : ∀ a ∈ M, a * (f a)⁻¹ ∈ A := by
    intro a ha
    simpa using A.inv_mem (hd a ha)
  let d := fun a => g a * (f a)⁻¹ * a
  have hd' : ∀ a ∈ M, d a*a⁻¹ ∈ A := by
    intro a ha
    simpa [d, mul_assoc] using A.mul_mem (gd a ha) (hf a ha)
  have dm : ∀ a ∈ M, ∀ b ∈ M, d (a*b) = d a * d b := by
    intro a ha b hb
    have hh : (f a)⁻¹ * a ∈ A := by
      simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
    have hk : g b * (f b)⁻¹ ∈ A := by simpa [d] using hd' b hb
    have e := setLike_mul_comm hh hk
    unfold d
    rw [gm _ ha _ hb, hm _ ha _ hb]
    calc
      _ = g a * ((g b*(f b)⁻¹) * ((f a)⁻¹*a)) * b := by group
      _ = _ := by rw [← e]; group
  have de : ∀ a ∈ A, d a = a := by
    intro a ha
    simp [d, g, he _ (na.conj_mem _ ha _), he a ha]
  obtain ⟨c,hc,hc'⟩ := hg d dm hd' de
  refine ⟨x*c, na.conj_mem _ hc _, fun a ha => ?_⟩
  have hh : (f a)⁻¹*a ∈ A := by simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
  have e := hc' a ha
  change x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a = c*a*c⁻¹ at e
  have hcomm := setLike_mul_comm (A.inv_mem hc) hh
  calc
    f (x*a*x⁻¹) = x * (x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by group
    _ = x * (c*f a * (c⁻¹ * ((f a)⁻¹*a))) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by
      rw [e, hcomm]; group
    _ = _ := by group
theorem gz_complement [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N) :
    ∃ f : P →* P, (∀ a ∈ A, f a = 1) ∧ ∀ a, f a * a⁻¹ ∈ A := by
  let S := {M : Subgroup P | A ≤ M ∧ ∃ f : P → P,
    (∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b) ∧
    (∀ a ∈ M, f a * a⁻¹ ∈ A) ∧ (∀ a ∈ A, f a = 1)}
  have hs : S.Nonempty := ⟨A,le_rfl,fun _ => 1,by simp,fun a ha => by simpa using ha,
    fun _ _ => rfl⟩
  obtain ⟨M,⟨ham,f,hm,hd,he⟩,hmax⟩ := S.toFinite.exists_maximal hs
  by_cases ht : M = ⊤
  · subst M
    exact ⟨MonoidHom.mk' f (fun a b => hm a trivial b trivial),he,fun a => hd a trivial⟩
  obtain ⟨N,x,s,hlt⟩ := gz_step hp hP ht
  have han := ham.trans s.le
  obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham (hg N han) s f hm hd
    (gz_compare ham (hg _ ham) s.norm f hm hd he)
  exact (hlt.not_ge (hmax (show N ∈ S from ⟨han,F,hF,dF,fun a ha =>
    (eF a (ham ha)).trans (he a ha)⟩) s.le)).elim
theorem gz_split [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N) (ha : A ≠ ⊥)
    (hz : Nat.card (center P) = p) :
    ∃ f : P →* P, (∀ x, f x ∈ center P) ∧ ∃ a ∈ A, f a ≠ 1 := by
  obtain ⟨f,he,hd⟩ := gz_complement hp hP A hg
  obtain ⟨z,hzA,hz',hne⟩ := gz_central_hit hp hP A ha
  have hproper : f.range ≠ ⊤ := by
    intro e
    have hs : Function.Surjective f := MonoidHom.range_eq_top.mp e
    exact hne (Finite.injective_iff_surjective.mpr hs ((he z hzA).trans (map_one f).symm))
  obtain ⟨M,hm,hle⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left hproper
  obtain ⟨N,x,s,hs⟩ := gz_step hp hP hm.1
  have hN := hm.2 N hs
  subst N
  obtain ⟨F,hF,hform,hfix,hx⟩ := s.extend (fun _ => 1) z (by simp) (by simp)
    (gz_cpow hz hz').symm
  let g := MonoidHom.mk' F (fun a b => hF a trivial b trivial)
  refine ⟨g, fun a => ?_, f x * x⁻¹, hd x, ?_⟩
  · obtain ⟨b,hb,k,rfl⟩ := s.gen a trivial
    change F _ ∈ center P
    rw [hform b hb k, one_mul]
    exact (center P).pow_mem hz' k
  · have eh : g (f x) = 1 := hfix _ (hle ⟨x,rfl⟩)
    have ex : g x = z := hx
    rw [map_mul, map_inv, eh, ex, one_mul, inv_ne_one]
    exact hne
theorem gz_cyclic [Finite P] (hp : p.Prime) (_hP : IsPGroup p P)
    (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N)
    (t : P) (ht : t ∉ A) (htp : t^p ∈ A)
    (u : P) (hu : u ∈ A) (h : (u*t)^p = t^p) :
    ∃ a ∈ A, u*t = a*t*a⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let N := A ⊔ zpowers t
  let q := QuotientGroup.mk' A
  have he : ∀ x : P, q x = 1 ↔ x ∈ A := fun x => QuotientGroup.eq_one_iff x
  have ht' : orderOf (q t) = p := orderOf_eq_prime (by rw [← map_pow, he]; exact htp)
    (fun e => ht ((he _).mp e))
  have s : GzStep A N t p := by
    refine ⟨le_sup_left, (show zpowers t ≤ N from le_sup_right) (mem_zpowers t), ?_,
      fun a ha => na.conj_mem _ ha _, ?_⟩
    · intro n hn
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hn
      obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hb
      exact ⟨a,ha,k,rfl⟩
    · intro k
      rw [← he, map_pow, ← orderOf_dvd_iff_pow_eq_one, ht']
  have hc : ∀ a ∈ A, id (t*a*t⁻¹) = (u*t) * id a * (u*t)⁻¹ := by
    intro a ha
    change t*a*t⁻¹ = u*t*a*(u*t)⁻¹
    calc t*a*t⁻¹ = u*(t*a*t⁻¹)*u⁻¹ := by
            rw [setLike_mul_comm hu (na.conj_mem _ ha t), mul_inv_cancel_right]
      _ = _ := by group
  obtain ⟨f,hf,hform,hfix,hft⟩ := s.extend id (u*t) (fun _ _ _ _ => rfl) hc h.symm
  have hd : ∀ x ∈ N, f x * x⁻¹ ∈ A := by
    intro x hx
    obtain ⟨a,ha,k,rfl⟩ := s.gen _ hx
    rw [hform _ ha, ← he, map_mul, map_inv, map_mul, map_pow, map_mul, (he _).mpr hu,
      one_mul, map_mul, map_pow, id_eq, mul_inv_cancel]
  obtain ⟨a,ha,heq⟩ := hg N s.le f hf hd hfix
  exact ⟨a,ha,hft.symm.trans (heq _ s.mem)⟩
theorem gz_probe [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (_hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) = p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹))
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (MulAut.conj : P →* MulAut P).range) :
    gzProbe p P := by
  intro x y hx hy hxy
  obtain ⟨A,hza,hxA,hyA,na,ca,ha⟩ := gz_maximal hp hP x y hx hy hxy
  have hg := gz_descent hp hP A (gz_good hP A ha hall)
  have hab : A ≠ ⊥ := by
    intro he
    have hzb : center P = ⊥ := eq_bot_iff.mpr (he ▸ hza)
    rw [hzb, card_bot] at hz
    exact hp.ne_one hz.symm
  obtain ⟨f,hf,a,ha',hne⟩ := gz_split hp hP A hg hab hz
  obtain ⟨t,ht⟩ := hc f hf
  have hs : gzSecond t := fun x => ⟨f x, hf x, by rw [ht, MulAut.conj_apply]; group⟩
  have hnt : t ∉ A := by
    intro htA
    apply hne
    rw [ht, setLike_mul_comm htA ha']
    group
  refine ⟨A,t,hza,hxA,hyA,hs,hnt,fun u hu e => ?_⟩
  obtain ⟨b,_,hb⟩ := gz_cyclic hp hP A hg t hnt (hza (hs.central hz)) u hu e
  obtain ⟨v,hv,ev⟩ := hs b
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ev
  have hv' : u = v⁻¹ := by
    apply mul_right_cancel (b := t)
    rw [hb]
    calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [mem_center_iff.mp hv b]; group
      _ = v⁻¹*t := by rw [← ev]; group
  rw [hv']
  exact (center P).inv_mem hv
theorem gaschutz_core [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  by_contra h
  push Not at h
  have hZ := gz_center_card hp hP hn hz
  exact gz_finish hp hZ (gz_probe hp hP hn hZ hc h)
theorem gaschutz_outer [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) :
    ∃ H : Subgroup (MulAut P), IsPGroup p H ∧ ¬ H ≤ (MulAut.conj : P →* MulAut P).range := by
  by_cases hc : ∀ f : P →* P, (∀ x, f x ∈ center P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹)
  · exact gaschutz_core hp hP hn hz hc
  · push Not at hc
    obtain ⟨f, hf, hnc⟩ := hc
    exact gz_central_outer hp hP hn hz f hf (by push Not; exact hnc)
theorem gaschutz_order [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card P ≤ Nat.card (MulAut P) := by
  obtain ⟨H, hH, hn'⟩ := gaschutz_outer hp hP hn hz
  have h1 := card_inn_mul_center (P := P)
  have h2 := p_mul_inn_le hp hP H hH hn'
  calc Nat.card P = Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) := h1.symm
    _ ≤ Nat.card (MulAut.conj : P →* MulAut P).range * p := Nat.mul_le_mul_left _ hz
    _ = p * Nat.card (MulAut.conj : P →* MulAut P).range := mul_comm _ _
    _ ≤ Nat.card (MulAut P) := h2
end GaschutzOrder
end Proved_gaschutz_order
section Proved_muller_r1
section MullerR1
variable {p : ℕ} {P : Type} [Group P]
namespace MullerR1
theorem mr_coatom_hom [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsCoatom M) {Z : Type} [Group Z] (hZ : Nat.card Z = p) :
    ∃ f : P →* Z, ∀ x, f x = 1 ↔ x ∈ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hN : M.Normal := (Group.normalizerCondition_of_isNilpotent).normal_of_coatom M hM
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  have hnt : Nontrivial (P ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h)
  obtain ⟨n, hn, hc⟩ := hQ.nontrivial_iff_card.mp hnt
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let H := (zpowers g).comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun he => ?_)
    · change (QuotientGroup.mk' M x) ∈ zpowers g
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
      have hxH : x ∈ H := by
        change (QuotientGroup.mk' M x) ∈ zpowers g
        rw [QuotientGroup.mk'_apply, hx]
        exact mem_zpowers g
      rw [← he] at hxH
      have h1 : g = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxH
      rw [h1, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
  have hHtop : H = ⊤ := hM.2 H hMH
  have hall : ∀ q : P ⧸ M, q ∈ zpowers g := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : x ∈ H := hHtop ▸ mem_top x
    exact hx
  have hcard : Nat.card (P ⧸ M) = p := (orderOf_eq_card_of_forall_mem_zpowers hall).symm.trans hg
  let e := mulEquivOfPrimeCardEq hcard hZ
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun x => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x
theorem mr_shift (F : P →* P) (h : ∀ x, F x ∈ center P) (hk : ∀ x, F (F x) = 1) :
    ∃ a : MulAut P, ∀ x, a x = x * F x := by
  let a : MulAut P :=
    { toFun := fun x => x * F x
      invFun := fun x => x / F x
      left_inv := by intro x; simp [hk]
      right_inv := by intro x; simp [hk]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y,
          mul_assoc] }
  exact ⟨a, fun _ => rfl⟩
theorem mr_center_map (α : MulAut P) {z : P} (hz : z ∈ center P) : α z ∈ center P := by
  rw [mem_center_iff] at hz ⊢
  intro g
  have : g = α (α.symm g) := (MulEquiv.apply_symm_apply α g).symm
  rw [this, ← map_mul, ← map_mul, hz]
theorem mr_fixZ [Finite P] [hp : Fact p.Prime] (hA : IsPGroup p (MulAut P))
    (hZ : Nat.card (center P) = p) (α : MulAut P) : ∀ z ∈ center P, α z = z := by
  intro z hz
  by_cases h1 : z = 1
  · rw [h1, map_one]
  have hzp : z ^ p = 1 := by
    have := pow_card_eq_one' (x := (⟨z, hz⟩ : center P))
    rw [hZ] at this
    exact congrArg Subtype.val this
  have hoz : orderOf z = p := orderOf_eq_prime hzp h1
  have hle : zpowers z ≤ center P := zpowers_le.mpr hz
  have heq : zpowers z = center P :=
    eq_of_le_of_card_ge hle (by rw [hZ, Nat.card_zpowers, hoz])
  have hαz : α z ∈ zpowers z := heq ▸ mr_center_map α hz
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hαz
  simp only at hk
  have hn : ∀ n : ℕ, (α ^ n) z = z ^ (k ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_pow, ← hk, ← pow_mul, pow_succ', mul_comm]
  have : Finite (MulAut P) := inferInstance
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  have h1' : z ^ (k ^ p ^ m) = z ^ 1 := by
    rw [← hn, ← hm, pow_card_eq_one', pow_one, MulAut.one_apply]
  rw [pow_eq_pow_iff_modEq, hoz] at h1'
  have h2 : ((k ^ p ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1'
  rw [Nat.cast_pow, ZMod.pow_card_pow] at h2
  have h3 : k ≡ 1 [MOD orderOf z] := hoz ▸ (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
  rw [← hk, (pow_eq_pow_iff_modEq).mpr h3, pow_one]
theorem mr_top_of_index (A : Type) [Group A] {H K : Subgroup A} (hp : p.Prime) (hHK : H ≤ K)
    (hi : H.index = p) (hK : ¬ K ≤ H) : K = ⊤ := by
  have h := relIndex_mul_index hHK
  rw [hi] at h
  have hd : K.index ∣ p := Dvd.intro_left _ h
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · exact index_eq_one.mp h1
  · rw [h1] at h
    have : H.relIndex K = 1 := by
      have := hp.pos
      nlinarith
    exact absurd (relIndex_eq_one.mp this) hK
theorem mr_ker_conj : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h g
    have := congrArg (fun a : MulAut P => a g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext g
    rw [MulAut.conj_apply, MulAut.one_apply, ← h g, mul_inv_cancel_right]
theorem mr_inn_index [Finite P] (hcard : Nat.card (MulAut P) = Nat.card P) :
    (MulAut.conj : P →* MulAut P).range.index = Nat.card (center P) := by
  have h1 := (MulAut.conj : P →* MulAut P).range.card_mul_index
  have h2 := (center P).card_mul_index
  have h3 := Subgroup.index_ker (MulAut.conj : P →* MulAut P)
  rw [mr_ker_conj] at h3
  rw [hcard, ← h3, ← h2, mul_comm] at h1
  have : 0 < (center P).index := Nat.pos_of_ne_zero (FiniteIndex.index_ne_zero)
  exact Nat.eq_of_mul_eq_mul_right this h1
theorem mr_autPow (a : MulAut P) {x z : P} (h : a x = x * z) (hz : a z = z) (n : ℕ) :
    (a ^ n) x = x * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, h, map_pow, hz, mul_assoc, ← pow_succ']
theorem mr_key [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsCyclic P) (hZ : Nat.card (center P) = p) (hZF : center P ≤ frattini P)
    (α : MulAut P) (hα : ∀ x, x⁻¹ * α x ∈ frattini P)
    (htop : ∀ K : Subgroup (MulAut P), (MulAut.conj : P →* MulAut P).range ≤ K → α ∈ K →
      K = ⊤) :
    p < Nat.card (center (MulAut P)) := by
  have hcent : ∀ M : Subgroup P, IsCoatom M → ∃ τ ∈ center (MulAut P), ∃ F : P →* P,
      (∀ x, τ x = x * F x) ∧ (∀ x, F x = 1 ↔ x ∈ M) ∧ (∀ x, F x ∈ center P) := by
    intro M hM
    obtain ⟨f, hf⟩ := mr_coatom_hom hP hM hZ
    let F : P →* P := (center P).subtype.comp f
    have hFc : ∀ x, F x ∈ center P := fun x => (f x).2
    have hF1 : ∀ x, F x = 1 ↔ x ∈ M := by
      intro x
      rw [← hf x]
      simp [F]
    have hΦ : ∀ x ∈ frattini P, F x = 1 := fun x hx => (hF1 x).mpr (frattini_le_coatom hM hx)
    have hk : ∀ x, F (F x) = 1 := fun x => hΦ _ (hZF (hFc x))
    obtain ⟨τ, hτ⟩ := mr_shift F hFc hk
    refine ⟨τ, ?_, F, hτ, hF1, hFc⟩
    have hK : centralizer {τ} = ⊤ := by
      apply htop
      · rintro _ ⟨g, rfl⟩
        rw [mem_centralizer_singleton_iff]
        ext x
        rw [MulAut.mul_apply, MulAut.mul_apply, hτ, MulAut.conj_apply, MulAut.conj_apply, hτ,
          map_mul, map_mul, map_inv]
        have c1 := mem_center_iff.mp (hFc x) g⁻¹
        have c2 := mem_center_iff.mp (hFc g) (F x)
        rw [← c2, mul_inv_cancel_right]
        simp only [mul_assoc]
        rw [c1]
      · rw [mem_centralizer_singleton_iff]
        ext x
        rw [MulAut.mul_apply, MulAut.mul_apply, hτ, hτ, map_mul,
          mr_fixZ hA hZ α _ (hFc x)]
        congr 1
        have : α x = x * (x⁻¹ * α x) := by group
        rw [this, map_mul, hΦ _ (hα x), mul_one]
    rw [mem_center_iff]
    intro g
    have hg : g ∈ centralizer {τ} := hK ▸ mem_top g
    rw [mem_centralizer_singleton_iff] at hg
    exact hg
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hn isCyclic_of_subsingleton
  obtain ⟨M1, hM1, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_ne_top
  obtain ⟨y, hy⟩ : ∃ y, y ∉ M1 := by
    by_contra h
    push Not at h
    exact hM1.1 (eq_top_iff.mpr fun y _ => h y)
  have hzy : zpowers y ≠ ⊤ := fun h => hn ⟨⟨y, fun x => (h ▸ mem_top x : x ∈ zpowers y)⟩⟩
  obtain ⟨M2, hM2, hyM2⟩ := (eq_top_or_exists_le_coatom (zpowers y)).resolve_left hzy
  obtain ⟨x, hx1, hx2⟩ : ∃ x, x ∈ M1 ∧ x ∉ M2 := by
    by_contra h
    push Not at h
    rcases hM1.le_iff.mp h with h' | h'
    · exact hM2.1 h'
    · exact hy (h' ▸ hyM2 (mem_zpowers y))
  obtain ⟨τ1, hτ1c, F1, hτ1, hF1, hF1c⟩ := hcent M1 hM1
  obtain ⟨τ2, hτ2c, F2, hτ2, hF2, -⟩ := hcent M2 hM2
  by_contra hle
  push Not at hle
  have hτ1ne : τ1 ≠ 1 := by
    intro h
    have := hτ1 y
    rw [h, MulAut.one_apply, left_eq_mul] at this
    exact hy ((hF1 y).mp this)
  obtain ⟨k, hk⟩ := (hA.to_subgroup (center (MulAut P))).exists_card_eq
  have hcard : Nat.card (center (MulAut P)) = p := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exfalso
        rw [pow_zero] at hk
        have := eq_bot_of_card_eq _ hk
        exact hτ1ne (mem_bot.mp (this ▸ hτ1c))
      · rw [hk, pow_one]
    · exfalso
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos h
      have : p < p ^ 2 := by
        rw [sq]; exact lt_mul_left hp.out.pos hp.out.one_lt
      omega
  have hτ1p : τ1 ^ p = 1 := by
    have := pow_card_eq_one' (x := (⟨τ1, hτ1c⟩ : center (MulAut P)))
    rw [hcard] at this
    exact congrArg Subtype.val this
  have hcy : zpowers τ1 = center (MulAut P) :=
    eq_of_le_of_card_ge (zpowers_le.mpr hτ1c)
      (by rw [hcard, Nat.card_zpowers, orderOf_eq_prime hτ1p hτ1ne])
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hcy ▸ hτ2c : τ2 ∈ zpowers τ1)
  simp only at hj
  have hfix : τ1 (F1 x) = F1 x := by
    rw [hτ1, (hF1 _).mpr (frattini_le_coatom hM1 (hZF (hF1c x))), mul_one]
  have h1 := mr_autPow τ1 (hτ1 x) hfix j
  rw [hj, hτ2, (hF1 x).mpr hx1, one_pow, mul_one, mul_eq_left] at h1
  exact hx2 ((hF2 x).mp h1)
section Extra
open scoped commutatorElement
variable [Finite P] [hp : Fact p.Prime]
theorem mr_class_two (hP : IsPGroup p P) (hZ : Nat.card (center P) = p)
    (hΦ : frattini P ≤ center P) :
    (∀ x y : P, ⁅x,y⁆ ∈ center P) ∧ ∀ x : P, x ^ p ∈ center P := by
  have aux (t : P) (ht : ∀ f : P →* center P, f t = 1) : t ∈ center P := by
    apply hΦ
    simp only [frattini, Order.radical, mem_iInf, Set.mem_ofPred_eq]
    intro M hM
    obtain ⟨f,hf⟩ := mr_coatom_hom hP hM hZ
    exact (hf _).mp (ht _)
  constructor
  · intro x y
    apply aux
    intro f
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (mem_center_iff.mp (f y).property (f x))
  · intro x
    apply aux
    intro f
    rw [map_pow, ← hZ]
    exact pow_card_eq_one'
omit hp in
private lemma mr_bdd {G : Type} [Group G] [Finite G] (h : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup G, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card G), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le h.one_lt (hk ▸ H.card_le_card_group)
theorem mr_coatom_index (hP : IsPGroup p P) (hZ : Nat.card (center P) = p)
    {M : Subgroup P} (hm : IsCoatom M) : M.index = p := by
  obtain ⟨f,hf⟩ := mr_coatom_hom hP hm hZ
  have he : M = f.ker := Subgroup.ext fun x => (hf x).symm
  have hd : M.index ∣ p := by
    rw [he, index_ker, ← hZ]
    exact f.range.card_subgroup_dvd_card
  exact ((Nat.dvd_prime hp.out).mp hd).resolve_left (one_lt_index_of_ne_top hm.1).ne'
theorem mr_elem_coatom (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (hr : eaRank p (MulAut P) = eaRank p P)
    (hZ : Nat.card (center P) = p) (hΦ : frattini P ≤ center P) :
    ∃ E : Subgroup P, IsCoatom E ∧ IsElemAb p E := by
  obtain ⟨hc,ht⟩ := mr_class_two hP hZ hΦ
  let c := (MulAut.conj : P →* MulAut P)
  have hi : IsElemAb p c.range := by
    constructor
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact MonoidHom.mem_ker.mp (show ⁅x,y⁆ ∈ c.ker by rw [mr_ker_conj]; exact hc x y)
    · rintro _ ⟨x,rfl⟩
      rw [← map_pow]
      exact MonoidHom.mem_ker.mp (show x ^ p ∈ c.ker by rw [mr_ker_conj]; exact ht x)
  obtain ⟨k,hk⟩ := (hA.to_subgroup c.range).exists_card_eq
  have hle : k ≤ eaRank p (MulAut P) := le_csSup (mr_bdd hp.out) ⟨c.range, hi, hk⟩
  rw [hr] at hle
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨E,hel,hE⟩ := Nat.sSup_mem hs (mr_bdd hp.out)
  have he : E ≠ ⊤ := by
    intro h
    exact hn ⟨⟨fun x y => hel.1 x (h.ge (mem_top _)) y (h.ge (mem_top _))⟩⟩
  obtain ⟨M,hm,hem⟩ := (eq_top_or_exists_le_coatom E).resolve_left he
  have hm' : Nat.card M = Nat.card c.range := by
    apply Nat.eq_of_mul_eq_mul_right hp.out.pos
    rw [← mr_coatom_index hP hZ hm, M.card_mul_index, mr_coatom_index hP hZ hm,
      ← hZ, ← index_ker, mr_ker_conj, index_mul_card]
  have h : E = M := eq_of_le_of_card_ge hem (by
    rw [hm',hk,hE]
    exact pow_le_pow_right₀ hp.out.one_lt.le hle)
  exact ⟨E,h.symm ▸ hm,hel⟩
theorem mr_split (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hZ : Nat.card (center P) = p) (hΦ : frattini P ≤ center P)
    {E : Subgroup P} (he : IsCoatom E) (hel : IsElemAb p E)
    {x : P} (hx : x ∉ E) :
    ∃ M K : Subgroup P, M.Normal ∧ M.IsComplement' K ∧ Nat.card K = p ∧
      IsMulCommutative M ∧ x ∈ M ∧ (∀ k : K, k ≠ 1 → ⁅k.val,x⁆ ≠ 1) ∧
      (∀ m ∈ M, ∃ n : ℤ, ∃ z ∈ center P, m = x ^ n * z) := by
  have gen (H : Subgroup P) (hle : E ≤ H) (hh : x ∈ H) : H = ⊤ :=
    he.2 H (lt_of_le_of_ne hle fun h => hx (h.ge hh))
  have cent (z : P) (hz : z ∈ E) (h : z * x = x * z) : z ∈ center P := by
    have ht : centralizer {z} = ⊤ :=
      gen _ (fun t ht => mem_centralizer_singleton_iff.mpr (hel.1 t ht z hz))
        (mem_centralizer_singleton_iff.mpr h.symm)
    exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (ht.ge (mem_top _))
  obtain ⟨y,hy,hny⟩ : ∃ y ∈ E, y * x ≠ x * y := by
    by_contra! h
    have hc : x ∈ center P := by
      have ht : centralizer {x} = ⊤ :=
        gen _ (fun t ht => mem_centralizer_singleton_iff.mpr (h t ht))
          (mem_centralizer_singleton_iff.mpr rfl)
      exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (ht.ge (mem_top _))
    exact hn (center_eq_top_iff.mp (gen _ (fun t ht => cent t ht (h t ht)) hc))
  have hc := (mr_class_two hP hZ hΦ).1
  let f : P →* center P :=
    { toFun := fun t => ⟨⁅t,x⁆,hc t x⟩
      map_one' := Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (by simp))
      map_mul' := by
        intro a b
        apply Subtype.ext
        change ⁅a*b,x⁆ = ⁅a,x⁆ * ⁅b,x⁆
        rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc b x) a,
          mul_inv_cancel_right, mem_center_iff.mp (hc a x) _] }
  have mem (t : P) : t ∈ f.ker ↔ t * x = x * t := by
    rw [MonoidHom.mem_ker, ← Subtype.val_inj, ← commutatorElement_eq_one_iff_mul_comm]
    rfl
  have hfy : f y ≠ 1 := fun h => hny ((mem y).mp h)
  have hr : f.range = ⊤ := eq_top_iff.mpr fun t _ =>
    (zpowers_le.mpr (show f y ∈ f.range from ⟨y,rfl⟩)) (mem_zpowers_of_prime_card hZ hfy)
  have hy1 : y ≠ 1 := fun h => hfy (h ▸ map_one f)
  have hk : Nat.card (zpowers y) = p := (Nat.card_zpowers _).trans
    (orderOf_eq_prime (hel.2 y hy) hy1)
  have hd : Disjoint f.ker (zpowers y) := by
    apply Subgroup.disjoint_def.mpr
    intro g hg hgy
    by_contra hg1
    obtain ⟨n,hn'⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hk
      (g := ⟨g,hgy⟩) (g' := ⟨y,mem_zpowers _⟩) (fun h => hg1 (congrArg Subtype.val h)))
    exact hfy (MonoidHom.mem_ker.mp ((show g ^ n = y from congrArg Subtype.val hn') ▸
      f.ker.zpow_mem hg n))
  have hs : f.ker.IsComplement' (zpowers y) := isComplement'_of_card_mul_and_disjoint
    (by rw [hk, ← hZ, ← f.ker.card_mul_index, index_ker, hr, card_top]) hd
  have hxm := (mem x).mpr rfl
  obtain ⟨u,hu⟩ := mr_coatom_hom hP he hZ
  have ux : u x ≠ 1 := fun h => hx ((hu x).mp h)
  have decomp (m : P) (hm : m ∈ f.ker) : ∃ n : ℤ, ∃ z ∈ center P, m = x ^ n * z := by
    obtain ⟨n,h⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card hZ ux (g' := u m))
    have hz : (x ^ n)⁻¹ * m ∈ E := (hu _).mp (by rw [map_mul,map_inv,map_zpow,h,inv_mul_cancel])
    refine ⟨n,_,cent _ hz ((mem _).mp (f.ker.mul_mem (f.ker.inv_mem
      (f.ker.zpow_mem hxm n)) hm)),(mul_inv_cancel_left _ _).symm⟩
  refine ⟨_,_,inferInstance,hs,hk,?_,hxm,?_,decomp⟩
  · constructor
    constructor
    intro a b
    apply Subtype.ext
    change a.val * b.val = b.val * a.val
    obtain ⟨n,z,hz,ha⟩ := decomp a a.property
    rw [ha]
    exact (((show Commute b.val x from (mem _).mp b.property).zpow_right n).mul_right
      (show Commute b.val z from mem_center_iff.mp hz _)).symm.eq
  · intro k hkn h
    exact hkn (Subtype.ext (Subgroup.disjoint_def.mp hd
      ((mem _).mpr (commutatorElement_eq_one_iff_mul_comm.mp h)) k.property))
open SemidirectProduct
def flipLeft {H L : Type} [Group H] [Group L] (φ : L →* MulAut H)
    (ha : IsMulCommutative H) : MulAut (H ⋊[φ] L) where
  toFun g := ⟨g.left⁻¹,g.right⟩
  invFun g := ⟨g.left⁻¹,g.right⟩
  left_inv g := SemidirectProduct.ext (inv_inv _) rfl
  right_inv g := SemidirectProduct.ext (inv_inv _) rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change (g.left * φ g.right h.left)⁻¹ = g.left⁻¹ * φ g.right h.left⁻¹
      rw [map_inv, mul_inv_rev, ha.is_comm.comm]
    · rfl
omit [Finite P] in
theorem mr_binary (hA : IsPGroup p (MulAut P)) (hn : ¬ IsMulCommutative P)
    {M K : Subgroup P} [M.Normal] (hc : M.IsComplement' K) (hk : Nat.card K = p)
    (ha : IsMulCommutative M) (hP : IsPGroup p P) : p = 2 := by
  by_contra hne
  have hcop := (Nat.coprime_primes hp.out Nat.prime_two).mpr hne
  let e := mulEquivSubgroup hc
  let φ := M.normalizerMonoidHom.comp (inclusion (show K ≤ normalizer M by
    rw [M.normalizer_eq_top]; exact le_top))
  let a := flipLeft φ ha
  have ht : a ^ 2 = 1 := by
    rw [sq]
    exact MulEquiv.ext fun g => SemidirectProduct.ext (inv_inv g.left) rfl
  have hi : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hA.of_equiv (MulAut.congr e.symm)).orderOf_coprime hcop a) dvd_rfl
    (orderOf_dvd_of_pow_eq_one ht))
  have hb : M = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hm : (⟨x,hx⟩ : M)⁻¹ = ⟨x,hx⟩ :=
      congrArg SemidirectProduct.left (DFunLike.congr_fun hi (inl (φ := φ) (⟨x,hx⟩ : M)))
    have ht' : x ^ 2 = 1 := by rw [sq, mul_eq_one_iff_inv_eq]; exact congrArg Subtype.val hm
    exact mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (hP.orderOf_coprime hcop x) dvd_rfl (orderOf_dvd_of_pow_eq_one ht')))
  have hcard : Nat.card P = p := by rw [← hc.card_mul_card, hb, hk]; simp
  have : IsCyclic P := isCyclic_of_prime_card hcard
  exact hn IsCyclic.isMulCommutative
theorem mr_affine {H L : Type} [Group H] [Group L] (φ : L →* MulAut H)
    (hk : Nat.card L = 2) (ha : IsMulCommutative H)
    (hi : ∀ k : L, k ≠ 1 → ∀ m : H, φ k m = m⁻¹)
    (hx : ∃ x : H, x ^ 2 ≠ 1) :
    ∃ F : H ⋊[φ] L →* MulAut (H ⋊[φ] L), Function.Injective F := by
  classical
  let t (a : H) (k : L) := if k = 1 then 1 else a
  have ht (a : H) (i j : L) : t a (i*j) = t a i * φ i (t a j) := by
    by_cases hi' : i = 1
    · simp [t,hi']
    by_cases hj : j = 1
    · simp [t,hj]
    have hij := ((Nat.card_eq_two_iff' (1 : L)).mp hk).unique hi' hj
    have h1 : i*j = 1 := by rw [← hij, ← sq, ← hk]; exact pow_card_eq_one'
    simp [t,h1,hi',hj,hi i hi']
  let act (w g : H ⋊[φ] L) : H ⋊[φ] L :=
    ⟨φ w.right g.left * t w.left g.right,g.right⟩
  have one (g : H ⋊[φ] L) : act 1 g = g := by
    refine SemidirectProduct.ext ?_ rfl
    change φ 1 g.left * t 1 g.right = g.left
    simp [t]
  have comp (w v g : H ⋊[φ] L) : act (w*v) g = act w (act v g) := by
    refine SemidirectProduct.ext ?_ rfl
    change φ (w.right*v.right) g.left * t (w.left * φ w.right v.left) g.right =
      φ w.right (φ v.right g.left * t v.left g.right) * t w.left g.right
    rw [map_mul, MulAut.mul_apply, map_mul, mul_assoc]
    by_cases hg : g.right = 1
    · simp [t,hg]
    simp only [t,if_neg hg]
    rw [ha.is_comm.comm w.left]
  have mult (w g h : H ⋊[φ] L) : act w (g*h) = act w g * act w h := by
    refine SemidirectProduct.ext ?_ rfl
    change φ w.right (g.left * φ g.right h.left) * t w.left (g.right * h.right) =
      φ w.right g.left * t w.left g.right *
        φ g.right (φ w.right h.left * t w.left h.right)
    have : IsCyclic L := isCyclic_of_prime_card hk
    have eq := (IsCyclic.isMulCommutative (α := L)).is_comm.comm w.right g.right
    rw [map_mul, ht, map_mul, ← MulAut.mul_apply, ← map_mul, eq, map_mul, MulAut.mul_apply]
    simp only [mul_assoc]
    rw [← mul_assoc (φ g.right (φ w.right h.left)), ha.is_comm.comm _ (t w.left g.right),
      mul_assoc]
  let F : H ⋊[φ] L →* MulAut (H ⋊[φ] L) :=
    { toFun := fun w =>
        { toFun := act w
          invFun := act w⁻¹
          left_inv := fun g => by rw [← comp,inv_mul_cancel,one]
          right_inv := fun g => by rw [← comp,mul_inv_cancel,one]
          map_mul' := mult w }
      map_one' := MulEquiv.ext one
      map_mul' := fun w v => MulEquiv.ext (comp w v) }
  refine ⟨F,(injective_iff_map_eq_one _).mpr ?_⟩
  intro w hw
  have he (g : H ⋊[φ] L) : φ w.right g.left * t w.left g.right = g.left :=
    congrArg SemidirectProduct.left (DFunLike.congr_fun hw g)
  obtain ⟨k,hk',-⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hk
  apply SemidirectProduct.ext
  · simpa [t,hk'] using he (inr k)
  · change w.right = 1
    by_contra hn
    obtain ⟨x,hx⟩ := hx
    apply hx
    rw [sq,mul_eq_one_iff_inv_eq]
    simpa [t,hi _ hn] using he (inl x)
omit hp in
theorem mr_dihedral {M K : Subgroup P} [M.Normal] (hc : M.IsComplement' K)
    (hk : Nat.card K = 2) (ha : IsMulCommutative M)
    (hi : ∀ k : K, k ≠ 1 → ∀ m : M, k.val * m.val * k.val⁻¹ = m.val⁻¹)
    (hx : ∃ x : M, x ^ 2 ≠ 1) (hcard : Nat.card (MulAut P) = Nat.card P) :
    Nonempty (MulAut P ≃* P) := by
  let φ := M.normalizerMonoidHom.comp (inclusion (show K ≤ normalizer M by
    rw [M.normalizer_eq_top]; exact le_top))
  let e := mulEquivSubgroup hc
  obtain ⟨F,hF⟩ := mr_affine φ hk ha (fun k h m => Subtype.ext (hi k h m)) hx
  let g := (MulAut.congr e).toMonoidHom.comp (F.comp e.symm.toMonoidHom)
  have hg : Function.Injective g := (MulAut.congr e).injective.comp (hF.comp e.symm.injective)
  exact ⟨(MulEquiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨hg,hcard.symm⟩)).symm⟩
theorem extraspecial_aut_pgroup (hP : IsPGroup p P)
    (hA : IsPGroup p (MulAut P)) (hn : ¬ IsMulCommutative P) (hZ : Nat.card (center P) = p)
    (hΦ : frattini P ≤ center P) (hr : eaRank p (MulAut P) = eaRank p P)
    (hcard : Nat.card (MulAut P) = Nat.card P) : Nonempty (MulAut P ≃* P) := by
  obtain ⟨E,he,hel⟩ := mr_elem_coatom hP hA hn hr hZ hΦ
  have hp2 : p = 2 := by
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! hall
      exact he.1 (eq_top_iff.mpr fun t _ => hall t)
    obtain ⟨M,K,hM,hc,hk,ha,-⟩ := mr_split hP hn hZ hΦ he hel hx
    exact mr_binary hA hn hc hk ha hP
  subst hp2
  obtain ⟨x,hx⟩ : ∃ x : P, x ^ 2 ≠ 1 := by
    by_contra! hall
    have inv (g : P) : g⁻¹ = g := mul_eq_one_iff_inv_eq.mp (by rw [← sq,hall])
    refine hn ⟨⟨fun a b => ?_⟩⟩
    exact (inv (a*b)).symm.trans ((mul_inv_rev a b).trans (by rw [inv,inv]))
  obtain ⟨M,K,hM,hc,hk,ha,hxm,hkm,hd⟩ :=
    mr_split hP hn hZ hΦ he hel (show x ∉ E from fun h => hx (hel.2 _ h))
  refine mr_dihedral hc hk ha ?_ ⟨⟨x,hxm⟩,fun h => hx (congrArg Subtype.val h)⟩ hcard
  intro k hkn m
  obtain ⟨hc',ht⟩ := mr_class_two hP hZ hΦ
  have hi : MulAut.conj k.val x = x⁻¹ := by
    have eq : ⁅k.val,x⁆ = (x ^ 2)⁻¹ := congrArg Subtype.val
      (((Nat.card_eq_two_iff' (1 : center P)).mp hZ).unique
        (y₁ := ⟨_,hc' k.val x⟩) (y₂ := ⟨_,(center P).inv_mem (ht x)⟩)
        (fun h => hkm k hkn (congrArg Subtype.val h))
        (fun h => hx (inv_eq_one.mp (congrArg Subtype.val h))))
    rw [conj_eq_commutatorElement_mul,eq,sq,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨n,z,hz,hm⟩ := hd m m.property
  have hz2 : z ^ 2 = 1 := by
    have h := pow_card_eq_one' (x := (⟨z,hz⟩ : center P))
    rw [hZ] at h
    exact congrArg Subtype.val h
  have hz' : z⁻¹ = z := mul_eq_one_iff_inv_eq.mp (by rwa [← sq])
  have hzfix : MulAut.conj k.val z = z := by
    rw [MulAut.conj_apply, mem_center_iff.mp hz, mul_inv_cancel_right]
  change MulAut.conj k.val m.val = m.val⁻¹
  rw [hm,map_mul,map_zpow,hi,hzfix,mul_inv_rev,hz',inv_zpow,mem_center_iff.mp hz]
end Extra
def gzSecond (x : P) : Prop := ∀ y : P, ∃ z ∈ center P, MulAut.conj x y = y * z
theorem gz_cpow [Finite P] (hz : Nat.card (center P) = p) {z : P} (h : z ∈ center P) :
    z ^ p = 1 := by
  have e : (⟨z, h⟩ : center P) ^ Nat.card (center P) = 1 := pow_card_eq_one'
  rw [hz] at e
  exact congrArg Subtype.val e
theorem gz_fix {z : P} (h : z ∈ center P) (x : P) : MulAut.conj x z = z := by
  rw [MulAut.conj_apply, mem_center_iff.mp h, mul_inv_cancel_right]
theorem gzSecond.mul {x t : P} (hx : gzSecond x) (ht : gzSecond t) : gzSecond (x*t) := by
  intro a
  obtain ⟨u, hu, eu⟩ := hx a
  obtain ⟨v, hv, ev⟩ := ht a
  refine ⟨u*v, (center P).mul_mem hu hv, ?_⟩
  rw [map_mul, MulAut.mul_apply, ev, map_mul, gz_fix hv, eu, mul_assoc]
theorem gzSecond.one : gzSecond (1 : P) :=
  fun a => ⟨1, (center P).one_mem, by simp⟩
theorem gzSecond.pow {x : P} (hx : gzSecond x) (n : ℕ) : gzSecond (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gzSecond.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx
theorem gzSecond.central [Finite P] {x : P} (hx : gzSecond x) (hz : Nat.card (center P) = p) :
    x ^ p ∈ center P := by
  rw [← mr_ker_conj, MonoidHom.mem_ker, map_pow]
  apply MulEquiv.ext
  intro a
  obtain ⟨z, hz', ez⟩ := hx a
  rw [mr_autPow _ ez (gz_fix hz' x), gz_cpow hz hz', mul_one, MulAut.one_apply]
theorem gz_enlarge (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (x : P) (hx : x ∈ centralizer (A : Set P))
    (he : ∀ g : P, g*x*g⁻¹*x⁻¹ ∈ A) :
    ∃ B : Subgroup P, A ≤ B ∧ x ∈ B ∧ B.Normal ∧ IsMulCommutative B := by
  let B := closure (insert x (A : Set P))
  have ha : A ≤ B := fun _ h => subset_closure (Set.mem_insert_of_mem _ h)
  have hb : x ∈ B := subset_closure (Set.mem_insert _ _)
  refine ⟨B, ha, hb, ⟨fun b h g => ?_⟩, ?_⟩
  · suffices B ≤ B.comap (MulAut.conj g).toMonoidHom from this h
    refine (closure_le _).mpr ?_
    intro a hat
    change g * a * g⁻¹ ∈ B
    rcases Set.mem_insert_iff.mp hat with rfl|hm
    · simpa using B.mul_mem (ha (he g)) hb
    · exact ha (na.conj_mem _ hm _)
  · refine Subgroup.isMulCommutative_closure ?_
    intro a ha' b hb'
    rcases Set.mem_insert_iff.mp ha' with rfl|ha'' <;>
      rcases Set.mem_insert_iff.mp hb' with rfl|hb''
    · rfl
    · exact (mem_centralizer_iff.mp hx _ hb'').symm
    · exact mem_centralizer_iff.mp hx _ ha''
    · exact setLike_mul_comm ha'' hb''
theorem gz_central_hit [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] (hn : A ≠ ⊥) : ∃ x ∈ A, x ∈ center P ∧ x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  obtain ⟨k, hk, e⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp ha
  obtain ⟨x,hx,hnx⟩ := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    A (by rw [e]; exact dvd_pow_self p hk.ne') (a := 1) (fun _ => smul_one _)
  refine ⟨x, x.2, mem_center_iff.mpr fun g => ?_, fun hh => hnx (Subtype.ext hh.symm)⟩
  have e' : g * (x : P) * g⁻¹ = (x : P) := congrArg Subtype.val (hx (ConjAct.toConjAct g))
  exact mul_inv_eq_iff_eq_mul.mp e'
theorem gz_maximal [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (x y : P) (hx : gzSecond x) (hy : gzSecond y) (hxy : x*y = y*x) :
    ∃ A : Subgroup P, center P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ A.Normal ∧
      IsMulCommutative A ∧ centralizer (A : Set P) ≤ A := by
  have hstep : ∀ z : P, gzSecond z → ∀ g : P, g*z*g⁻¹*z⁻¹ ∈ center P := by
    intro z hz g
    obtain ⟨v,hv,e⟩ := hz g
    rw [MulAut.conj_apply, mem_center_iff.mp hv] at e
    have e' : z*g*z⁻¹*g⁻¹ = v := by rw [e, mul_inv_cancel_right]
    rw [show g*z*g⁻¹*z⁻¹ = (z*g*z⁻¹*g⁻¹)⁻¹ by group, e']
    exact (center P).inv_mem hv
  obtain ⟨D,hD,hd,nd,cd⟩ := gz_enlarge (center P) x (by rw [centralizer_center]; trivial)
    (hstep x hx)
  let E := D ⊓ centralizer ({y} : Set P)
  have he : center P ≤ E := le_inf hD (center_le_centralizer _)
  have hxe : x ∈ E := ⟨hd, mem_centralizer_iff.mpr (by
    intro g hg
    obtain rfl : g = y := hg
    exact hxy.symm)⟩
  have ne : E.Normal := by
    refine ⟨fun a ha g => ⟨nd.conj_mem _ ha.1 _, ?_⟩⟩
    have hem : g⁻¹*y*g ∈ centralizer ({a} : Set P) := by
      have hya : y ∈ centralizer ({a} : Set P) := by
        rw [mem_centralizer_iff]
        rintro _ (rfl : _ = a)
        exact (mem_centralizer_iff.mp ha.2 y rfl).symm
      have hj := (center_le_centralizer ({a} : Set P)) (hstep y hy g⁻¹)
      simpa using (centralizer ({a} : Set P)).mul_mem hj hya
    have hcomm := mem_centralizer_iff.mp hem a rfl
    change g * a * g⁻¹ ∈ centralizer ({y} : Set P)
    rw [mem_centralizer_iff]
    intro b hb
    have eb : b = y := hb
    subst b
    calc y * (g * a * g⁻¹) = g * (g⁻¹*y*g * a) * g⁻¹ := by group
      _ = _ := by rw [← hcomm]; group
  have ce : IsMulCommutative E := le_centralizer_iff_isMulCommutative.mp
    ((show E ≤ D from inf_le_left).trans
      ((le_centralizer D).trans (centralizer_le (show (E : Set P) ⊆ D from inf_le_left))))
  obtain ⟨F,hf,hyf,nf,cf⟩ := gz_enlarge E y
    (mem_centralizer_iff.mpr fun a ha => (mem_centralizer_iff.mp ha.2 y rfl).symm)
    (fun g => he (hstep y hy g))
  let s := {A : Subgroup P | F ≤ A ∧ A.Normal ∧ IsMulCommutative A}
  obtain ⟨A,⟨hfa,na,ca⟩,hm⟩ := s.toFinite.exists_maximal
    (show s.Nonempty from ⟨F, le_rfl, nf, cf⟩)
  refine ⟨A, (he.trans hf).trans hfa, hfa (hf hxe), hfa hyf, na, ca, ?_⟩
  let q := QuotientGroup.mk' A
  let C := centralizer (A : Set P)
  have nc : (C.map q).Normal := Normal.map (by infer_instance : C.Normal) q
    (QuotientGroup.mk'_surjective _)
  by_contra hn
  have hne : C.map q ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, show q.ker = A from QuotientGroup.ker_mk' _]
    exact hn
  obtain ⟨_,⟨g,hg,rfl⟩,hc,hg'⟩ := gz_central_hit hp (hP.to_quotient A) (C.map q) hne
  have hstep' : ∀ u : P, u*g*u⁻¹*g⁻¹ ∈ A := by
    intro u
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mem_center_iff.mp hc]
    group
  obtain ⟨B,hab,hgb,nb,cb⟩ := gz_enlarge A g hg hstep'
  exact hg' ((QuotientGroup.eq_one_iff _).mpr ((hm
    (show B ∈ s from ⟨hfa.trans hab, nb, cb⟩) hab) hgb))
def gzGood (A N : Subgroup P) : Prop :=
  ∀ f : P → P, (∀ x ∈ N, ∀ y ∈ N, f (x*y) = f x * f y) →
    (∀ x ∈ N, f x * x⁻¹ ∈ A) → (∀ a ∈ A, f a = a) →
    ∃ a ∈ A, ∀ x ∈ N, f x = a*x*a⁻¹
structure GzStep (M N : Subgroup P) (x : P) (p : ℕ) : Prop where
  le : M ≤ N
  mem : x ∈ N
  gen : ∀ n ∈ N, ∃ a ∈ M, ∃ k : ℕ, a * x^k = n
  norm : ∀ m ∈ M, x*m*x⁻¹ ∈ M
  period : ∀ k : ℕ, x^k ∈ M ↔ p ∣ k
theorem GzStep.extend {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (f : P → P) (y : P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hc : ∀ a ∈ M, f (x*a*x⁻¹) = y * f a * y⁻¹) (hp : f (x^p) = y^p) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ M, ∀ k : ℕ, F (a*x^k) = f a * y^k) ∧ (∀ a ∈ M, F a = f a) ∧ F x = y := by
  classical
  have hone : f 1 = 1 := by
    have he := hm _ M.one_mem _ M.one_mem
    simpa using he
  have hpow : ∀ k : ℕ, x^k ∈ M → f (x^k) = y^k := by
    intro k hk
    obtain ⟨n,rfl⟩ := (s.period k).mp hk
    rw [pow_mul, pow_mul, ← hp]
    clear hk
    have hxp := (s.period p).mpr dvd_rfl
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hm _ (M.pow_mem hxp n) _ hxp, ih, pow_succ]
  have hle : ∀ a ∈ M, ∀ b ∈ M, ∀ k l : ℕ, l ≤ k → a*x^k = b*x^l →
      f a*y^k = f b*y^l := by
    intro a ha b hb k l hl he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm, pow_add, ← mul_assoc] at he
    have hd := mul_right_cancel he
    have hm' : x^d ∈ M := (M.mul_mem_cancel_left ha).mp (hd.symm ▸ hb)
    rw [Nat.add_comm, pow_add, ← mul_assoc, ← hpow _ hm', ← hm _ ha _ hm', hd]
  choose a ha k hk using s.gen
  let F : P → P := fun u => if h : u ∈ N then f (a u h) * y ^ (k u h) else 1
  have hF : ∀ b ∈ M, ∀ l : ℕ, F (b*x^l) = f b*y^l := by
    intro b hb l
    have hu := N.mul_mem (s.le hb) (N.pow_mem s.mem l)
    simp only [F, dif_pos hu]
    rcases le_total l (k _ hu) with h|h
    · exact hle _ (ha _ hu) _ hb _ _ h (hk _ hu)
    · exact (hle _ hb _ (ha _ hu) _ _ h (hk _ hu).symm).symm
  refine ⟨F, ?_, hF, fun b hb => by simpa using hF _ hb 0,
    by simpa [hone] using hF _ M.one_mem 1⟩
  intro u hu v hv
  obtain ⟨b,hb,l,rfl⟩ := s.gen _ hu
  obtain ⟨c,hc',j,rfl⟩ := s.gen _ hv
  have hcon : x^l*c*(x^l)⁻¹ ∈ M ∧
      f (x^l*c*(x^l)⁻¹) = y^l*f c*(y^l)⁻¹ := by
    clear hu
    induction l with
    | zero => simpa using hc'
    | succ l ih =>
      rw [pow_succ', pow_succ', show x*x^l*c*(x*x^l)⁻¹ = x*(x^l*c*(x^l)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  rw [show b*x^l*(c*x^j) = b*(x^l*c*(x^l)⁻¹)*x^(l+j) by rw [pow_add]; group,
    hF _ (M.mul_mem hb hcon.1), hm _ hb _ hcon.1, hcon.2, hF _ hb, hF _ hc', pow_add]
  group
theorem gz_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hm : M ≠ ⊤) :
    ∃ (N : Subgroup P) (x : P), GzStep M N x p ∧ M < N := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  let W := normalizer (M : Set P)
  have hl : M ≤ W := le_normalizer
  let D := M.subgroupOf W
  let q := QuotientGroup.mk' D
  have hq : ∀ x : W, q x = 1 ↔ (x : P) ∈ M := fun x => QuotientGroup.eq_one_iff _
  have hnt : Nontrivial (W ⧸ D) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have hw : W ≤ M := fun x hx => (hq ⟨x,hx⟩).mp (Subsingleton.elim _ _)
    exact hm ((normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) M (le_antisymm hw hl))
  obtain ⟨k,hk,he⟩ := ((hP.to_subgroup W).to_quotient D).nontrivial_iff_card.mp hnt
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := W ⧸ D) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  obtain ⟨x,rfl⟩ := (QuotientGroup.mk'_surjective D) g
  let N := ((zpowers (q x)).comap q).map W.subtype
  have hmN : M ≤ N := fun a ha => ⟨⟨a,hl ha⟩, show q ⟨a,hl ha⟩ ∈ zpowers (q x) by
    rw [(hq ⟨a,hl ha⟩).mpr ha]; exact one_mem _, rfl⟩
  have hxN : (x : P) ∈ N := ⟨x, mem_zpowers _, rfl⟩
  change orderOf (q x) = p at hg
  refine ⟨N,x,⟨hmN,hxN,?_,fun m h => (mem_normalizer_iff.mp x.2 m).mp h, ?_⟩,
    lt_of_le_not_ge hmN ?_⟩
  · rintro _ ⟨a,(ha : q a ∈ zpowers (q x)),rfl⟩
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr ha
    change q x ^ n = q a at hn
    refine ⟨(↑(a*(x^n)⁻¹) : P), (hq _).mp ?_, n, ?_⟩
    · rw [map_mul, map_inv, map_pow, hn, mul_inv_cancel]
    · change (a : P) * ((x : P)^n)⁻¹ * (x : P)^n = a
      group
  · intro n
    change (↑(x^n) : P) ∈ M ↔ p ∣ n
    rw [← hq, map_pow, ← orderOf_dvd_iff_pow_eq_one, hg]
  · intro h
    rw [(hq x).mpr (h hxN), orderOf_one] at hg
    exact hp.ne_one hg.symm
theorem GzStep.back [Finite P] {M N : Subgroup P} {x : P} (s : GzStep M N x p)
    (m : P) (hm : m ∈ M) : x⁻¹*m*x ∈ M := by
  let c : M → M := fun a => ⟨x*a*x⁻¹,s.norm _ a.2⟩
  have hi : Function.Injective c := fun a b h => Subtype.ext
    (mul_left_cancel (mul_right_cancel (show x*(a:P)*x⁻¹ = x*(b:P)*x⁻¹ from
      congrArg Subtype.val h)))
  obtain ⟨a,ha⟩ := Finite.injective_iff_surjective.mp hi ⟨m,hm⟩
  have he : x*(a:P)*x⁻¹ = m := congrArg Subtype.val ha
  rw [← he, show x⁻¹*(x*(a:P)*x⁻¹)*x = (a:P) by group]
  exact a.2
theorem gz_swap_count {D : Type} [Group D] [Finite D] (f g : D →* D)
    (h1 : f.ker ≤ g.range) (h2 : f.range ≤ g.ker) : g.ker ≤ f.range := by
  have he := f.ker.index_mul_card
  have he' := g.ker.card_mul_index
  rw [index_ker] at he he'
  have hpos : 0 < Nat.card g.range := Nat.card_pos
  refine (eq_of_le_of_card_ge h2 ?_).ge
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [he', ← he]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le h1)
theorem gz_displace {A : Subgroup P} [A.Normal] {u v : P} (h : u*v⁻¹ ∈ A) :
    QuotientGroup.mk' A u = QuotientGroup.mk' A v := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr h
theorem gz_cross {A : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (x y z : P) (hy : y*x⁻¹ ∈ A) (hz : z ∈ A) (n : ℕ) :
    (z*y)^n * (y^n)⁻¹ = (z*x)^n * (x^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : (z*x)^n * (x^n)⁻¹ ∈ A := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' A _ = 1
      rw [map_mul, map_inv, map_pow, map_mul, map_pow,
        show QuotientGroup.mk' A z = 1 from (QuotientGroup.eq_one_iff _).mpr hz,
        one_mul, mul_inv_cancel]
    have hcomm := setLike_mul_comm hy (na.conj_mem _ hk x)
    calc
      _ = z * (y * ((z*y)^n * (y^n)⁻¹) * y⁻¹) := by rw [pow_succ', pow_succ' y]; group
      _ = z * ((y*x⁻¹) * (x * ((z*x)^n * (x^n)⁻¹) * x⁻¹) * (y*x⁻¹)⁻¹) := by
        rw [ih]; group
      _ = _ := by rw [hcomm, pow_succ' (z*x), pow_succ' x]; group
theorem gz_norm [Finite P] {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (z : P) (hz : z ∈ A ⊓ centralizer (M : Set P)) (hzx : z*x = x*z) :
    ∃ a ∈ A ⊓ centralizer (M : Set P), (a*x)^p * (x^p)⁻¹ = z := by
  let D := A ⊓ centralizer (M : Set P)
  have hxp := (s.period p).mpr dvd_rfl
  have conj : ∀ u ∈ D, x*u*x⁻¹ ∈ D := by
    intro u hu
    refine ⟨na.conj_mem _ hu.1 _, mem_centralizer_iff.mpr fun m hm => ?_⟩
    have h := mem_centralizer_iff.mp hu.2 _ (s.back _ hm)
    calc m * (x*u*x⁻¹) = x * (x⁻¹*m*x * u) * x⁻¹ := by group
      _ = _ := by rw [h]; group
  have norm : ∀ u ∈ D, ∀ k : ℕ, (u*x)^k * (x^k)⁻¹ ∈ D := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (u*x)^(k+1)*(x^(k+1))⁻¹ =
        u * (x * ((u*x)^k * (x^k)⁻¹) * x⁻¹) by rw [pow_succ', pow_succ' x]; group]
      exact D.mul_mem hu (conj _ ih)
  let f : D →* D := MonoidHom.mk' (fun u => ⟨_,norm _ u.2 p⟩) (by
    intro u v
    apply Subtype.ext
    change ((u:P)*v*x)^p*(x^p)⁻¹ = ((u:P)*x)^p*(x^p)⁻¹ * (((v:P)*x)^p*(x^p)⁻¹)
    have he := gz_cross (A := A) x ((v:P)*x) u (by simpa using v.2.1) u.2.1 p
    rw [mul_assoc (u:P), ← he]; group)
  let g : D →* D := MonoidHom.mk' (fun u =>
    ⟨(u:P)*(x*(u:P)⁻¹*x⁻¹), D.mul_mem u.2 (conj _ (D.inv_mem u.2))⟩) (by
    intro u v
    apply Subtype.ext
    change (u:P)*v*(x*((u:P)*v)⁻¹*x⁻¹) = ((u:P)*(x*(u:P)⁻¹*x⁻¹))*((v:P)*(x*(v:P)⁻¹*x⁻¹))
    have hc := setLike_mul_comm (conj _ (D.inv_mem u.2)).1 (D.mul_mem v.2
      (conj _ (D.inv_mem v.2))).1
    rw [mul_assoc (u:P) (x*(u:P)⁻¹*x⁻¹), hc]
    group)
  have ker : ∀ a : D, a ∈ g.ker ↔ (a:P)*x = x*a := by
    intro a
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (a:P)*(x*(a:P)⁻¹*x⁻¹) = 1 ↔ _
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have h1 : f.ker ≤ g.range := by
    intro u hu
    have he : ((u:P)*x)^p = x^p := mul_inv_eq_one.mp
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
    have hc : ∀ a ∈ M, id (x*a*x⁻¹) = ((u:P)*x)*id a*((u:P)*x)⁻¹ := by
      intro a ha
      change x*a*x⁻¹ = ((u:P)*x)*a*((u:P)*x)⁻¹
      have h := mem_centralizer_iff.mp u.2.2 _ (s.norm _ ha)
      calc
        _ = (u:P)*(x*a*x⁻¹)*(u:P)⁻¹ := by rw [← h, mul_inv_cancel_right]
        _ = _ := by group
    obtain ⟨F,hF,form,fix,hx⟩ := s.extend id _ (fun _ _ _ _ => rfl) hc he.symm
    have hd : ∀ a ∈ N, F a * a⁻¹ ∈ A := by
      intro a ha
      obtain ⟨m,hm,k,rfl⟩ := s.gen _ ha
      rw [form _ hm, id_eq, show m*((u:P)*x)^k*(m*x^k)⁻¹ =
        m*(((u:P)*x)^k*(x^k)⁻¹)*m⁻¹ by group]
      exact na.conj_mem _ (norm _ u.2 k).1 _
    obtain ⟨a,ha,e⟩ := hg F hF hd (fun _ h => fix _ (ham h))
    have hda : a ∈ D := ⟨ha,mem_centralizer_iff.mpr fun m hm =>
      (mul_inv_eq_iff_eq_mul.mp ((e m (s.le hm)).symm.trans (fix _ hm))).symm⟩
    refine ⟨⟨a,hda⟩, Subtype.ext ?_⟩
    change a * (x*a⁻¹*x⁻¹) = (u:P)
    rw [← mul_assoc, ← mul_assoc, ← e x s.mem, hx, mul_inv_cancel_right]
  have h2 : f.range ≤ g.ker := by
    rintro _ ⟨u,rfl⟩
    rw [ker]
    let v := ((u:P)*x)^p*(x^p)⁻¹
    have hv := norm _ u.2 p
    have e : Commute ((u:P)*x) (x^p) :=
      (show Commute (u:P) (x^p) from (mem_centralizer_iff.mp u.2.2 _ hxp).symm).mul_left
        ((Commute.refl x).pow_right _)
    have hvc : Commute ((u:P)*x) v := ((Commute.refl _).pow_right _).mul_right e.inv_right
    have he : Commute (u:P) v := setLike_mul_comm u.2.1 hv.1
    change v*x = x*v
    exact mul_left_cancel (show (u:P)*(v*x) = (u:P)*(x*v) by
      rw [← mul_assoc, he.eq, mul_assoc, ← hvc.eq, mul_assoc])
  obtain ⟨a,ea⟩ := gz_swap_count f g h1 h2 ((ker ⟨z,hz⟩).mpr hzx)
  exact ⟨a,a.2,congrArg Subtype.val ea⟩
theorem gz_lift [Finite P] (_hp : p.Prime) (_hP : IsPGroup p P)
    {A M N : Subgroup P} [A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A)
    (hi : ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹) :
    ∃ F : P → P, (∀ a ∈ N, ∀ b ∈ N, F (a*b) = F a * F b) ∧
      (∀ a ∈ N, F a * a⁻¹ ∈ A) ∧ (∀ a ∈ M, F a = f a) := by
  obtain ⟨y,hy,hc⟩ := hi
  let q := QuotientGroup.mk' A
  have eq : ∀ a : P, q a = 1 ↔ a ∈ A := fun a => QuotientGroup.eq_one_iff a
  have ey : q y = q x := gz_displace hy
  have ef : ∀ a ∈ M, q (f a) = q a := fun a ha => gz_displace (hd a ha)
  have hf : ∀ a ∈ M, f a ∈ M := fun a ha => by
    simpa using M.mul_mem (ham (hd a ha)) ha
  have hxp := (s.period p).mpr dvd_rfl
  let z := f (x^p) * (y^p)⁻¹
  have hza : z ∈ A := by
    rw [← eq]
    unfold z
    rw [map_mul, map_inv, ef _ hxp, map_pow, map_pow, ey, mul_inv_cancel]
  have hcx := hc _ hxp
  rw [show x * x^p * x⁻¹ = x^p by group] at hcx
  have ec : Commute y (f (x^p)) := mul_inv_eq_iff_eq_mul.mp hcx.symm
  have eyz : Commute y z := ec.mul_right ((Commute.refl y).pow_right p).inv_right
  have hzx : z*x = x*z := by
    have e : Commute (y*x⁻¹) z := setLike_mul_comm hy hza
    simpa using (e.inv_left.mul_left eyz).symm.eq
  have hc' : ∀ m ∈ M, ∀ n : ℕ, x^n*m*(x^n)⁻¹ ∈ M ∧
      f (x^n*m*(x^n)⁻¹) = y^n*f m*(y^n)⁻¹ := by
    intro m h n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', pow_succ', show x*x^n*m*(x*x^n)⁻¹ = x*(x^n*m*(x^n)⁻¹)*x⁻¹ by group]
      exact ⟨s.norm _ ih.1, by rw [hc _ ih.1, ih.2]; group⟩
  have hzc : z ∈ centralizer (M : Set P) := by
    rw [mem_centralizer_iff]
    intro m hm'
    have hh := (hc' m hm' p).2
    have eh : f ((x^p)⁻¹) = (f (x^p))⁻¹ := by
      have hone : f 1 = 1 := by simpa using hm _ M.one_mem _ M.one_mem
      apply eq_inv_of_mul_eq_one_left
      rw [← hm _ (M.inv_mem hxp) _ hxp, inv_mul_cancel, hone]
    rw [hm _ (M.mul_mem hxp hm') _ (M.inv_mem hxp), hm _ hxp _ hm', eh] at hh
    have hcom : Commute (f m) z := by
      have hcon : Commute ((f (x^p))⁻¹ * y^p) (f m) := by
        change (f (x^p))⁻¹*y^p*f m = f m*((f (x^p))⁻¹*y^p)
        calc
          _ = (f (x^p))⁻¹*(y^p*f m*(y^p)⁻¹)*y^p := by group
          _ = _ := by rw [← hh]; group
      have ez : (f (x^p))⁻¹ * y^p = z⁻¹ := by
        unfold z
        rw [(ec.pow_left p).inv_right.eq.symm, mul_inv_rev, inv_inv]
      rw [ez] at hcon
      simpa using hcon.inv_left.symm
    have hv : Commute (f m*m⁻¹) z := setLike_mul_comm (hd m hm') hza
    have h' := hv.inv_left.mul_left hcom
    simpa using h'.eq
  obtain ⟨a,ha,ea⟩ := gz_norm ham hg s z ⟨hza,hzc⟩ hzx
  have eap : f (x^p) = (a*y)^p := by
    have h := (gz_cross x y a hy ha.1 p).trans ea
    exact (mul_right_cancel h).symm
  have ea' : ∀ m ∈ M, f (x*m*x⁻¹) = a*y*f m*(a*y)⁻¹ := by
    intro m h
    have hcomm := mem_centralizer_iff.mp ha.2 _ (hf _ (s.norm _ h))
    calc
      _ = a * f (x*m*x⁻¹) * a⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
      _ = _ := by rw [hc _ h]; group
  obtain ⟨F,hF,form,fix,_⟩ := s.extend f (a*y) hm ea' eap
  refine ⟨F,hF,?_,fix⟩
  intro m h
  obtain ⟨b,hb,k,rfl⟩ := s.gen _ h
  rw [form _ hb, ← eq, map_mul, map_inv, map_mul, map_pow, map_mul, (eq _).mpr ha.1,
    one_mul, map_mul, map_pow, ef _ hb, ey, mul_inv_cancel]
section Descent
variable (A M : Subgroup P) [na : A.Normal] [IsMulCommutative A]
def gzDer : Subgroup (P → P) where
  carrier := {d | (∀ m ∈ M, d m ∈ A) ∧ (∀ a ∈ A, d a = 1) ∧
    ∀ m ∈ M, ∀ n ∈ M, d (m*n) = d m * (m * d n * m⁻¹)}
  one_mem' := ⟨fun _ _ => A.one_mem,fun _ _ => rfl,by simp⟩
  mul_mem' := by
    intro d e hd he
    refine ⟨fun m hm => A.mul_mem (hd.1 m hm) (he.1 m hm),
      fun a ha => by simp [hd.2.1 a ha, he.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.mul_apply,hd.2.2 _ hm _ hn,he.2.2 _ hm _ hn]
    rw [mul_assoc (d m), ← mul_assoc _ (e m), setLike_mul_comm
      (na.conj_mem _ (hd.1 _ hn) m) (he.1 _ hm)]
    group
  inv_mem' := by
    intro d hd
    refine ⟨fun m hm => A.inv_mem (hd.1 m hm),fun a ha => by simp [hd.2.1 a ha], ?_⟩
    intro m hm n hn
    simp only [Pi.inv_apply,hd.2.2 _ hm _ hn]
    rw [setLike_mul_comm (hd.1 _ hm) (na.conj_mem _ (hd.1 _ hn) m)]
    group
def gzB : Subgroup (gzDer A M) where
  carrier := {d | ∃ a ∈ A, ∀ m ∈ M, (d : P → P) m = a*m*a⁻¹*m⁻¹}
  one_mem' := ⟨1,A.one_mem,fun _ _ => by simp⟩
  mul_mem' := by
    rintro d e ⟨a,ha,hd⟩ ⟨b,hb,he⟩
    refine ⟨a*b,A.mul_mem ha hb,fun m hm => ?_⟩
    change (d : P → P) m * (e : P → P) m = _
    rw [hd m hm, he m hm]
    have hcomm := setLike_mul_comm (na.conj_mem _ (A.inv_mem ha) m)
      (A.mul_mem hb (na.conj_mem _ (A.inv_mem hb) m))
    calc
      _ = a * ((m*a⁻¹*m⁻¹) * (b*(m*b⁻¹*m⁻¹))) := by group
      _ = _ := by rw [hcomm]; group
  inv_mem' := by
    rintro d ⟨a,ha,hd⟩
    refine ⟨a⁻¹,A.inv_mem ha,fun m hm => ?_⟩
    change ((d : P → P) m)⁻¹ = _
    rw [hd m hm, show a*m*a⁻¹*m⁻¹ = a*(m*a⁻¹*m⁻¹) by group,
      setLike_mul_comm ha (na.conj_mem _ (A.inv_mem ha) m)]
    group
theorem gzB_normal : (gzB A M).Normal := by
  refine ⟨fun d hd e => ?_⟩
  obtain ⟨a,ha,h⟩ := hd
  refine ⟨a,ha,fun m hm => ?_⟩
  change (e : P → P) m * (d : P → P) m * ((e : P → P) m)⁻¹ = _
  rw [setLike_mul_comm (e.2.1 _ hm) (d.2.1 _ hm), mul_inv_cancel_right, h _ hm]
def gzTurn (g : normalizer (M : Set P)) : gzDer A M →* gzDer A M :=
  MonoidHom.mk' (fun d =>
    ⟨fun m => MulAut.conj (g:P) ((d : P → P) (MulAut.conj (g:P)⁻¹ m)), by
      have hb : ∀ m ∈ M, MulAut.conj (g:P)⁻¹ m ∈ M := fun m hm =>
        (mem_normalizer_iff.mp ((normalizer (M : Set P)).inv_mem g.2) _).mp hm
      refine ⟨fun m hm => na.conj_mem _ (d.2.1 _ (hb m hm)) _, ?_, ?_⟩
      · intro a ha
        dsimp only
        rw [d.2.2.1 (MulAut.conj (g:P)⁻¹ a) (na.conj_mem _ ha (g:P)⁻¹), map_one]
      · intro m hm n hn
        dsimp only
        rw [map_mul, d.2.2.2 _ (hb _ hm) _ (hb _ hn)]
        simp only [MulAut.conj_apply]
        group⟩) (by
      intro d e
      apply Subtype.ext
      funext m
      exact map_mul (MulAut.conj (g:P)) _ _)
theorem gzTurn_pres (g : normalizer (M : Set P)) :
    gzB A M ≤ (gzB A M).comap (gzTurn A M g) := by
  rintro d ⟨a,ha,h⟩
  refine ⟨(g:P)*a*(g:P)⁻¹,na.conj_mem _ ha _, fun m hm => ?_⟩
  change (g:P) * (d : P → P) ((g:P)⁻¹*m*(g:P)⁻¹⁻¹) * (g:P)⁻¹ = _
  rw [inv_inv,h _ ((mem_normalizer_iff''.mp g.2 _).mp hm)]
  group
theorem gz_fixed [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hb : gzB A M ≠ ⊤) (x : normalizer (M : Set P)) :
    ∃ d : gzDer A M, d ∉ gzB A M ∧
      gzTurn A M x d / d ∈ gzB A M := by
  have : Fact p.Prime := ⟨hp⟩
  have := gzB_normal A M
  let D := gzDer A M
  let B := gzB A M
  let W := normalizer (M : Set P)
  let T : W → (D ⧸ B →* D ⧸ B) :=
    fun g => QuotientGroup.map B B (gzTurn A M g) (gzTurn_pres A M g)
  let _ : MulAction W (D ⧸ B) :=
    { smul := fun g q => T g q
      one_smul := by
        intro q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        change T 1 _ = _
        have he : gzTurn A M 1 d = d := by
          apply Subtype.ext
          funext m
          change (1:P) * (d : P → P) ((1:P)⁻¹*m*(1:P)⁻¹⁻¹) * 1⁻¹ = (d : P → P) m
          simp
        exact congrArg (QuotientGroup.mk' B) he
      mul_smul := by
        intro g h q
        obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
        suffices gzTurn A M (g*h) d = gzTurn A M g (gzTurn A M h d) from
          congrArg (QuotientGroup.mk' B) this
        apply Subtype.ext
        funext m
        change ((g:P)*h) * (d : P → P) (((g:P)*h)⁻¹*m*((g:P)*h)⁻¹⁻¹) * ((g:P)*h)⁻¹ =
          (g:P)*((h:P)*(d : P → P) ((h:P)⁻¹*((g:P)⁻¹*m*(g:P)⁻¹⁻¹)*(h:P)⁻¹⁻¹)*(h:P)⁻¹)*(g:P)⁻¹
        simp only [mul_inv_rev,inv_inv,mul_assoc] }
  have hpi : IsPGroup p (P → P) := by
    obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
    exact fun f => ⟨k,funext fun a => by rw [Pi.pow_apply, hk, Pi.one_apply]⟩
  have ht : Nontrivial (D ⧸ B) := by
    rw [← not_subsingleton_iff_nontrivial]
    exact fun h => hb (QuotientGroup.subgroup_eq_top_of_subsingleton B h)
  obtain ⟨n,hn,he⟩ := ((hpi.to_subgroup D).to_quotient B).nontrivial_iff_card.mp ht
  obtain ⟨q,hq,hne⟩ := (hP.to_subgroup W).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (D ⧸ B) (by rw [he]; exact dvd_pow_self p hn.ne') (a := 1) (fun g => map_one (T g))
  obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨d,fun h => hne ((QuotientGroup.eq_one_iff d).mpr h).symm,?_⟩
  exact QuotientGroup.eq_iff_div_mem.mp (show (↑(gzTurn A M x d) : D ⧸ B) = ↑d from hq x)
end Descent
theorem gz_down [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {A M N : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (ham : A ≤ M) (hg : gzGood A N) {x : P} (s : GzStep M N x p) :
    gzGood A M := by
  have hb : gzB A M = ⊤ := by
    by_contra h
    have hxi : x⁻¹ ∈ normalizer (M : Set P) := by
      apply (normalizer (M : Set P)).inv_mem
      rw [mem_normalizer_iff]
      intro m
      exact ⟨s.norm m,fun hm => by simpa [mul_assoc] using s.back _ hm⟩
    obtain ⟨d,hnd,a,ha,e⟩ := gz_fixed A M hp hP h ⟨x⁻¹,hxi⟩
    let f := fun m => (d : P → P) m * m
    have hm : ∀ m ∈ M, ∀ n ∈ M, f (m*n) = f m*f n := by
      intro m hm n hn
      unfold f
      rw [d.2.2.2 _ hm _ hn]; group
    have hd : ∀ m ∈ M, f m*m⁻¹ ∈ A := fun m hm => by simpa [f] using d.2.1 _ hm
    have hi : ∀ m ∈ M, f (x*m*x⁻¹) = x*a*f m*(x*a)⁻¹ := by
      intro m hmem
      have he := e m hmem
      change (x⁻¹*(d : P → P) (x⁻¹⁻¹*m*x⁻¹⁻¹⁻¹)*x⁻¹⁻¹) / (d : P → P) m = _ at he
      simp only [inv_inv,div_eq_mul_inv] at he
      have hh := mul_inv_eq_iff_eq_mul.mp he
      have hc := setLike_mul_comm (A.mul_mem ha (na.conj_mem _ (A.inv_mem ha) m))
        (d.2.1 _ hmem)
      unfold f
      calc
        _ = x * (x⁻¹*(d : P → P) (x*m*x⁻¹)*x) * m*x⁻¹ := by group
        _ = x * ((a*(m*a⁻¹*m⁻¹)) * (d : P → P) m) * m*x⁻¹ := by rw [hh]; group
        _ = _ := by rw [hc, ← mul_assoc ((d : P → P) m) a,
          setLike_mul_comm (d.2.1 _ hmem) ha]; group
    obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham hg s f hm hd ⟨x*a,na.conj_mem _ ha _,hi⟩
    obtain ⟨b,hb,hbe⟩ := hg F hF dF (fun c hc => by rw [eF _ (ham hc)]; simp [f,d.2.2.1 c hc])
    apply hnd
    refine ⟨b,hb,fun m hm' => ?_⟩
    have hh := (eF m hm').symm.trans (hbe m (s.le hm'))
    change (d : P → P) m * m = b*m*b⁻¹ at hh
    rw [← hh, mul_inv_cancel_right]
  intro f hm hd he
  let d : gzDer A M := ⟨fun m => f m*m⁻¹,hd,fun a ha => by simp [he _ ha],
    fun m hm' n hn => by dsimp only; rw [hm _ hm' _ hn]; group⟩
  have h : d ∈ gzB A M := by rw [hb]; trivial
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,fun m hm' => mul_right_cancel (show f m*m⁻¹ = a*m*a⁻¹*m⁻¹ from e _ hm')⟩
theorem gz_descent [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A] (hg : gzGood A ⊤)
    (N : Subgroup P) (hn : A ≤ N) : gzGood A N := by
  by_contra h
  let S := {M : Subgroup P | A ≤ M ∧ ¬ gzGood A M}
  obtain ⟨M,⟨ham,hbad⟩,hmax⟩ := S.toFinite.exists_maximal ⟨N,hn,h⟩
  have hm : M ≠ ⊤ := fun he => hbad (he.symm ▸ hg)
  obtain ⟨K,x,s,hlt⟩ := gz_step hp hP hm
  apply hbad
  refine gz_down hp hP ham ?_ s
  by_contra hk
  exact hlt.not_ge (hmax (show K ∈ S from ⟨ham.trans s.le,hk⟩) s.le)
theorem gz_compare {A M : Subgroup P} [na : A.Normal] [IsMulCommutative A]
    (_ham : A ≤ M) (hg : gzGood A M) {x : P} (hx : ∀ a ∈ M, x*a*x⁻¹ ∈ M)
    (f : P → P) (hm : ∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b)
    (hd : ∀ a ∈ M, f a * a⁻¹ ∈ A) (he : ∀ a ∈ A, f a = 1) :
    ∃ y : P, y*x⁻¹ ∈ A ∧ ∀ a ∈ M, f (x*a*x⁻¹) = y*f a*y⁻¹ := by
  let g : P → P := fun a => x⁻¹ * f (x*a*x⁻¹) * x
  have gm : ∀ a ∈ M, ∀ b ∈ M, g (a*b) = g a * g b := by
    intro a ha b hb
    unfold g
    rw [show x*(a*b)*x⁻¹ = x*a*x⁻¹*(x*b*x⁻¹) by group, hm _ (hx a ha) _ (hx b hb)]
    group
  have gd : ∀ a ∈ M, g a * a⁻¹ ∈ A := by
    intro a ha
    convert na.conj_mem' _ (hd _ (hx a ha)) x using 1
    unfold g
    group
  have hf : ∀ a ∈ M, a * (f a)⁻¹ ∈ A := by
    intro a ha
    simpa using A.inv_mem (hd a ha)
  let d := fun a => g a * (f a)⁻¹ * a
  have hd' : ∀ a ∈ M, d a*a⁻¹ ∈ A := by
    intro a ha
    simpa [d, mul_assoc] using A.mul_mem (gd a ha) (hf a ha)
  have dm : ∀ a ∈ M, ∀ b ∈ M, d (a*b) = d a * d b := by
    intro a ha b hb
    have hh : (f a)⁻¹ * a ∈ A := by
      simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
    have hk : g b * (f b)⁻¹ ∈ A := by simpa [d] using hd' b hb
    have e := setLike_mul_comm hh hk
    unfold d
    rw [gm _ ha _ hb, hm _ ha _ hb]
    calc
      _ = g a * ((g b*(f b)⁻¹) * ((f a)⁻¹*a)) * b := by group
      _ = _ := by rw [← e]; group
  have de : ∀ a ∈ A, d a = a := by
    intro a ha
    simp [d, g, he _ (na.conj_mem _ ha _), he a ha]
  obtain ⟨c,hc,hc'⟩ := hg d dm hd' de
  refine ⟨x*c, na.conj_mem _ hc _, fun a ha => ?_⟩
  have hh : (f a)⁻¹*a ∈ A := by simpa [mul_assoc] using na.conj_mem' _ (hf _ ha) a
  have e := hc' a ha
  change x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a = c*a*c⁻¹ at e
  have hcomm := setLike_mul_comm (A.inv_mem hc) hh
  calc
    f (x*a*x⁻¹) = x * (x⁻¹ * f (x*a*x⁻¹) * x * (f a)⁻¹ * a) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by group
    _ = x * (c*f a * (c⁻¹ * ((f a)⁻¹*a))) * ((f a)⁻¹*a)⁻¹ * x⁻¹ := by
      rw [e, hcomm]; group
    _ = _ := by group
theorem gz_complement [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N) :
    ∃ f : P →* P, (∀ a ∈ A, f a = 1) ∧ ∀ a, f a * a⁻¹ ∈ A := by
  let S := {M : Subgroup P | A ≤ M ∧ ∃ f : P → P,
    (∀ a ∈ M, ∀ b ∈ M, f (a*b) = f a * f b) ∧
    (∀ a ∈ M, f a * a⁻¹ ∈ A) ∧ (∀ a ∈ A, f a = 1)}
  have hs : S.Nonempty := ⟨A,le_rfl,fun _ => 1,by simp,fun a ha => by simpa using ha,
    fun _ _ => rfl⟩
  obtain ⟨M,⟨ham,f,hm,hd,he⟩,hmax⟩ := S.toFinite.exists_maximal hs
  by_cases ht : M = ⊤
  · subst M
    exact ⟨MonoidHom.mk' f (fun a b => hm a trivial b trivial),he,fun a => hd a trivial⟩
  obtain ⟨N,x,s,hlt⟩ := gz_step hp hP ht
  have han := ham.trans s.le
  obtain ⟨F,hF,dF,eF⟩ := gz_lift hp hP ham (hg N han) s f hm hd
    (gz_compare ham (hg _ ham) s.norm f hm hd he)
  exact (hlt.not_ge (hmax (show N ∈ S from ⟨han,F,hF,dF,fun a ha =>
    (eF a (ham ha)).trans (he a ha)⟩) s.le)).elim
theorem gz_cyclic [Finite P] (hp : p.Prime) (_hP : IsPGroup p P)
    (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → gzGood A N)
    (t : P) (ht : t ∉ A) (htp : t^p ∈ A)
    (u : P) (hu : u ∈ A) (h : (u*t)^p = t^p) :
    ∃ a ∈ A, u*t = a*t*a⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let N := A ⊔ zpowers t
  let q := QuotientGroup.mk' A
  have he : ∀ x : P, q x = 1 ↔ x ∈ A := fun x => QuotientGroup.eq_one_iff x
  have ht' : orderOf (q t) = p := orderOf_eq_prime (by rw [← map_pow, he]; exact htp)
    (fun e => ht ((he _).mp e))
  have s : GzStep A N t p := by
    refine ⟨le_sup_left, (show zpowers t ≤ N from le_sup_right) (mem_zpowers t), ?_,
      fun a ha => na.conj_mem _ ha _, ?_⟩
    · intro n hn
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hn
      obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hb
      exact ⟨a,ha,k,rfl⟩
    · intro k
      rw [← he, map_pow, ← orderOf_dvd_iff_pow_eq_one, ht']
  have hc : ∀ a ∈ A, id (t*a*t⁻¹) = (u*t) * id a * (u*t)⁻¹ := by
    intro a ha
    change t*a*t⁻¹ = u*t*a*(u*t)⁻¹
    calc t*a*t⁻¹ = u*(t*a*t⁻¹)*u⁻¹ := by
            rw [setLike_mul_comm hu (na.conj_mem _ ha t), mul_inv_cancel_right]
      _ = _ := by group
  obtain ⟨f,hf,hform,hfix,hft⟩ := s.extend id (u*t) (fun _ _ _ _ => rfl) hc h.symm
  have hd : ∀ x ∈ N, f x * x⁻¹ ∈ A := by
    intro x hx
    obtain ⟨a,ha,k,rfl⟩ := s.gen _ hx
    rw [hform _ ha, ← he, map_mul, map_inv, map_mul, map_pow, map_mul, (he _).mpr hu,
      one_mul, map_mul, map_pow, id_eq, mul_inv_cancel]
  obtain ⟨a,ha,heq⟩ := hg N s.le f hf hd hfix
  exact ⟨a,ha,hft.symm.trans (heq _ s.mem)⟩
def Realized (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsCoatom M → ∃ x : P, gzSecond x ∧ centralizer {x} = M
def Pair (x y : P) : Prop :=
  gzSecond x ∧ gzSecond y ∧ x*y = y*x ∧ x ∉ center P ∧ ∀ n : ℕ, y*x^n ∉ center P
theorem mr_realized [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hA : IsPGroup p (MulAut P)) (hn : ¬ IsCyclic P) (hz : Nat.card (center P) = p)
    (hZF : center P ≤ frattini P) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hs : Nat.card (center (MulAut P)) ≤ p) : Realized P := by
  intro M hM
  obtain ⟨f,hf⟩ := mr_coatom_hom hP hM hz
  let F : P →* P := (center P).subtype.comp f
  have hc (x) : F x ∈ center P := (f x).property
  have hk (x) : F x = 1 ↔ x ∈ M := by rw [← hf x]; simp [F]
  obtain ⟨α,hα⟩ := mr_shift F hc (fun x =>
    (hk _).mpr (frattini_le_coatom hM (hZF (hc _))))
  have hi : α ∈ (MulAut.conj : P →* MulAut P).range := by
    by_contra hout
    refine hs.not_gt (mr_key hP hA hn hz hZF α ?_ ?_)
    · intro x
      rw [hα,inv_mul_cancel_left]
      exact hZF (hc x)
    · intro K hK hαK
      exact mr_top_of_index (MulAut P) hp.out hK (by rw [mr_inn_index hcard,hz])
        (fun h => hout (h hαK))
  obtain ⟨x,rfl⟩ := hi
  refine ⟨x,fun y => ⟨F y,hc y,hα y⟩,?_⟩
  ext g
  have h := hα g
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h
  rw [mem_centralizer_singleton_iff, ← hk, h, mul_right_cancel_iff, left_eq_mul]
theorem mr_pair [Finite P] (hn : ¬ IsCyclic P) (hr : Realized P)
    (hΦ : ¬ frattini P ≤ center P) : ∃ x y : P, Pair x y := by
  have hct : centralizer (frattini P : Set P) ≠ ⊤ :=
    fun h => hΦ (centralizer_eq_top_iff_subset.mp h)
  obtain ⟨M,hM,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hct
  obtain ⟨b,hb⟩ : ∃ b, b ∉ M := by
    by_contra! h
    exact hM.1 (eq_top_iff.mpr fun a _ => h a)
  have hproper : zpowers b ≠ ⊤ := fun h => hn
    (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b,h⟩)
  obtain ⟨N,hN,hbN⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  obtain ⟨x,hx,hcx⟩ := hr N hN
  obtain ⟨y,hy,hcy⟩ := hr M hM
  have hxc : x ∈ centralizer (frattini P : Set P) := by
    apply mem_centralizer_iff.mpr
    intro u hu
    exact mem_centralizer_singleton_iff.mp (hcx.ge (frattini_le_coatom hN hu))
  refine ⟨x,y,hx,hy,mem_centralizer_singleton_iff.mp (hcy.ge (hle hxc)),?_,?_⟩
  · intro h
    exact hN.1 (hcx.symm.trans (eq_top_iff.mpr fun g _ =>
      mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h g)))
  · intro n h
    have hbx : Commute b x := mem_centralizer_singleton_iff.mp (hcx.ge (hbN (mem_zpowers b)))
    apply hb
    rw [← hcy,mem_centralizer_singleton_iff]
    apply mul_right_cancel (b := x ^ n)
    rw [mul_assoc,mem_center_iff.mp h, mul_assoc, ← (hbx.pow_right n).eq, mul_assoc]
theorem mr_rigid [Finite P] [hp : Fact p.Prime]
    (hz : Nat.card (center P) = p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hs : Nat.card (center (MulAut P)) ≤ p) {x y : P} (hxy : Pair x y)
    {A : Subgroup P} (hx : x ∈ A) (hy : y ∈ A) (ha : centralizer (A : Set P) ≤ A) :
    gzGood A ⊤ := by
  intro f hf hd hfix
  let F : P →* P := MonoidHom.mk' f (fun a b => hf a trivial b trivial)
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro g hg
    have he : f g = 1 := hg
    have h := hd g trivial
    rw [he,one_mul,inv_mem_iff] at h
    exact (hfix g h).symm.trans he
  let α : MulAut P := MulEquiv.ofBijective F ⟨hinj,Finite.surjective_of_injective hinj⟩
  by_cases hi : α ∈ (MulAut.conj : P →* MulAut P).range
  · obtain ⟨a,he⟩ := hi
    have e (g : P) : a*g*a⁻¹ = f g := DFunLike.congr_fun he g
    exact ⟨a,ha (mem_centralizer_iff.mpr fun g hg =>
      (mul_inv_eq_iff_eq_mul.mp ((e g).trans (hfix _ hg))).symm),fun g _ => (e g).symm⟩
  have cent (u : P) (hu : u ∈ A) (hc : gzSecond u) : MulAut.conj u ∈ center (MulAut P) := by
    have htop : centralizer {MulAut.conj u} = ⊤ := by
      refine mr_top_of_index _ hp.out (H := (MulAut.conj : P →* MulAut P).range) ?_
        ((mr_inn_index hcard).trans hz) (fun h => hi (h ?_))
      · rintro _ ⟨g,rfl⟩
        obtain ⟨z,hz',he⟩ := hc g
        have hz1 : MulAut.conj z = 1 := MonoidHom.mem_ker.mp (mr_ker_conj.ge hz')
        have e := congrArg MulAut.conj he
        rw [MulAut.conj_apply,map_mul,map_mul,map_inv,map_mul,hz1,mul_one,
          mul_inv_eq_iff_eq_mul] at e
        exact mem_centralizer_singleton_iff.mpr e.symm
      · rw [mem_centralizer_singleton_iff]
        apply MulEquiv.ext
        intro g
        have hu' : α u = u := hfix u hu
        rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,
          map_mul,map_mul,map_inv,hu']
    exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp (htop.ge (mem_top _))
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have ho : orderOf (MulAut.conj x) = p := orderOf_eq_prime
    (by rw [← map_pow]; exact MonoidHom.mem_ker.mp (mr_ker_conj.ge (hxx.central hz)))
    (fun h => hxz (mr_ker_conj.le (MonoidHom.mem_ker.mpr h)))
  have he : zpowers (MulAut.conj x) = center (MulAut P) :=
    eq_of_le_of_card_ge (zpowers_le.mpr (cent x hx hxx)) (by rw [Nat.card_zpowers,ho]; exact hs)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (he.ge ((center (MulAut P)).inv_mem (cent y hy hyy)))
  have hn' : MulAut.conj x ^ n = (MulAut.conj y)⁻¹ := hn
  apply (hind n).elim
  rw [← mr_ker_conj,MonoidHom.mem_ker,map_mul,map_pow,hn',mul_inv_cancel]
theorem mr_norm_contra [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hz : Nat.card (center P) = p) (hr : Realized P) {x y : P} (hxy : Pair x y)
    {A : Subgroup P} [A.Normal] [IsMulCommutative A] (hza : center P ≤ A)
    (hx : x ∈ A) (hy : y ∈ A) (hg : gzGood A ⊤) : False := by
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have good := gz_descent hp.out hP A hg
  obtain ⟨f,hf,hd⟩ := gz_complement hp.out hP A good
  have hproper : f.range ≠ ⊤ := by
    intro he
    have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp he)
    exact hxz ((hi ((hf x hx).trans (map_one f).symm)) ▸ (center P).one_mem)
  obtain ⟨M,hm,hmf⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left hproper
  obtain ⟨t,ht,htM⟩ := hr M hm
  have hta : t ∉ A := by
    intro ha
    have ham : A ≤ M := fun u hu => htM.le (mem_centralizer_singleton_iff.mpr
      (setLike_mul_comm hu ha))
    apply hm.1
    refine eq_top_iff.mpr fun g _ => ?_
    exact M.inv_mem_iff.mp ((M.mul_mem_cancel_left (hmf ⟨g,rfl⟩)).mp (ham (hd g)))
  let N : A →* P := MonoidHom.mk' (fun u => (u.val*t)^p * (t^p)⁻¹) (by
    intro u v
    change ((u:P)*v*t)^p*(t^p)⁻¹ = ((u:P)*t)^p*(t^p)⁻¹ * (((v:P)*t)^p*(t^p)⁻¹)
    have he := gz_cross (A := A) t ((v:P)*t) u (by simp) u.2 p
    rw [mul_assoc (u:P), ← he]; group)
  have ker (u : A) (hu : N u = 1) : u.val ∈ center P := by
    have e : (u.val*t)^p = t^p := mul_inv_eq_one.mp hu
    obtain ⟨b,_,hb⟩ := gz_cyclic hp.out hP A good t hta (hza (ht.central hz)) u u.property e
    obtain ⟨v,hv,ev⟩ := ht b
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at ev
    have hv' : u.val = v⁻¹ := by
      apply mul_right_cancel (b := t)
      rw [hb]
      calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [mem_center_iff.mp hv b]; group
        _ = v⁻¹*t := by rw [← ev]; group
    rw [hv']
    exact (center P).inv_mem hv
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have nx : N a ∈ center P := (center P).mul_mem ((hxx.mul ht).central hz)
    ((center P).inv_mem (ht.central hz))
  have ny : N b ∈ center P := (center P).mul_mem ((hyy.mul ht).central hz)
    ((center P).inv_mem (ht.central hz))
  have hne : (⟨N a,nx⟩ : center P) ≠ 1 :=
    fun h => hxz (ker a (congrArg Subtype.val h))
  obtain ⟨n,hn⟩ := mem_powers_of_prime_card
    (g' := (⟨(N b)⁻¹,(center P).inv_mem ny⟩ : center P)) hz hne
  have hn' : N a ^ n = (N b)⁻¹ := congrArg Subtype.val hn
  exact hind n (ker (b*a^n) (by rw [map_mul,map_pow,hn',mul_inv_cancel]))
end MullerR1
theorem muller_r1 [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hz : Nat.card (center P) ≤ p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hfix : IsEmpty (MulAut P ≃* P)) : p < Nat.card (center (MulAut P)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP, hA, hn, hr⟩ := hE
  have hncyc : ¬ IsCyclic P := fun h => hn IsCyclic.isMulCommutative
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hncyc isCyclic_of_subsingleton
  have hZnt : Nontrivial (center P) := hP.center_nontrivial
  have hZ : Nat.card (center P) = p := by
    obtain ⟨k, hk⟩ := (hP.to_subgroup (center P)).exists_card_eq
    have h1 : 1 < Nat.card (center P) := Finite.one_lt_card
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [hk, pow_zero] at h1
        exact absurd h1 (lt_irrefl 1)
      · rw [hk, pow_one]
    · exfalso
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos h
      have : p < p ^ 2 := by
        rw [sq]; exact lt_mul_left hp.pos hp.one_lt
      omega
  have hZF : center P ≤ frattini P := by
    intro z hzc
    apply hS z hzc
    have := pow_card_eq_one' (x := (⟨z, hzc⟩ : center P))
    rw [hZ] at this
    exact congrArg Subtype.val this
  by_contra! hs
  by_cases hΦ : frattini P ≤ center P
  · exact hfix.false (MullerR1.extraspecial_aut_pgroup hP hA hn hZ hΦ hr hcard).some
  have hreal := MullerR1.mr_realized hP hA hncyc hZ hZF hcard hs
  obtain ⟨x,y,hxy⟩ := MullerR1.mr_pair hncyc hreal hΦ
  obtain ⟨A,hza,hx,hy,na,ca,ha⟩ :=
    MullerR1.gz_maximal hp hP x y hxy.1 hxy.2.1 hxy.2.2.1
  have hg := MullerR1.mr_rigid hZ hcard hs hxy hx hy ha
  exact MullerR1.mr_norm_contra hP hZ hreal hxy hza hx hy hg
end MullerR1
end Proved_muller_r1
section Proved_q_mono
namespace BG
open scoped commutatorElement
variable {p : ℕ} {P : Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp : p.Prime) :
    ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P := by
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨H, hH⟩ := Nat.sSup_mem hs (rankSet_bddAbove hp)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c})
    ⟨maxCost p H, H, hH, rfl⟩
variable {N L K M B R J : Subgroup P}
abbrev inn (H : Subgroup P) := H.map (MulAut.conj : P →* MulAut P)
structure Layers (p : ℕ) (N L K : Subgroup P) : Prop where
  soc : ∀ z, z ∈ L ↔ z ∈ N ∧ z ∈ centralizer (N : Set P) ∧ z ^ p = 1
  base : K = L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}
  ln : L.Normal
  kn : K.Normal
  lk : L ≤ K
  knle : K ≤ N
  generate : ∀ H : Subgroup P, H.Normal → L ≤ H → H ⊔ K = N → H = N
structure Shifts (p : ℕ) (N L K : Subgroup P) (D : Subgroup (MulAut P)) : Prop where
  elem : IsElemAb p D
  move : ∀ a ∈ D, ∀ g : P, a g * g⁻¹ ∈ L
  central : ∀ a ∈ D, ∀ n ∈ N, a n * n⁻¹ ∈ center P
  fixK : ∀ a ∈ D, ∀ k ∈ K, a k = k
lemma displacement_mul (a b : MulAut P) (x : P) (hf : a (b x * x⁻¹) = b x * x⁻¹) :
    (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) := by
  rw [map_mul, map_inv] at hf
  rw [MulAut.mul_apply, ← hf, mul_assoc, inv_mul_cancel_left]
def shiftGroup (N L K : Subgroup P) (lk : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ g : P, a g * g⁻¹ ∈ L) ∧
    (∀ n ∈ N, a n * n⁻¹ ∈ center P) ∧ ∀ k ∈ K, a k = k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have he (x : P) := displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
    exact ⟨fun g => (he g).symm ▸ L.mul_mem (hb.1 g) (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).mul_mem (hb.2.1 n hn) (ha.2.1 n hn),
      fun k hk => by rw [MulAut.mul_apply, hb.2.2 k hk, ha.2.2 k hk]⟩
  inv_mem' := by
    intro a ha
    have he (x : P) : a⁻¹ x * x⁻¹ = (a x * x⁻¹)⁻¹ := by
      apply a.injective
      rw [map_mul, MulAut.apply_inv_self, map_inv, map_inv, ha.2.2 _ (lk (ha.1 x)),
        mul_inv_rev, inv_inv]
    refine ⟨fun g => (he g).symm ▸ L.inv_mem (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).inv_mem (ha.2.1 n hn), ?_⟩
    intro k hk
    apply a.injective
    rw [MulAut.apply_inv_self, ha.2.2 k hk]
lemma shift_properties (hl : IsElemAb p L) (lk : L ≤ K) (N : Subgroup P) :
    Shifts p N L K (shiftGroup N L K lk) := by
  have he (a : MulAut P) (ha : a ∈ shiftGroup N L K lk)
      (b : MulAut P) (hb : b ∈ shiftGroup N L K lk) (x : P) :
      (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) :=
    displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
  refine ⟨⟨?_, ?_⟩, fun _ ha => ha.1, fun _ ha => ha.2.1, fun _ ha => ha.2.2⟩
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [he a ha b hb, he b hb a ha, hl.1 _ (hb.1 x) _ (ha.1 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have hh (i : ℕ) : (a ^ i) x * x⁻¹ = (a x * x⁻¹) ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, he _ ((shiftGroup N L K lk).pow_mem ha i) _ ha, ih, ← pow_succ']
    exact mul_inv_eq_one.mp ((hh p).trans (hl.2 _ (ha.1 x)))
lemma shift_normal (hn : N.Characteristic) (hl : L.Characteristic) (hk : K.Characteristic)
    (lk : L ≤ K) : (shiftGroup N L K lk).Normal := by
  constructor
  intro a ha f
  have he (x : P) : (f * a * f⁻¹) x * x⁻¹ = f (a (f⁻¹ x) * (f⁻¹ x)⁻¹) := by
    rw [MulAut.mul_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]
  constructor
  · intro x
    rw [he]
    exact characteristic_iff_le_comap.mp hl f (ha.1 _)
  constructor
  · intro x hx
    rw [he]
    exact characteristic_iff_le_comap.mp (show (center P).Characteristic from inferInstance) f
      (ha.2.1 _ (characteristic_iff_le_comap.mp hn f⁻¹ hx))
  · intro x hx
    have hfx : f⁻¹ x ∈ K := characteristic_iff_le_comap.mp hk f⁻¹ hx
    rw [MulAut.mul_apply, MulAut.mul_apply, ha.2.2 _ hfx, MulAut.apply_inv_self]
lemma socle_elem (b : Layers p N L K) : IsElemAb p L :=
  ⟨fun _ hx _ hy => ((b.soc _).mp hy).2.1 _ ((b.soc _).mp hx).1,
    fun _ hx => ((b.soc _).mp hx).2.2⟩
lemma socle_char (b : Layers p N L K) (hn : N.Characteristic) : L.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx
  obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
  exact (b.soc _).mpr ⟨characteristic_iff_le_comap.mp hn a hxN,
    characteristic_iff_le_comap.mp (show (centralizer (N : Set P)).Characteristic from
      inferInstance) a hxC, by rw [← map_pow, hxp, map_one]⟩
abbrev Cp (p : ℕ) := Multiplicative (ZMod p)
theorem primeQuotient {G H : Type} [Group G] [Group H] [Finite G] [Nontrivial G]
    [hp : Fact p.Prime] (hg : IsPGroup p G) (hh : Nat.card H = p) :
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
lemma invariant_section [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {G : Type} [Group G] [Finite G] (hg : IsPGroup p G) (ρ : G →* MulAut P)
    {H : Subgroup P} [H.Normal] (hlt : H < N)
    (hs : ∀ g : G, ∀ x ∈ H, ρ g x ∈ H) (hn : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) :
    ∃ J : Subgroup P, H ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧
      (∀ g : G, ∀ x ∈ N, ρ g x * x⁻¹ ∈ J) ∧ ∀ x ∈ N, x ^ p ∈ J := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  let T := H.subgroupOf N
  have ht : T ≠ ⊤ := fun h => hlt.not_ge fun x hx =>
    show (⟨x,hx⟩ : N) ∈ T from h.ge (mem_top _)
  have : Nontrivial (N ⧸ T) := not_subsingleton_iff_nontrivial.mp
    (fun e => ht (QuotientGroup.subgroup_eq_top_of_subsingleton T e))
  obtain ⟨u,hu⟩ := primeQuotient ((hP.to_subgroup N).to_quotient T) hc
  let D : Subgroup (N →* Cp p) :=
    { carrier := {f | T ≤ f.ker}
      one_mem' := fun _ _ => rfl
      mul_mem' := by
        intro f k hf hk x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.mul_apply,
          MonoidHom.mem_ker.mp (hf hx), MonoidHom.mem_ker.mp (hk hx), one_mul])
      inv_mem' := by
        intro f hf x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.inv_apply,
          MonoidHom.mem_ker.mp (hf hx), inv_one]) }
  let f := u.comp (QuotientGroup.mk' T)
  have hf : f ∈ D := by
    intro x hx
    change u (QuotientGroup.mk' T x) = 1
    rw [show QuotientGroup.mk' T x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  have : Nontrivial D := by
    obtain ⟨z,hz⟩ := exists_ne (1 : Cp p)
    obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective T)) z
    exact ⟨⟨f,hf⟩,1,fun h => hz (hx.symm.trans (DFunLike.congr_fun
      (show f = 1 from congrArg Subtype.val h) x))⟩
  have : Finite (N →* Cp p) := Finite.of_injective
    (fun k : N →* Cp p => (k : N → Cp p)) DFunLike.coe_injective
  have hd : IsPGroup p D := by
    intro k
    refine ⟨1, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change (k.val ^ p ^ 1) x = 1
    rw [pow_one, MonoidHom.pow_apply]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
  obtain ⟨i, hi, hd'⟩ := hd.nontrivial_iff_card.mp inferInstance
  let act (g : G) : N →* N :=
    { toFun x := ⟨ρ g x, hn g x x.property⟩
      map_one' := Subtype.ext (map_one (ρ g))
      map_mul' x y := Subtype.ext (map_mul (ρ g) (x : P) (y : P)) }
  let _ : MulAction G D :=
    { smul g k := ⟨k.val.comp (act g⁻¹), fun x hx => k.property (hs g⁻¹ x hx)⟩
      one_smul k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (1 : G)⁻¹ x) = k.val x
        apply congrArg k.val
        apply Subtype.ext
        change ρ (1 : G)⁻¹ x = x
        rw [inv_one, map_one, MulAut.one_apply]
      mul_smul g j k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (g*j)⁻¹ x) = k.val (act j⁻¹ (act g⁻¹ x))
        apply congrArg k.val
        apply Subtype.ext
        change ρ (g*j)⁻¹ x = ρ j⁻¹ (ρ g⁻¹ x)
        rw [mul_inv_rev, map_mul, MulAut.mul_apply] }
  obtain ⟨k,hk,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (hd'.symm ▸ dvd_pow_self _ hi.ne') (a := 1) (fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl))
  have htop : k.val.range = ⊤ := by
    obtain ⟨x,hx⟩ : ∃ x, k.val x ≠ 1 := by
      by_contra! h
      exact hne (Subtype.ext (MonoidHom.ext fun x => (h x).symm))
    exact eq_top_iff.mpr fun y _ => zpowers_le.mpr (show k.val x ∈ k.val.range from
      ⟨x,rfl⟩) (mem_zpowers_of_prime_card hc hx)
  let J := k.val.ker.map N.subtype
  refine ⟨J, fun x hx => ⟨⟨x,hlt.le hx⟩, k.property hx, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · change (J.comap N.subtype).index = p
    rw [show J.comap N.subtype = k.val.ker from
      comap_map_eq_self_of_injective N.subtype_injective _, index_ker, htop, card_top, hc]
  · intro g x hx
    let y : N := ⟨x,hx⟩
    have hy : k.val (act (g⁻¹)⁻¹ y) = k.val y :=
      DFunLike.congr_fun (congrArg Subtype.val (hk g⁻¹)) y
    rw [inv_inv] at hy
    refine ⟨act g y * y⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_mul, map_inv, hy, mul_inv_cancel]
  · intro x hx
    refine ⟨(⟨x,hx⟩ : N) ^ p, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
lemma normal_generation [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hle : H ≤ N)
    (h : N ≤ H ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}) : H = N := by
  by_contra he
  obtain ⟨J,hj,hjn,hi,hc,hpow⟩ := invariant_section hp hP hP MulAut.conj
    (lt_of_le_of_ne hle he) (fun g x hx => hh.conj_mem x hx g) (fun g x hx => hn.conj_mem x hx g)
  have hnj : N ≤ J := by
    refine h.trans (sup_le (sup_le hj (commutator_le.mpr ?_)) ((closure_le _).mpr ?_))
    · exact fun g _ x hx => hc g x hx
    · rintro _ ⟨x,hx,rfl⟩
      exact hpow x hx
  exact hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr hnj))
lemma layers_exist [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : N.Normal) :
    ∃ L K, Layers p N L K ∧ (N.Characteristic → K.Characteristic) := by
  let C := centralizer (N : Set P)
  let L : Subgroup P :=
    { carrier := {z | z ∈ N ∧ z ∈ C ∧ z ^ p = 1}
      one_mem' := by simp
      mul_mem' := by
        rintro x y ⟨hx, cx, px⟩ ⟨hy, cy, py⟩
        refine ⟨N.mul_mem hx hy, C.mul_mem cx cy, ?_⟩
        rw [(show Commute x y from cy x hx).mul_pow, px, py, one_mul]
      inv_mem' := by
        rintro x ⟨hx, cx, px⟩
        exact ⟨N.inv_mem hx, C.inv_mem cx, by rw [inv_pow, px, inv_one]⟩ }
  let W := closure {z | ∃ x ∈ N, x ^ p = z}
  let K := L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ W
  have hl : L.Normal := by
    constructor
    intro x hx g
    refine ⟨hn.conj_mem _ hx.1 g, (show C.Normal from inferInstance).conj_mem _ hx.2.1 g, ?_⟩
    change (MulAut.conj g x) ^ p = 1
    rw [← map_pow, hx.2.2, map_one]
  have hw (a : MulAut P) (ha : ∀ x ∈ N, a x ∈ N) : W ≤ W.comap a.toMonoidHom := by
    apply (closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨a x, ha x hx, (map_pow a x p).symm⟩
  have hW : W.Normal := by
    constructor
    exact fun _ hx g => hw (MulAut.conj g) (fun x h => hn.conj_mem x h g) hx
  have hkn : K ≤ N := by
    refine sup_le (sup_le (fun _ hx => hx.1) (commutator_le_right _ _)) ((closure_le _).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact N.pow_mem hx p
  have b : Layers p N L K := by
    refine ⟨fun _ => Iff.rfl, rfl, hl, inferInstance, le_sup_left.trans le_sup_left, hkn, ?_⟩
    intro H hh hlh he
    apply normal_generation hp hP hn hh (le_sup_left.trans he.le)
    exact he.ge.trans (sup_le (le_sup_left.trans le_sup_left)
      (sup_le_sup_right (sup_le_sup_right hlh _) _))
  refine ⟨L, K, b, ?_⟩
  intro hc
  have := socle_char b hc
  have : W.Characteristic := characteristic_iff_le_comap.mpr
    (fun a => hw a (fun _ hx => characteristic_iff_le_comap.mp hc a hx))
  exact inferInstance
lemma size_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (ha : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le (show k ≤ eaRank p P from
    le_csSup (rankSet_bddAbove hp) ⟨M, ha, hk⟩)
lemma auto_max [Finite P] (hp : p.Prime) (hE : Edge p P)
    {D : Subgroup (MulAut P)} (hd : IsElemAb p D) (hm : IsMaximum p M)
    (h : Nat.card M ≤ Nat.card D) : IsMaximum p D := by
  refine ⟨hd, le_antisymm (size_le hp hE.2.1 hd) ?_⟩
  rwa [hE.2.2.2, ← hm.2]
lemma card_index (h : M ≤ N) : Nat.card M * M.relIndex N = Nat.card N := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ M N bot_le h
lemma card_inf_index (M K : Subgroup P) :
    Nat.card ↥(M ⊓ K) * K.relIndex M = Nat.card M := by
  rw [← inf_relIndex_left M K, card_index inf_le_left]
lemma card_join (hc : M ≤ centralizer (K : Set P)) :
    Nat.card ↥(M ⊔ K) = Nat.card K * K.relIndex M := by
  let := normal_subgroupOf_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  let := normal_subgroupOf_sup_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  have he : K.relIndex (M ⊔ K) = K.relIndex M :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient M K
      (hc.trans (centralizer_le_normalizer _))).toEquiv.symm
  rw [← he, card_index le_sup_right]
lemma ea_join (hm : IsElemAb p M) (hk : IsElemAb p K)
    (hc : M ≤ centralizer (K : Set P)) : IsElemAb p (M ⊔ K) := by
  have comm : M ⊔ K ≤ centralizer (↑(M ⊔ K) : Set P) := by
    have h1 : M ≤ centralizer (M : Set P) := fun _ hx _ hy => hm.1 _ hy _ hx
    have h2 : K ≤ centralizer (K : Set P) := fun _ hx _ hy => hk.1 _ hy _ hx
    exact sup_le (le_centralizer_iff.mpr (sup_le h1 (le_centralizer_iff.mp hc)))
      (le_centralizer_iff.mpr (sup_le hc h2))
  refine ⟨fun x hx y hy => comm hy x hx, ?_⟩
  intro x hx
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M K
    (hc.trans (centralizer_le_normalizer _))] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [(show Commute y z from (hc hy z hz).symm).mul_pow, hm.2 y hy, hk.2 z hz, one_mul]
lemma adjoin_elem (hm : IsElemAb p M) {y : P} (hy : y ^ p = 1)
    (hc : y ∈ centralizer (M : Set P)) : IsElemAb p (zpowers y ⊔ M) := by
  refine ea_join ⟨?_, ?_⟩ hm (zpowers_le.mpr hc)
  · rintro x hx z hz
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hz
    exact ((Commute.refl y).zpow_left i |>.zpow_right j).eq
  · exact fun x hx => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers hx).trans (orderOf_dvd_of_pow_eq_one hy))
lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hm : IsMaximum p M)
    {y : P} (hy : y ^ p = 1) (hc : y ∈ centralizer (M : Set P)) : y ∈ M := by
  have he : M = zpowers y ⊔ M := eq_of_le_of_card_ge le_sup_right
    ((size_le hp hP (adjoin_elem hm.1 hy hc)).trans hm.2.ge)
  exact (he.ge : zpowers y ⊔ M ≤ M) (mem_sup_left (mem_zpowers y))
lemma layer_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (hm : IsMaximum p M) (hmn : M ≤ N) : L ≤ M := by
  intro z hz
  obtain ⟨_, hc, he⟩ := (b.soc z).mp hz
  exact max_contains hp hP hm he (centralizer_le hmn hc)
lemma pow_index [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (K M : Subgroup P) :
    p ^ Nat.log p (K.relIndex M) = K.relIndex M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ relIndex_dvd_card K M)
  rw [hi, Nat.log_pow hp.one_lt]
lemma prime_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (h : ¬ M ≤ K) :
    p ≤ K.relIndex M := by
  have he := pow_index hp hP K M
  have hi : 1 ≤ Nat.log p (K.relIndex M) := Nat.one_le_iff_ne_zero.mpr fun hz =>
    h (relIndex_eq_one.mp (by rw [hz, pow_zero] at he; exact he.symm))
  exact (show p = p ^ 1 from (pow_one _).symm).le.trans
    ((pow_le_pow_right₀ hp.one_lt.le hi).trans he.le)
lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center P ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Nat.card N := hcard.symm ▸ dvd_pow_self _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N from fun g => smul_one g)
  have hc : (z : P) ∈ center P := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g * (z : P) * g⁻¹ = (z : P) from
      congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have hz' : (z : P) ≠ 1 := fun h => hz1 (Subtype.ext h.symm)
  exact ⟨_, N.pow_mem z.property _, (center P).pow_mem hc _,
    orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hP.dvd_orderOf hz')⟩
section Plane
variable {W V : Type} [Group W] [Group V]
def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)
def Fibre (ρ : W →* MulAut V) (β γ : W → W → ZMod p) (t : V) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) =
      z.1 ^ (β x y).val * t ^ (γ x y).val * z.2 (x * y)}
instance [Finite W] [Finite V] (ρ : W →* MulAut V)
    (β γ : W → W → ZMod p) (t : V) : Finite (Fibre ρ β γ t) := by
  unfold Fibre
  infer_instance
abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}
noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)
noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))
structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0
structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  constantsB : ∀ c, ∃ v, conv B v = fun _ => c
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Orbit
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
omit [Fintype W] in
lemma orbit_detection (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u))
    (S : Submodule (ZMod p) U) (stable : ∀ x u, u ∈ S → T x u ∈ S)
    (detect : ∀ u ∈ S, (∀ x, T x u = u) → u = 0) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  let _ : MulAction W S := {
    smul := fun x u => ⟨T x u, stable x _ u.property⟩
    one_smul := fun u => Subtype.ext (unit u)
    mul_smul := fun x y u => Subtype.ext (prod x y u) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S hd (a := 0) (fun x => Subtype.ext (map_zero (T x)))
  exact hne (Subtype.ext (detect v v.property (fun x => congrArg Subtype.val (hv x))).symm)
omit [Fintype W] in
lemma orbit_embedding (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Function.Injective E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => map_zero _
    add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [map_smul, hu x] }
  let r := Module.finrank (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := DFunLike.congr_fun hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := LinearMap.pi (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := congrArg π (prod t x u).symm
  refine ⟨r, E, LinearMap.ker_eq_bot.mp ?_, eq, ?_⟩
  · apply orbit_detection hW T unit prod
    · intro x u hu
      refine LinearMap.mem_ker.mpr (funext fun t => ?_)
      rw [eq, LinearMap.mem_ker.mp hu, Pi.zero_apply, Pi.zero_apply]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := congrFun (LinearMap.mem_ker.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact congrArg Subtype.val (b.injective (h'.trans (map_zero b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, funext fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]
noncomputable def translate (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma orbit_cokernel (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → translate p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (translate p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let T (x : W) := S.mapQ S (translate p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r 1 u = u from funext fun t => by
      change u (t * 1) = u t; rw [mul_one])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r (x * y) u =
      translate p r x (translate p r y u) from funext fun t => congrArg u (mul_assoc t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := orbit_embedding hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [LinearMap.comp_apply, ← map_zero E, hi.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩
lemma as_coeff (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (translate p r x u) t = E u (t * x)) :
    ∃ D : Coeff W p r h, ∀ u, conv D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (LinearMap.proj 1).comp E
  refine ⟨fun a => f.comp (LinearMap.single (ZMod p) (fun _ : W => Col p r) a),
    fun u => funext fun t => ?_⟩
  change (∑ a, f (Pi.single a ((translate p r t u) a))) = E u t
  rw [← map_sum, LinearMap.sum_single_apply]
  exact (he t u 1).trans (congrArg (E u) (one_mul _))
lemma additive_resolution (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ c, ∃ v, conv B v = fun _ => c) ∧ (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, hgc⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro c
    obtain ⟨v,hv⟩ := hgc c
    exact ⟨v,(hb v).trans hv⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl
end Orbit
lemma regular_resolution [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) (fun v => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, he]; rfl)
  let T (x : W) := MonoidHom.toAdditive (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change Additive.ofMul (ρ 1 u.toMul) = u
    rw [map_one]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change Additive.ofMul (ρ (x * y) u.toMul) = _
    rw [map_mul]; rfl
  obtain ⟨r, h, j, D, B, I, pair, cb, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, cb, eb, ?_,
    hi.comp Additive.ofMul.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => congrFun (map_add I (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x u t => heq x (Additive.ofMul u) t
variable {ι : V → W → Col p r}
lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s
lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]
noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) : Col p h := ∑ a, β a t • D a (u (a * t))
noncomputable def defect (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) (u : W → Col p r) (t : W) : Col p j :=
  ∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))
lemma derivative (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    twist β B (conv D u) + conv B (twist β D u) = defect β D B u := by
  funext t
  have hz := congrFun (hc.zero (fun z => β (z * t⁻¹) t • u z)) t
  simp only [conv, map_sum, map_smul, ← mul_assoc, mul_inv_cancel_right, Pi.zero_apply] at hz
  change twist β B (conv D u) t + conv B (twist β D u) t = defect β D B u t
  unfold defect
  rw [← add_zero (∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))), ← hz]
  simp only [twist, conv, map_sum, map_smul, Finset.smul_sum, ← mul_assoc,
    ← Finset.sum_add_distrib, ← add_smul, hβ.2]
lemma defect_const (s : Col p r) :
    defect β D B (fun _ => s) = fun _ => obstruction β D B s := by
  ext t i
  simp only [defect, obstruction, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
lemma potential_const (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) :
    conv B (potential β D s) = fun _ => obstruction β D B s := by
  have h := derivative hc hβ (fun _ => s)
  have hz : conv D (fun _ => s) = 0 := funext fun _ => hc.augD _
  have hz' : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, hz', zero_add, defect_const] at h
  exact h
noncomputable def clinear (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by funext t; simp only [conv, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext t
    simp only [conv, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
lemma defect_injective [Fact p.Prime] (hW : IsPGroup p W)
    (σ : LinearMap.range (obstruction β D B) →ₗ[ZMod p] Col p r)
    (hs : ∀ c, obstruction β D B (σ c) = c.val) :
    Function.Injective (fun u : W → LinearMap.range (obstruction β D B) =>
      defect β D B (fun x => σ (u x))) := by
  let U := LinearMap.range (obstruction β D B)
  let A : (W → U) →ₗ[ZMod p] (W → Col p j) := {
    toFun := fun u => defect β D B (fun x => σ (u x))
    map_add' := by
      intro u v
      funext t
      simp only [defect, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      funext t
      simp only [defect, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _ }
  let T (x : W) : (W → U) →ₗ[ZMod p] (W → U) := {
    toFun := fun u t => u (t * x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Function.Injective A
  apply LinearMap.ker_eq_bot.mp
  apply orbit_detection hW T (fun u => funext fun t => congrArg u (mul_one _))
    (fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm)
  · intro x u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have h := congrFun (LinearMap.mem_ker.mp hu) (t * x)
    change defect β D B (fun y => σ (u (y * x))) t = 0
    change defect β D B (fun y => σ (u y)) (t * x) = 0 at h
    simpa only [defect, mul_assoc] using h
  · intro u hu hfix
    have eq : u = fun _ => u 1 := by
      funext x
      have h : u (1 * x) = u 1 := congrFun (hfix x) 1
      rwa [one_mul] at h
    have ha := LinearMap.mem_ker.mp hu
    rw [eq] at ha ⊢
    change defect β D B (fun _ => σ (u 1)) = 0 at ha
    rw [defect_const, hs] at ha
    exact funext fun x => Subtype.ext (congrFun ha x)
lemma derivative_bound (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ComplexPair D B) (hβ : ScalarClass β) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h →
      ∀ s, (fun _ : W => s) ∈ LinearMap.range (clinear B) →
        ∃ c, obstruction β D B c = s) ∧
      (obsRank β D B = h → ∀ b, conv B b = 0 →
        twist β B b ∈ LinearMap.range (clinear B) → b = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let U := LinearMap.range (obstruction β D B)
  let F := clinear B
  let f := (obstruction β D B).rangeRestrict
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective
    (obstruction β D B).range_rangeRestrict
  have hs (c) : obstruction β D B (σ c) = c.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ c)
  let lift (u : W → U) := fun x => σ (u x)
  let pair (u : W → U) : LinearMap.ker F × LinearMap.range F :=
    (⟨conv D (lift u), hc.zero _⟩, ⟨conv B (twist β D (lift u)), _, rfl⟩)
  have de (u : W → U) :
      twist β B (pair u).1.val + (pair u).2.val = defect β D B (lift u) :=
    derivative hc hβ _
  have inj : Function.Injective pair := by
    intro u v e
    apply defect_injective hW σ hs
    change defect β D B (lift u) = defect β D B (lift v)
    rw [← de, ← de, e]
  have card1 : Nat.card (W → U) = (p ^ obsRank β D B) ^ Nat.card W := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rfl
  have card2 : Nat.card (LinearMap.ker F × LinearMap.range F) =
      (p ^ h) ^ Nat.card W := by
    rw [Nat.card_prod, mul_comm]
    conv_lhs => rhs; rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), ← pow_add, F.finrank_range_add_finrank_ker,
      ← Module.natCard_eq_pow_finrank (K := ZMod p)]
    simp only [Col, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  constructor
  · have bound := Nat.card_le_card_of_injective pair inj
    rw [card1, card2, Nat.pow_le_pow_iff_left Nat.card_pos.ne',
      Nat.pow_le_pow_iff_right hp.one_lt] at bound
    exact bound
  constructor
  rotate_left
  · intro eq b hb hm
    have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
      ⟨inj, by rw [card1, card2, eq]⟩).2
    obtain ⟨u,hu⟩ := sur (⟨b,hb⟩,⟨_,(LinearMap.range F).neg_mem hm⟩)
    have h := de u
    rw [hu] at h
    change twist β B b + -twist β B b = defect β D B (lift u) at h
    rw [add_neg_cancel] at h
    have eu : u = 0 := by
      apply defect_injective hW σ hs
      change defect β D B (lift u) = _
      rw [← h]
      funext t
      simp [defect]
    have e := congrArg (fun z : LinearMap.ker F × LinearMap.range F => z.1.val) hu
    change conv D (lift u) = b at e
    rw [← e,eu]
    ext; simp [conv,lift]
  intro eq s hmem
  have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj, by rw [card1, card2, eq]⟩).2
  obtain ⟨u,hu⟩ := sur (0, ⟨_, hmem⟩)
  have h := de u
  rw [hu] at h
  change twist β B 0 + (fun _ => s) = defect β D B (lift u) at h
  have hz : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, zero_add] at h
  have eu : (fun _ : W => u 1) = u := by
    have fix (x : W) : (fun y => u (y * x)) = u := by
      apply defect_injective hW σ hs
      funext t
      change defect β D B (fun z => σ (u (z * x))) t = defect β D B (lift u) t
      rw [← h]
      simpa only [lift, defect, mul_assoc] using congrFun h.symm (t * x)
    funext x
    have e : u (1 * x) = u 1 := congrFun (fix x) 1
    simpa using e.symm
  rw [← eu] at h
  change (fun _ : W => s) = defect β D B (fun _ => σ (u 1)) at h
  rw [defect_const] at h
  exact ⟨_, congrFun h.symm 1⟩
variable {γ : W → W → ZMod p}
lemma affine_lift (R : Resolution ρ D B ι) (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (s d : Col p r) (hz : obstruction β D B s + obstruction γ D B d = 0)
    (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s t + potential γ D d t + b := by
  have he : conv B (fun t => potential β D s t + potential γ D d t + b) = 0 := by
    funext t
    have e1 := congrFun (potential_const R.toComplexPair hβ s) t
    have e2 := congrFun (potential_const R.toComplexPair hγ d) t
    simp only [conv] at e1 e2
    simp only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, e1, e2,
      hz, Pi.zero_apply]
  obtain ⟨u,hu⟩ := R.exactB _ he
  exact ⟨u, congrFun hu⟩
lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + potential γ D d t + b) :
    ∃ z : Fibre ρ β γ v, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s + γ t x • d - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s + γ t x • d - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t + conv D (fun z => γ z x • d) t -
          (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc]
      _ = 0 := by
        rw [potential_diff R.toComplexPair hβ, potential_diff R.toComplexPair hγ, hu, hu]
        abel
  choose g hg using fun x => (R.exactD _).mp (hker x)
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2, (hγ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.mul, R.equivariant, R.power, R.power, hl, hd, hg, hg, hg]
    have e1 : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    have e2 : γ t x • d + γ (t * x) y • d = γ x y • d + γ t (x * y) • d := by
      rw [← add_smul, ← add_smul, hγ.2]
    dsimp only [f]
    rw [mul_assoc, eq_sub_iff_add_eq.mpr e1, eq_sub_iff_add_eq.mpr e2]
    abel
lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Fibre ρ β γ v) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  have hzero (s : S) : obstruction β D B (a + s.val) + obstruction γ D B d = 0 := by
    rw [map_add, LinearMap.mem_ker.mp s.property, add_zero, ha]
  choose w hw using fun s : S => affine_lift R hβ hγ _ _ (hzero s)
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t =
      potential β D (a + x.1.val) t + potential γ D d t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X =>
    solution_of_lift R hβ hγ v d hd (a + x.1.val) x.2.1 (u x) (hu x)
  let F (x : X) : Fibre ρ β γ v × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact add_left_cancel hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard
lemma fibre_lower [Finite V] (hp : p.Prime) (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card V * p ^ h ≤ Nat.card (Fibre ρ β γ v) * p ^ obsRank β D B := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  let k := Module.finrank (ZMod p) (LinearMap.ker (obstruction β D B))
  have hle := lift_count R hβ hγ v d hd a ha
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    show p ^ r = p ^ obsRank β D B * p ^ k by rw [← pow_add, hn]] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos k)
  rw [mul_assoc (Nat.card (Fibre ρ β γ v)), mul_comm _ (p ^ k), mul_comm (Nat.card V)]
  exact hle
end Regular
lemma affine_count [Finite W] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1)
    (ρ : W →* MulAut V) {β γ : W → W → ZMod p} (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (h : Nat.card (Fibre ρ β γ 1) ≤ Nat.card V) (t : V) (ht : ∀ x, ρ x t = t) :
    Nat.card V ≤ Nat.card (Fibre ρ β γ t) := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, m, j, D, B, ι, R⟩ := regular_resolution hp hW hc he ρ
  obtain ⟨hupper,hlift,_⟩ := derivative_bound hp hW R.toComplexPair hβ
  have h1 (x) : ι 1 x = 0 := by
    have e := R.mul (1 : V) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := fibre_lower hp R hβ hγ 1 0 h1 0 (by simp)
  have eq : obsRank β D B = m := by
    apply le_antisymm hupper
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    exact Nat.le_of_mul_le_mul_left
      (hlow.trans (Nat.mul_le_mul_right _ h)) Nat.card_pos
  let d := ι t 1
  have hd (x) : ι t x = d := by
    have h := R.equivariant x t 1
    rw [ht, one_mul] at h
    exact h.symm
  obtain ⟨s,hs⟩ := hlift eq (obstruction γ D B d)
    ⟨potential γ D d, potential_const R.toComplexPair hγ d⟩
  have hh := fibre_lower hp R hβ hγ t d hd (-s) (by rw [map_neg, hs, neg_add_cancel])
  rw [eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hp.pos _)
lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs
structure Coordinates (J K : Subgroup P) (q : P →* W)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  zero : ∀ x ∈ J, coord x = 0
  unit : ∃ x ∈ K, coord x = 1
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)
lemma coordinates [Finite P] [N.Normal] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hjk : J ⊔ K = N) (hi : J.relIndex N = p) :
    ∃ β coord, Coordinates J K (QuotientGroup.mk' N) β coord ∧ ScalarClass (p := p) β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := QuotientGroup.mk' J
  let A := N.map r
  have ha : Nat.card A = p := by
    have hr := relIndex_ker N r
    rw [show r.ker = J from QuotientGroup.ker_mk' _, hi] at hr
    exact hr.symm
  have an : A.Normal := Normal.map inferInstance r (QuotientGroup.mk'_surjective J)
  obtain ⟨z, hz, hzc, hzo⟩ := central_line hp (hP.to_quotient J) an
    (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ J) := by
    have hza : zpowers z = A := eq_of_le_of_card_ge (zpowers_le.mpr hz)
      (by rw [Nat.card_zpowers, hzo, ha])
    exact hza ▸ zpowers_le.mpr hzc
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (r.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  let u := E.toMonoidHom.comp f
  have hinv (g : P) (x : N) : u (MulAut.conjNormal g x) = u x := by
    apply congrArg E
    apply Subtype.ext
    change r (g * x.val * g⁻¹) = r x.val
    have hx : r x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]
  let q := QuotientGroup.mk' N
  have hmem (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose s hs using sur
  let t : P ⧸ N → P := fun x => if x = 1 then 1 else s x
  have ht (x) : q (t x) = x := by
    unfold t
    split
    · rename_i h; rw [map_one, h]
    · exact hs x
  have ht1 : t 1 = 1 := if_pos rfl
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (hmem _).mp (by rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x : P) := (u (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (u x).toAdd := by
    have h : n x = x := Subtype.ext (by
      change x.val * (t (q x.val))⁻¹ = x.val
      rw [(hmem _).mpr x.property, ht1, inv_one, mul_one])
    simp only [coord, h]
  have ht0 (x) : coord (t x) = 0 := by
    have h : n (t x) = 1 := Subtype.ext (by
      change t x * (t (q (t x)))⁻¹ = 1
      rw [ht, mul_inv_cancel])
    simp [coord, h]
  have fac (x y : P) : coord (x * y) = coord x + coord y + β (q x) (q y) := by
    have h : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, h, map_mul, hinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have zero (x) (hx : x ∈ J) : coord x = 0 := by
    have hxN := hjk.le (mem_sup_left hx)
    rw [hcoord ⟨x, hxN⟩, toAdd_eq_zero]
    change E _ = 1
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  refine ⟨β, coord, ⟨zero, ?_, fac⟩, sc⟩
  obtain ⟨⟨_,x,hx,rfl⟩, hx'⟩ := E.surjective (Multiplicative.ofAdd 1)
  have h1 : coord x = 1 := (hcoord ⟨x,hx⟩).trans (congrArg Multiplicative.toAdd hx')
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_sup_of_normal_left.mp (hjk.ge hx)
  rw [fac, zero _ hj, (hmem _).mpr (hjk.le (mem_sup_left hj)), (sc.1 _).1,
    zero_add, add_zero] at h1
  exact ⟨k,hk,h1⟩
lemma shift_of_cocycle [Finite P] [L.Normal] {H : Subgroup P} (lh : L ≤ H)
    (c : P → L) (hfix : ∀ x ∈ H, c x = 1)
    (hcent : ∀ x ∈ N, (c x).val ∈ center P)
    (hmul : ∀ x y, c (x * y) = c x * MulAut.conjNormal x (c y)) :
    ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c x).val * x := by
  let α : P →* P := {
    toFun := fun x => (c x).val * x
    map_one' := by simp [hfix _ H.one_mem]
    map_mul' := by
      intro x y
      rw [hmul, Subgroup.coe_mul, MulAut.conjNormal_apply]
      group }
  have fix (x) (hx : x ∈ H) : α x = x := by
    change (c x).val * x = x
    simp [hfix x hx]
  have inj : Function.Injective α := by
    intro x y e
    have he : x * y⁻¹ ∈ H := by
      change (c x).val * x = (c y).val * y at e
      exact lh (show x * y⁻¹ ∈ L from by
        have ht : x * y⁻¹ = (c x).val⁻¹ * (c y).val := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
          exact e
        rw [ht]
        exact L.mul_mem (L.inv_mem (c x).property) (c y).property)
    apply mul_inv_eq_one.mp
    rw [← fix _ he, map_mul, map_inv, e, mul_inv_cancel]
  let a : MulAut P := MulEquiv.ofBijective α
    ((Nat.bijective_iff_injective_and_card α).mpr ⟨inj, rfl⟩)
  have move (x) : a x * x⁻¹ = (c x).val := mul_inv_cancel_right _ _
  exact ⟨⟨a, fun x => (move x).symm ▸ (c x).property,
    fun x hx => (move x).symm ▸ hcent x hx, fix⟩, fun _ => rfl⟩
lemma fibre_bound [Finite P] [L.Normal] {H : Subgroup P} (hp : p.Prime)
    (he : IsElemAb p L) (lh : L ≤ H) (hj : H ≤ J) (hjk : J ⊔ K = N)
    (q : P →* W) (sur : Function.Surjective q) (hker : ∀ x ∈ N, q x = 1)
    (ρ : W →* MulAut L) (hρ : ∀ x, ρ (q x) = MulAut.conjNormal x)
    {β γ : W → W → ZMod p} {b g : P → ZMod p}
    (hb : Coordinates J K q β b) (hg : ∀ x y, g (x*y) = g x + g y + γ (q x) (q y))
    {T : Type} (t : T → L) (hi : Function.Injective t)
    (sep : Coordinates K J q γ g ∨ ∀ u, t u = 1)
    (ht : ∀ u x, ρ x (t u) = t u) (hz : ∀ u x, x ∈ H → t u ^ (g x).val = 1) :
    Nat.card (Σ u, Fibre ρ β γ (t u)) ≤ Nat.card (shiftGroup N L H lh) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun a d => Subtype.ext (he.1 _ a.property _ d.property) }
  have exp (a : L) : a ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ a.property)
  have cent (a : L) (ha : ∀ x, ρ x a = a) : a.val ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have e := ha (q x)
    rw [hρ] at e
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)
  let D := Σ u, Fibre ρ β γ (t u)
  let c (w : D) (x : P) := w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val * w.2.val.2 (q x)
  have cn (w : D) (x) (hx : x ∈ N) :
      c w x = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val := by
    simp only [c, hker x hx, w.2.property.2.1, mul_one]
  have ex (w : D) : ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c w x).val * x := by
    apply shift_of_cocycle lh (c w)
    · intro x hx
      have h := hj hx
      rw [cn w x (hjk.le (mem_sup_left h)), hb.zero x h, ZMod.val_zero, pow_zero,
        one_mul, hz _ _ hx]
    · intro x hx
      rw [cn w x hx]
      apply cent
      intro y
      rw [map_mul, map_pow, map_pow, w.2.property.1, ht]
    · intro x y
      have hw := w.2.property.2.2 (q x) (q y)
      simp only [c, ← hρ, hb.factor, hg, scalar_add (exp _), map_mul, map_pow,
        w.2.property.1, ht]
      calc
        _ = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val *
            (w.2.val.1 ^ (b y).val * t w.1 ^ (g y).val) *
            (w.2.val.1 ^ (β (q x) (q y)).val * t w.1 ^ (γ (q x) (q y)).val *
            w.2.val.2 (q x * q y)) := by ac_rfl
        _ = _ := by rw [← hw, mul_mul_mul_comm]
  choose a ha using ex
  apply Nat.card_le_card_of_injective a
  intro w v e
  have ec (x) : c w x = c v x := by
    apply Subtype.ext
    apply mul_right_cancel (b := x)
    rw [← ha, ← ha, e]
  obtain ⟨y,hy,ey⟩ := hb.unit
  have hyN := hjk.le (mem_sup_right hy)
  have eu : w.1 = v.1 := by
    apply hi
    rcases sep with hs|hs
    · obtain ⟨x,hx,ex⟩ := hs.unit
      have hxN := hjk.le (mem_sup_left hx)
      simpa only [cn w x hxN, cn v x hxN, hb.zero x hx, ex, ZMod.val_zero, ZMod.val_one,
        pow_zero, pow_one, one_mul] using ec x
    · rw [hs,hs]
  have es : w.2.val.1 = v.2.val.1 := by
    simpa only [cn w y hyN, cn v y hyN, eu, ey, ZMod.val_one, pow_one, mul_left_inj]
      using ec y
  have ef : w.2.val.2 = v.2.val.2 := by
    funext z
    obtain ⟨r,rfl⟩ := sur z
    have h := ec r
    simp only [c, es, eu, mul_right_inj] at h
    exact h
  obtain ⟨u,w⟩ := w
  obtain ⟨u',v⟩ := v
  change u = u' at eu
  subst u'
  exact congrArg (Sigma.mk u) (Subtype.ext (Prod.ext es ef))
section Modules
variable {F : Type} [CommGroup F]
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
end Modules
lemma shift_saturation [Finite P] [N.Normal] [L.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (he : IsElemAb p L) (hlj : L ≤ J) (hjn : J ≤ N)
    (ρ : (P ⧸ N) →* MulAut L) (hρ : ∀ x, ρ (QuotientGroup.mk' N x) = MulAut.conjNormal x)
    {β : (P ⧸ N) → (P ⧸ N) → ZMod p} {b : P → ZMod p}
    (hb : Coordinates J N (QuotientGroup.mk' N) β b) (hβ : ScalarClass β)
    [Fintype (P ⧸ N)] {r h j : ℕ} {D : Coeff (P ⧸ N) p r h} {B : Coeff (P ⧸ N) p h j}
    {ι : L → (P ⧸ N) → Col p r} (res : Resolution ρ D B ι)
    (hu : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card (shiftGroup N L J hlj) = Nat.card L ∧ obsRank β D B = h := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have hbnd : Nat.card (Fibre ρ β β 1) ≤ Nat.card (shiftGroup N L J hlj) := by
    have h1 := fibre_bound hp he hlj le_rfl (sup_eq_right.mpr hjn) q
      (QuotientGroup.mk'_surjective N) hker ρ hρ hb hb.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1
  have h1 (x) : ι 1 x = 0 := by
    have e := res.mul (1 : L) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := (fibre_lower hp res hβ hβ 1 0 h1 0 (by simp)).trans
    (Nat.mul_le_mul_right _ hbnd)
  have ub := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).1
  have eq : obsRank β D B = h := le_antisymm ub ((Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_mul_le_mul_left (hlow.trans (Nat.mul_le_mul_right _ hu)) Nat.card_pos))
  rw [eq] at hlow
  exact ⟨le_antisymm hu (Nat.le_of_mul_le_mul_right hlow (pow_pos hp.pos _)),eq⟩
lemma contracted [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
    {ρ : W →* MulAut V} {ι : V → W → Col p r} (res : Resolution ρ D B ι)
    (q : P →* W) (sur : Function.Surjective q)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hz : ∀ x, conv B (f x) = 0) (b : Col p h)
    (hk : ∀ x, q x = 1 → ∀ t, f x t = c x • b) :
    twist β B (fun _ => b) ∈ LinearMap.range (clinear B) := by
  have sur' := sur
  choose s hs using sur
  let v (t : W) := f (s t) 1 - c (s t) • b
  have hv (x : P) : v (q x) = f x 1 - c x • b := by
    let n := x * (s (q x))⁻¹
    have hn : q n = 1 := by simp [n,hs]
    have e : x = n * s (q x) := by simp [n]
    have e1 := hf n (s (q x)) 1
    have e2 := hc.factor n (s (q x))
    rw [← e,hk n hn,hn,mul_one] at e1
    rw [← e,hn,(hβ.1 _).1,add_zero] at e2
    unfold v
    rw [e1,e2,add_smul]
    abel
  have step (x : P) (a : W) :
      β a (q x) • b = f x a - c x • b - (v (a * q x) - v a) := by
    have e := hv (s a * x)
    rw [map_mul,hs,hf,hs,one_mul,hc.factor,hs,add_smul,add_smul] at e
    rw [e]
    unfold v
    abel
  obtain ⟨w,hw⟩ := res.constantsB (conv B v 1)
  refine ⟨w-v,?_⟩
  rw [map_sub]
  change conv B w - conv B v = _
  rw [hw]
  funext t
  obtain ⟨x,rfl⟩ := sur' t
  have e := congrFun (hz x) 1
  simp only [conv,mul_one,Pi.zero_apply] at e
  simp only [twist, ← map_smul,step,map_sub,Finset.sum_sub_distrib,e,res.augB,
    conv,mul_one,Pi.sub_apply]
  abel
lemma induced_cocycle [N.Normal] [J.Normal] (hp : p.Prime) (hn : IsElemAb p N)
    (hjn : J ≤ N) {r : ℕ} (q : P →* W) (sur : Function.Surjective q)
    (hk : ∀ x, q x = 1 ↔ x ∈ N) (ι : J → W → Col p r)
    (hm : ∀ x y t, ι (x*y) t = ι x t + ι y t)
    (he : ∀ x (a : J) t, ι (MulAut.conjNormal x a) t = ι a (t * q x)) :
    ∃ F : P → W → Col p r, (∀ x y t, F (x*y) t = F x t + F y (t*q x)) ∧
      ∀ a : J, F a = ι a := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hn.1 _ a.property _ b.property) }
  obtain ⟨π,hπ⟩ := retractEA hp (fun x : N => Subtype.ext
    (show (x : P) ^ p = 1 from hn.2 x x.property)) (J.subgroupOf N)
  let proj (a : N) : J := ⟨(π a).val.val,(π a).property⟩
  have hproj (a b : N) : proj (a*b) = proj a * proj b := by
    apply Subtype.ext
    change (π (a*b)).val.val = _
    rw [map_mul]; rfl
  choose s hs using sur
  let n (x : P) (t : W) : N := ⟨s t * x * (s (t*q x))⁻¹,
    (hk _).mp (by simp only [map_mul,map_inv,hs,mul_inv_cancel])⟩
  refine ⟨fun x t => ι (proj (n x t)) 1,?_,?_⟩
  · intro x y t
    have h : n (x*y) t = n x t * n y (t*q x) := by
      apply Subtype.ext
      simp only [n,map_mul,Subgroup.coe_mul,mul_assoc]
      group
    dsimp only
    rw [h,hproj,hm]
  intro a
  funext t
  have eq : proj (n a t) = MulAut.conjNormal (s t) a := by
    let j := MulAut.conjNormal (s t) a
    let u : J.subgroupOf N := ⟨⟨j.val,hjn j.property⟩,j.property⟩
    have hn : n a t = u.val := Subtype.ext (by
      change s t * a.val * (s (t*q a))⁻¹ = s t * a.val * (s t)⁻¹
      rw [(hk _).mpr (hjn a.property),mul_one])
    apply Subtype.ext
    change (π (n a t)).val.val = _
    rw [hn,hπ]
  dsimp only
  rw [eq,he,hs,one_mul]
lemma restricted_scalar [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [J.Normal] (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (q : P →* W) (sur : Function.Surjective q) (hk : ∀ x, q x = 1 ↔ x ∈ N)
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    {h : ℕ} (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hj : ∀ x ∈ J, ∀ t, f x t = 0) (e : P) (hen : e ∈ N) (heu : c e = 1) :
    ∀ x, q x = 1 → ∀ t, f x t = c x • f e 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have qe := (hk e).mpr hen
  have con (t : W) : f e t = f e 1 := by
    obtain ⟨g,rfl⟩ := sur t
    have h := commutator_le.mp hz g (mem_top _) e hen
    have eq := hf ⁅g,e⁆ (e*g) 1
    rw [show ⁅g,e⁆ * (e*g) = g*e by rw [commutatorElement_def]; group,
      hj _ h, (hk _).mpr (hjn h), mul_one, zero_add, hf, hf, qe, one_mul, one_mul,
      add_comm (f e 1)] at eq
    exact add_left_cancel eq
  have hej : e ∉ J := fun h => one_ne_zero (heu.symm.trans (hc.zero e h))
  have join : zpowers e ⊔ J = N := by
    apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hen) hjn)
    rw [← card_index hjn,hi,← card_index (show J ≤ zpowers e ⊔ J from le_sup_right)]
    exact Nat.mul_le_mul_left _ (prime_step hp hP
      (fun h => hej (h (mem_sup_left (mem_zpowers e)))))
  intro x hx t
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (join.ge ((hk x).mp hx))
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hw
  have en (n : ℕ) : f (e^n) t = c (e^n) • f e 1 := by
    induction n with
    | zero => rw [pow_zero,hj _ J.one_mem,hc.zero _ J.one_mem,zero_smul]
    | succ n ih =>
      rw [pow_succ,hf,ih,con (t*q (e^n)),hc.factor,qe,(hβ.1 _).2,add_zero,heu,
        add_smul,one_smul]
  rw [hf,hj _ hy,add_zero,hc.factor,hc.zero _ hy,(hk _).mpr (hjn hy),
    (hβ.1 _).2,add_zero,add_zero,en]
set_option maxHeartbeats 1000000 in
lemma strict_shift [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hn' : IsElemAb p N) (he : IsElemAb p J)
    (hc : J ≤ centralizer (N : Set P)) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J) :
    Nat.card J < Nat.card (shiftGroup N J J le_rfl) := by
  classical
  by_contra! hu
  let : Fintype (P ⧸ N) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hk (x) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := J)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := J)) le
  obtain ⟨β,c,hc',hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
  obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
    (fun x y : J => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : J => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
  have eq := (shift_saturation hp hP he le_rfl hjn ρ (fun _ => rfl) hc' hβ res hu).2
  obtain ⟨F,hF,hJ⟩ := induced_cocycle hp hn' hjn q sur hk ι res.mul
    (fun x => res.equivariant (q x))
  let f (x : P) := conv D (F x)
  have hf (x y : P) (t) : f (x*y) t = f x t + f y (t*q x) := by
    simp only [f,conv,hF,map_add,Finset.sum_add_distrib,mul_assoc]
  have hzero (x : P) (hx : x ∈ J) (t) : f x t = 0 := by
    unfold f
    rw [hJ ⟨x,hx⟩]
    exact res.vanish _ _
  obtain ⟨e,hen,heu⟩ := hc'.unit
  have heq := restricted_scalar hp hP hjn hi hz q sur hk hc' hβ f hf hzero e hen heu
  have he1 : f e = fun _ => f e 1 := funext fun t => by
    simpa only [heu,one_smul] using heq e ((hk _).mpr hen) t
  have hmem := contracted res q sur hc' hβ f hf (fun x => res.zero (F x)) (f e 1) heq
  rw [← he1] at hmem
  have he0 := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).2.2
    eq (f e) (res.zero _) hmem
  obtain ⟨a,ha⟩ := (res.exactD (F e)).mp he0
  have ea : F a = F e := (hJ a).trans ha
  let z := e * (a : P)⁻¹
  have zn : z ∈ N := N.mul_mem hen (N.inv_mem (hjn a.property))
  have f1 (t) : F 1 t = 0 := by
    have h := hF 1 1 t
    rw [one_mul,map_one,mul_one] at h
    exact add_eq_left.mp h.symm
  have zf (t) : F z t = 0 := by
    have h := hF (a : P) (a : P)⁻¹ t
    rw [mul_inv_cancel,f1,(hk _).mpr (hjn a.property),mul_one,ea] at h
    unfold z
    rw [hF,(hk _).mpr hen,mul_one]
    exact h.symm
  have zc : z ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    have mem := commutator_le.mp hz g (mem_top _) z zn
    have zero : F ⁅g,z⁆ = F 1 := by
      funext t
      have h := hF ⁅g,z⁆ (z*g) t
      rw [show ⁅g,z⁆ * (z*g) = g*z by rw [commutatorElement_def]; group,
        (hk _).mpr (hjn mem),mul_one,hF g z,hF z g,(hk _).mpr zn,mul_one,zf,zf,
        add_zero,zero_add] at h
      rw [f1]
      exact add_eq_right.mp h.symm
    have hz' : (⟨⁅g,z⁆,mem⟩ : J) = 1 := res.inj
      ((hJ _).symm.trans (zero.trans (hJ 1)))
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hz')
  have ez := J.mul_mem (hs z zc (hn'.2 z zn)) a.property
  rw [show z * (a : P) = e by simp [z]] at ez
  exact one_ne_zero (heu.symm.trans (hc'.zero _ ez))
end Plane
lemma plane_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hk : K.Normal) (hl : L.Normal)
    (he : IsElemAb p L) (hc : L ≤ centralizer (N : Set P))
    (hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hlj : L ≤ J) (hlk : L ≤ K)
    (h : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card L * sCard p P ≤ Nat.card (shiftGroup N L (J ⊓ K) (le_inf hlj hlk)) := by
  classical
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
  have hρ (x) : ρ (q x) = MulAut.conjNormal x := rfl
  obtain ⟨β,b,hb,hβ⟩ := coordinates hp hP hjk hij
  obtain ⟨γ,g,hg,hγ⟩ := coordinates hp hP ((sup_comm K J).trans hjk) hik
  have atOne : Nat.card (Fibre ρ β γ 1) ≤ Nat.card L := by
    have h1 := fibre_bound hp he hlj le_rfl hjk q sur hker ρ hρ hb hg.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1.trans h
  let T := {z : P // z ∈ center P ∧ z ^ p = 1}
  let : Fintype T := Fintype.ofFinite _
  let t : T → L := fun u => ⟨u.val, hs u.val u.property.1 u.property.2⟩
  have ht (u : T) (x) : ρ x (t u) = t u := by
    obtain ⟨x,rfl⟩ := sur x
    rw [hρ]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, mem_center_iff.mp (show (t u).val ∈ center P from u.property.1),
      mul_inv_cancel_right]
  have hlow (u : T) := affine_count hp (hP.to_quotient N)
    (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property))
    ρ hβ hγ atOne (t u) (ht u)
  refine le_trans ?_ (fibre_bound hp he (le_inf hlj hlk) inf_le_left hjk q sur hker ρ hρ hb hg.factor
    t (fun _ _ e => Subtype.ext (congrArg (fun a : L => a.val) e)) (Or.inl hg) ht
    (fun u x hx => by rw [hg.zero x hx.2, ZMod.val_zero, pow_zero]))
  rw [Nat.card_sigma]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hlow u))
  change Nat.card L * Nat.card T ≤ ∑ _u : T, Nat.card L
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := T),
    mul_comm]
lemma separating_plane [Finite P] (hp : p.Prime)
    (hkn : K ≤ N) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ K) (hpw : ∀ n ∈ N, n ^ p ∈ K)
    {x : P} (hxn : x ∈ N) (hxk : x ∉ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ x ∉ J ∧ zpowers x ⊔ J = N := by
  let s : Set ℕ := {i | ∃ J : Subgroup P, Nat.card J = i ∧ K ≤ J ∧ J ≤ N ∧ x ∉ J}
  have hs : s.Nonempty := ⟨_, K, rfl, le_rfl, hkn, hxk⟩
  have hb : BddAbove s := by
    refine ⟨Nat.card N, ?_⟩
    rintro _ ⟨J, rfl, _, hj, _⟩
    exact card_le_of_le hj
  obtain ⟨J, he, hkj, hjn, hxj⟩ := Nat.sSup_mem hs hb
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
  have idx (y : P) (hy : y ∈ N) (hyj : y ∉ J) : J.relIndex (zpowers y ⊔ J) = p := by
    rw [relIndex_sup_right]
    have hpow : (QuotientGroup.mk' J y) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hkj (hpw y hy))
    have hne' : QuotientGroup.mk' J y ≠ 1 := fun h => hyj ((QuotientGroup.eq_one_iff _).mp h)
    have hi := relIndex_ker (zpowers y) (QuotientGroup.mk' J)
    rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at hi
    have : Fact p.Prime := ⟨hp⟩
    exact hi.trans (orderOf_eq_prime hpow hne')
  have hall : zpowers x ⊔ J = N := by
    refine le_antisymm (sup_le (zpowers_le.mpr hxn) hjn) ?_
    intro y hy
    by_cases hyj : y ∈ J
    · exact mem_sup_right hyj
    have hx' : x ∈ zpowers y ⊔ J := by
      by_contra hn
      have hm := le_csSup hb (show Nat.card ↥(zpowers y ⊔ J) ∈ s from
        ⟨_, rfl, hkj.trans le_sup_right, sup_le (zpowers_le.mpr hy) hjn, hn⟩)
      exact hyj ((eq_of_le_of_card_ge le_sup_right (hm.trans he.ge)).ge
        (mem_sup_left (mem_zpowers y)))
    have hxy : zpowers x ⊔ J = zpowers y ⊔ J := by
      apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hx') le_sup_right)
      rw [← card_index (show J ≤ zpowers y ⊔ J from le_sup_right), idx y hy hyj,
        ← card_index (show J ≤ zpowers x ⊔ J from le_sup_right), idx x hxn hxj]
    exact hxy.ge (mem_sup_left (mem_zpowers y))
  exact ⟨J, hkj, hjn, by rw [← hall]; exact idx x hxn hxj, hxj, hall⟩
lemma layer_comm (b : Layers p N L K) : ⁅(⊤ : Subgroup P),N⁆ ≤ K := by
  rw [b.base]
  exact le_sup_right.trans le_sup_left
lemma layer_cent (b : Layers p N L K) : L ≤ centralizer (N : Set P) :=
  fun _ h => ((b.soc _).mp h).2.1
lemma single_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p) :
    Nat.card L ≤ Nat.card (shiftGroup N L J (b.lk.trans hkj)) := by
  classical
  have hl := b.ln
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans ((layer_comm b).trans hkj))
  by_cases hu : Nat.card (shiftGroup N L J (b.lk.trans hkj)) ≤ Nat.card L
  · have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, layer_cent b a.property x hx, mul_inv_cancel_right]
      rfl
    let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
    let : Fintype (P ⧸ N) := Fintype.ofFinite _
    have he := socle_elem b
    obtain ⟨β,c,hc,hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
    obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
      (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
      (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
    exact (shift_saturation hp hP he (b.lk.trans hkj) hjn ρ (fun _ => rfl) hc hβ res hu).1.ge
  exact le_of_not_ge hu
lemma saturated_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (he : Nat.card (shiftGroup N L J (b.lk.trans hkj)) = Nat.card L) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  have hz := layer_comm b
  suffices ∀ R : Subgroup P, ∀ hkr : K ≤ R, R ≤ J →
      Nat.card L * sCard p P ^ (Nat.log p (R.relIndex N) - 1) ≤
        Nat.card (shiftGroup N L R (b.lk.trans hkr)) from this K le_rfl hkj
  intro R
  induction R using WellFoundedGT.induction with
  | ind R ih =>
    intro hkr hrj
    by_cases hjr : J ≤ R
    · have er := le_antisymm hrj hjr
      subst R
      have elog : Nat.log p p = 1 := by simpa using Nat.log_pow hp.one_lt 1
      rw [hi, elog, Nat.sub_self, pow_zero, mul_one]
      exact he.ge
    obtain ⟨x,hx,hxr⟩ := Set.not_subset.mp (show ¬ (J : Set P) ⊆ R from hjr)
    have hr : R.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl (hrj.trans hjn)).trans (hz.trans hkr))
    have pw (n : P) (hn : n ∈ N) : n ^ p ∈ R := by
      apply hkr
      rw [b.base]
      exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
    let T := zpowers x ⊔ R
    have hrt : R < T := lt_of_le_not_ge le_sup_right
      (fun h => hxr (h (mem_sup_left (mem_zpowers x))))
    have htj : T ≤ J := sup_le (zpowers_le.mpr hx) hrj
    have hti : R.relIndex T = p := by
      have hpow : (QuotientGroup.mk' R x) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (pw x (hjn hx))
      have hne : QuotientGroup.mk' R x ≠ 1 :=
        fun h => hxr ((QuotientGroup.eq_one_iff _).mp h)
      have h := relIndex_ker (zpowers x) (QuotientGroup.mk' R)
      rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at h
      have : Fact p.Prime := ⟨hp⟩
      unfold T
      rw [relIndex_sup_right]
      exact h.trans (orderOf_eq_prime hpow hne)
    have e := relIndex_mul_relIndex R T N hrt.le (htj.trans hjn)
    have e' := relIndex_mul_relIndex T J N htj hjn
    rw [hti] at e
    rw [hi] at e'
    have epos : 0 < T.relIndex J := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← pow_index hp hP]
      exact pow_pos hp.pos _
    have lt : 1 ≤ Nat.log p (T.relIndex N) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one,← e']; exact Nat.le_mul_of_pos_left _ epos)
    have el : Nat.log p (R.relIndex N) = 1 + Nat.log p (T.relIndex N) := by
      apply Nat.pow_right_injective hp.one_lt
      dsimp only
      rw [pow_index hp hP, pow_add, pow_one, pow_index hp hP,e]
    have rem := ih T hrt (hkr.trans hrt.le) htj
    rw [show Nat.log p (R.relIndex N) - 1 = Nat.log p (T.relIndex N) - 1 + 1 by omega,
      pow_succ, ← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ rem).trans ?_
    obtain ⟨B,hrb,hbn,hbi,hxb,hjoin⟩ := separating_plane hp (hrj.trans hjn)
      (hz.trans hkr) pw (hjn hx) hxr
    have hb : B.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hbn).trans ((hz.trans hkr).trans hrb))
    have hj : J.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
    have hjb : J ⊔ B = N := le_antisymm (sup_le hjn hbn)
      (hjoin.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))
    have hs (s : P) (hs : s ∈ center P) (hs' : s ^ p = 1) : s ∈ L :=
      (b.soc _).mpr ⟨hmn (max_contains hp hP hm hs'
        (fun y _ => mem_center_iff.mp hs y)), fun y _ => mem_center_iff.mp hs y, hs'⟩
    have hplane := plane_obstruction hp hP hn hj hb b.ln (socle_elem b) (layer_cent b)
      hs hjb hi hbi (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)) he.le
    let E := shiftGroup N L (J ⊓ B) (le_inf (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)))
    let F := shiftGroup N L T (b.lk.trans (hkr.trans hrt.le))
    let A := shiftGroup N L R (b.lk.trans hkr)
    have subE : E ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y ⟨hrj hy,hrb hy⟩⟩
    have subF : F ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y (hrt.le hy)⟩
    have hinter : E ⊓ F ≤ shiftGroup N L J (b.lk.trans hkj) := by
      intro a ha
      refine ⟨ha.1.1, ha.1.2.1, fun y hy => ?_⟩
      obtain ⟨l,hl,k,hk,rfl⟩ := mem_sup_of_normal_right.mp (hjoin.ge (hjn hy))
      have hk' : k ∈ J := (J.mul_mem_cancel_left (zpowers_le.mpr hx hl)).mp hy
      rw [map_mul, ha.2.2.2 l (mem_sup_left hl), ha.1.2.2 k ⟨hk',hk⟩]
    have hind : sCard p P ≤ F.relIndex E := by
      have hbound := (card_le_of_le hinter).trans he.le
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := L))
      exact hplane.trans ((card_inf_index E F).ge.trans (Nat.mul_le_mul_right _ hbound))
    have commute : E ≤ centralizer (F : Set (MulAut P)) := fun _ he _ hf =>
      (shift_properties (socle_elem b) (b.lk.trans hkr) N).elem.1 _ (subF hf) _ (subE he)
    exact (Nat.mul_le_mul_left (Nat.card F) hind).trans
      ((card_join commute).ge.trans (card_le_of_le (sup_le subE subF)))
lemma lifted_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hj : J.Normal) (hjm : J ≤ M) (hi : J.relIndex M = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) :
    Nat.card M ≤ Nat.card (shiftGroup M J J le_rfl) := by
  have hlt : J < M := ⟨hjm, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩
  obtain ⟨T,hjt,htm,hti,ht,_⟩ := invariant_section hp hP hP MulAut.conj hlt
    (fun g x hx => hj.conj_mem x hx g) (fun g x hx => hm.2.conj_mem x hx g)
  have et : J = T := eq_of_le_of_card_ge hjt (Nat.le_of_mul_le_mul_right
    (show Nat.card T * p ≤ Nat.card J * p by
      rw [← hti,card_index htm,hti,← hi,card_index hjm]) hp.pos)
  subst T
  have hz : ⁅(⊤ : Subgroup P),M⁆ ≤ J :=
    commutator_le.mpr fun g _ x hx => ht g x hx
  have ha : IsElemAb p J := ⟨fun x hx y hy => hm.1.1.1 x (hjm hx) y (hjm hy),
    fun x hx => hm.1.1.2 x (hjm hx)⟩
  have hc : J ≤ centralizer (M : Set P) :=
    fun x hx y hy => hm.1.1.1 y hy x (hjm hx)
  have lb := strict_shift hp hP hm.2 hj hm.1.1 ha hc hjm hi hs hz
  let D := shiftGroup M J J le_rfl
  have hd : IsPGroup p D := fun x => ⟨1,by
    rw [pow_one]; exact Subtype.ext ((shift_properties ha le_rfl M).elem.2 _ x.property)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,ed⟩ := hd.exists_card_eq
  obtain ⟨j,ej⟩ := (hP.to_subgroup J).exists_card_eq
  change Nat.card J < Nat.card D at lb
  rw [ej,ed] at lb
  change Nat.card M ≤ Nat.card D
  rw [← card_index hjm, hi, ej, ed, ← pow_succ]
  exact pow_le_pow_right₀ hp.one_lt.le (Nat.succ_le_iff.mpr ((pow_lt_pow_iff_right₀ hp.one_lt).mp lb))
lemma choose_character [Finite P] (hp : p.Prime)
    (b : Layers p N L K) (hmn : M ≤ N) (hne : ¬ M ≤ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ M ⊔ J = N := by
  obtain ⟨x, hx, hxk⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ K from hne)
  have pw (n : P) (hn : n ∈ N) : n ^ p ∈ K := by
    rw [b.base]
    exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
  obtain ⟨J,hkj,hjn,hi,_,hall⟩ :=
    separating_plane hp b.knle (layer_comm b) pw (hmn hx) hxk
  refine ⟨J, hkj, hjn, hi, ?_⟩
  exact le_antisymm (sup_le hmn hjn) (hall.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))
lemma conj_kernel : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · exact fun h y => (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · exact fun h => MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm
lemma conj_comm {a : MulAut P} {y : P} (hz : a y * y⁻¹ ∈ center P) :
    MulAut.conj y * a = a * MulAut.conj y := by
  rw [← conj_kernel, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hz
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulAut.mul_apply]
  conv_lhs => rw [← hz]
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
lemma shifts_comm {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    inn N ≤ centralizer (D : Set (MulAut P)) := by
  rintro _ ⟨n, hn, rfl⟩ a ha
  exact (conj_comm (d.central a ha n hn)).symm
lemma s_gt_one [Finite P] (hp : p.Prime) (hE : Edge p P) : 1 < sCard p P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hE.2.2.1 ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have := hE.1.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center P)
  have hz' : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
  have ho := orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hE.1.dvd_orderOf hz')
  obtain ⟨he, hn⟩ := orderOf_eq_prime_iff.mp ho
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨_, (center P).pow_mem z.property _, he⟩, ⟨1, one_mem _, one_pow _⟩,
      fun h => hn (congrArg Subtype.val h)⟩⟩
lemma twoChars [Finite P] [hp : Fact p.Prime] (hg : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ χ : P →* Cp p × Cp p, Function.Surjective χ ∧ frattini P ≤ χ.ker := by
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hn ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  have : Fact (Nat.card (Cp p)).Prime := ⟨hc.symm ▸ hp.out⟩
  have coatom : IsCoatom (⊥ : Subgroup (Cp p)) :=
    ⟨bot_ne_top, fun K h => K.eq_bot_or_eq_top_of_prime_card.resolve_left h.ne'⟩
  obtain ⟨f,hf⟩ := primeQuotient hg hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨U,hu,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩).isMulCommutative).elim
  have := hg.isNilpotent
  have : U.Normal := NormalizerCondition.normal_of_coatom U
    Group.normalizerCondition_of_isNilpotent hu
  have : Nontrivial (P ⧸ U) := not_subsingleton_iff_nontrivial.mp
    (fun h => hu.1 (QuotientGroup.subgroup_eq_top_of_subsingleton U h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient U) hc
  let b := g.comp (QuotientGroup.mk' U)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective U)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  refine ⟨f.prod b,?_,fun y hy => MonoidHom.mem_ker.mpr (Prod.ext
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hf coatom) hy))
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hb coatom) hy)))⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]
lemma not_central [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) : ¬ M ≤ center P := by
  intro hmc
  have : Fact p.Prime := ⟨hp⟩
  have hbig : 1 < Nat.card M := by
    let f (z : {z : P // z ∈ center P ∧ z ^ p = 1}) : M :=
      ⟨z, max_contains hp hE.1 hm z.property.2 (fun y _ => mem_center_iff.mp z.property.1 y)⟩
    exact (s_gt_one hp hE).trans_le (Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (congrArg (fun m : M => m.val) h)))
  obtain ⟨χ,hχ,hφ⟩ := twoChars hE.1 hE.2.2.1
  have tr (x : P) (hx : x ∈ M) : χ x = 1 :=
    MonoidHom.mem_ker.mp (hφ (hS x (hmc hx) (hm.1.2 x hx)))
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  have gen : ∀ x, x ∈ zpowers g := fun _ =>
    mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp hg).2
  have d (v : M) : orderOf v ∣ orderOf g := by
    rw [hg, orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (hm.1.2 _ v.property)
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun v w => Subtype.ext (hm.1.1 _ v.property _ w.property) }
  let u (v : M) := monoidHomOfForallMemZpowers gen (d v)
  let b (v : M × M) : P →* M :=
    (u v.1).comp ((MonoidHom.fst _ _).comp χ) * (u v.2).comp ((MonoidHom.snd _ _).comp χ)
  have fix (v : M × M) (x : P) (hx : x ∈ M) : b v x = 1 := by simp [b,tr x hx]
  let D := shiftGroup M M M le_rfl
  have shifts (v : M × M) : ∃ a : D, ∀ x : P, a.val x = (b v x : P) * x := by
    let a : MulAut P :=
      { toFun x := (b v x : P) * x
        invFun x := (b v x : P)⁻¹ * x
        left_inv x := by simp [fix v _ (b v x).property]
        right_inv x := by simp [fix v _ (b v x).property]
        map_mul' x y := by
          rw [map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (b v y : P),
            ← mem_center_iff.mp (hmc (b v y).property) x, mul_assoc] }
    have diff (x : P) : a x * x⁻¹ = b v x := mul_inv_cancel_right _ _
    refine ⟨⟨a,fun x => (diff x).symm ▸ (b v x).property, fun x _ =>
      (diff x).symm ▸ hmc (b v x).property, fun x hx => ?_⟩,fun x => rfl⟩
    exact mul_inv_eq_one.mp ((diff x).trans (congrArg Subtype.val (fix v x hx)))
  choose a ha using shifts
  have hi : Function.Injective a := by
    intro v w h
    have he (x : P) : b v x = b w x := Subtype.ext (mul_right_cancel
      ((ha v x).symm.trans (by rw [h,ha])))
    obtain ⟨x,hx⟩ := hχ (g,1)
    obtain ⟨y,hy⟩ := hχ (1,g)
    exact Prod.ext (by simpa [b,hx,u] using he x) (by simpa [b,hy,u] using he y)
  have hbd : Nat.card (M × M) ≤ Nat.card M := (Nat.card_le_card_of_injective a hi).trans
    ((size_le hp hE.2.1 (shift_properties hm.1 le_rfl M).elem).trans_eq
      (by rw [hE.2.2.2,hm.2]))
  rw [Nat.card_prod] at hbd
  exact (lt_mul_of_one_lt_right Nat.card_pos hbig).not_ge hbd
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) (hc : M.Characteristic) :
    ∃ J : Subgroup P, J.Characteristic ∧ J ≤ M ∧ J.relIndex M = p ∧
      ∀ x ∈ center P, x ^ p = 1 → x ∈ J := by
  have ht : M ⊓ center P < M := lt_of_le_of_ne inf_le_left
    (fun h => not_central hp hE hS hm (h.ge.trans inf_le_right))
  obtain ⟨J,hj,hjm,hi,hfix,_⟩ := invariant_section hp hE.1 hE.2.1 (MonoidHom.id _) ht
    (fun g _ hx => characteristic_iff_le_comap.mp (by infer_instance) g hx)
    (fun g _ hx => characteristic_iff_le_comap.mp hc g hx)
  refine ⟨J, characteristic_iff_le_comap.mpr ?_, hjm, hi, fun x hx he =>
    hj ⟨max_contains hp hE.1 hm he (fun y _ => mem_center_iff.mp hx y), hx⟩⟩
  intro g x hx
  have h : g x * x⁻¹ * x ∈ J := J.mul_mem (hfix g x (hjm hx)) hx
  rw [inv_mul_cancel_right] at h
  exact h
lemma inn_ea (hm : IsElemAb p M) : IsElemAb p (inn M) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hm.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hm.2 x hx, map_one]
lemma shift_product {D : Subgroup (MulAut P)} (d : Shifts p N L K D)
    (hm : IsMaximum p M) (hmn : M ≤ N) :
    IsElemAb p (inn M ⊔ D) ∧ Nat.card ↥(inn M ⊔ D) =
      Nat.card D * (D.comap MulAut.conj).relIndex M := by
  have hc := (map_mono hmn).trans (shifts_comm d)
  exact ⟨ea_join (inn_ea hm.1) d.elem hc, by rw [card_join hc, relIndex_comap]⟩
lemma idx_pos [Finite P] (K M : Subgroup P) : 0 < K.relIndex M :=
  Nat.pos_of_ne_zero (fun h => (Nat.card_pos (α := M)).ne' (by
    have he := card_inf_index M K
    rw [h, mul_zero] at he
    exact he.symm))
lemma shift_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card D ≤ Nat.card ↥(M ⊓ D.comap MulAut.conj) := by
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  apply Nat.le_of_mul_le_mul_right _ (idx_pos (D.comap MulAut.conj) M)
  rw [card_inf_index, ← hcard, hm.2, ← hE.2.2.2]
  exact size_le hp hE.2.1 hea
lemma log_index_add [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hkj : K ≤ J) (hjn : J ≤ N) :
    Nat.log p (K.relIndex J) + Nat.log p (J.relIndex N) = Nat.log p (K.relIndex N) := by
  rw [← Nat.log_pow hp.one_lt (Nat.log p (K.relIndex J) + _), pow_add,
    pow_index hp hP, pow_index hp hP, relIndex_mul_relIndex _ _ _ hkj hjn]
lemma evaluation_bound [Finite P] (hr : ∀ y ∈ R, y ^ p = 1) (x : P)
    (hc : ∀ y ∈ R, ⁅y,x⁆ ∈ center P) :
    Nat.card R ≤ Nat.card ↥(R ⊓ centralizer ({x} : Set P)) * sCard p P := by
  let f : R →* P :=
    { toFun := fun y => ⁅(y : P), x⁆
      map_one' := commutatorElement_one_left _
      map_mul' := by
        intro y z
        change ⁅(y : P) * z,x⁆ = ⁅(y : P),x⁆ * ⁅(z : P),x⁆
        rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc z z.property) y,
          mul_inv_cancel_right, mem_center_iff.mp (hc y y.property)] }
  have hk : f.ker.map R.subtype = R ⊓ centralizer ({x} : Set P) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, mem_centralizer_singleton_iff.mpr
        (commutatorElement_eq_one_iff_mul_comm.mp (MonoidHom.mem_ker.mp hz))⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, MonoidHom.mem_ker.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_singleton_iff.mp hy')), rfl⟩
  have hs (z : f.range) : (z : P) ∈ center P ∧ (z : P) ^ p = 1 := by
    obtain ⟨z, y, rfl⟩ := z
    refine ⟨hc y y.property, ?_⟩
    change f y ^ p = 1
    rw [← map_pow, show y ^ p = 1 from Subtype.ext (hr y y.property), map_one]
  have hcard : Nat.card f.range ≤ sCard p P :=
    Nat.card_le_card_of_injective (fun z : f.range =>
      (⟨z, hs z⟩ : {z : P // z ∈ center P ∧ z ^ p = 1}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun z : {z : P // z ∈ center P ∧ z ^ p = 1} => z.val) h))
  rw [← hk, card_map_of_injective R.subtype_injective, ← f.ker.card_mul_index, index_ker]
  exact Nat.mul_le_mul_left _ hcard
lemma restrictions [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (i : ℕ) {T : Subgroup P} (ht : T ≤ N) (hi : Nat.log p (T.relIndex N) ≤ i)
    (hr : R ≤ N) (hpw : ∀ y ∈ R, y ^ p = 1) (hc : ∀ y ∈ R, ∀ x ∈ N, ⁅y,x⁆ ∈ center P)
    (hf : R ≤ centralizer (T : Set P)) :
    Nat.card R ≤ Nat.card L * sCard p P ^ i := by
  have hs : 1 ≤ sCard p P := Nat.card_pos_iff.mpr
    ⟨⟨⟨1, one_mem _, one_pow _⟩⟩, inferInstance⟩
  induction i generalizing R T with
  | zero =>
    have he : T = N := by
      apply le_antisymm ht
      apply relIndex_eq_one.mp
      rw [← pow_index hp hP, Nat.eq_zero_of_le_zero hi, pow_zero]
    subst T
    rw [pow_zero, mul_one]
    exact card_le_of_le (fun _ hy => (b.soc _).mpr ⟨hr hy, hf hy, hpw _ hy⟩)
  | succ i ih =>
    by_cases hnt : N ≤ T
    · have hrl : R ≤ L := fun _ hy => (b.soc _).mpr
        ⟨hr hy, centralizer_le hnt (hf hy), hpw _ hy⟩
      exact (card_le_of_le hrl).trans (Nat.le_mul_of_pos_right _ (pow_pos hs _))
    obtain ⟨x, hx, hxT⟩ := Set.not_subset.mp (show ¬ (N : Set P) ⊆ T from hnt)
    let U := T ⊔ zpowers x
    have htu : T ≤ U := le_sup_left
    have hun : U ≤ N := sup_le ht (zpowers_le.mpr hx)
    have hu : 1 ≤ Nat.log p (T.relIndex U) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one]
      exact prime_step hp hP (fun h => hxT (h (mem_sup_right (mem_zpowers x)))))
    have hu' := log_index_add hp hP htu hun
    let R' := R ⊓ centralizer ({x} : Set P)
    have hfix : R' ≤ centralizer (U : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (le_centralizer_iff.mp (inf_le_left.trans hf))
        (zpowers_le.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.2)
    have hrec := ih hun (by omega) (show R' ≤ N from inf_le_left.trans hr)
      (fun _ hy => hpw _ hy.1) (fun _ hy => hc _ hy.1) hfix
    rw [pow_succ, ← Nat.mul_assoc]
    exact (evaluation_bound hpw x (fun _ hy => hc _ hy _ hx)).trans (Nat.mul_le_mul_right _ hrec)
lemma restriction_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card ↥(M ⊓ D.comap MulAut.conj) ≤
      Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - Nat.log p (K.relIndex M)) := by
  have := b.kn
  have ht := sup_le hmn b.knle
  have hi := log_index_add hp hP (show K ≤ M ⊔ K from le_sup_right) ht
  rw [relIndex_sup_right] at hi
  refine restrictions hp hP b _ ht (by omega) (inf_le_left.trans hmn)
    (fun y hy => hm.1.2 y hy.1) (fun y hy n hn => d.central (MulAut.conj y) hy.2 n hn) ?_
  apply le_centralizer_iff.mpr
  apply sup_le
  · exact fun x hx y hy => hm.1.1 y hy.1 x hx
  · intro k hk y hy
    exact mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from d.fixK _ hy.2 k hk)
lemma shift_count [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  obtain ⟨J, hkj, hjn, hi, hMJ⟩ := choose_character hp b hmn hne
  let D := shiftGroup N L J (b.lk.trans hkj)
  have d : Shifts p N L J D := shift_properties (socle_elem b) _ _
  have hr : M ⊓ D.comap MulAut.conj ≤ L := by
    intro x hx
    refine (b.soc x).mpr ⟨hmn hx.1, ?_, hm.1.2 x hx.1⟩
    have hc : N ≤ centralizer ({x} : Set P) := by
      rw [← hMJ]
      refine sup_le (fun _ hy => mem_centralizer_singleton_iff.mpr (hm.1.1 _ hy _ hx.1)) ?_
      intro z hz
      exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
        (show x * z * x⁻¹ = z from d.fixK _ hx.2 z hz)).symm
    exact fun _ hz => mem_centralizer_singleton_iff.mp (hc hz)
  exact saturated_obstruction hp hE.1 hn b hm hmn hkj hjn hi
    (le_antisymm ((shift_compare hp hE hm hmn d).trans (card_le_of_le hr))
      (single_obstruction hp hE.1 hn b hkj hjn hi))
structure Realizes (p : ℕ) (N L K M R : Subgroup P) : Prop where
  le : R ≤ M
  fix : R ≤ centralizer (K : Set P)
  move : ∀ y ∈ R, ∀ g : P, ⁅y,g⁆ ∈ L
  cent : ∀ y ∈ R, ∀ n ∈ N, ⁅y,n⁆ ∈ center P
  large : M ⊔ K ≠ N → Nat.card L * sCard p P ≤ Nat.card R
lemma realize [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    K.relIndex M = p ∧ ∃ R, Realizes p N L K M R ∧
      IsMaximum p (inn M ⊔ shiftGroup N L K b.lk) := by
  have := b.kn
  let D := shiftGroup N L K b.lk
  have d : Shifts p N L K D := shift_properties (socle_elem b) _ _
  have hd := shift_count hp hE hn b hm hmn hne
  let R := M ⊓ D.comap MulAut.conj
  let i := (D.comap MulAut.conj).relIndex M
  let m := Nat.log p (K.relIndex N)
  let t := Nat.log p (K.relIndex M)
  have hs := s_gt_one hp hE
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  have hr : Nat.card R * i = Nat.card M := card_inf_index _ _
  have hrD : Nat.card D ≤ Nat.card R := shift_compare hp hE hm hmn d
  have hupper : Nat.card R ≤ Nat.card L * sCard p P ^ (m - t) :=
    restriction_bound hp hE.1 b hm hmn d
  have hlow : Nat.card L * sCard p P ^ (m - 1) ≤ Nat.card R := hd.trans hrD
  have he : m - 1 ≤ m - t := by
    exact (pow_le_pow_iff_right₀ hs).mp
      (Nat.le_of_mul_le_mul_left (hlow.trans hupper) Nat.card_pos)
  have ht : 1 ≤ t := Nat.le_log_of_pow_le hp.one_lt (by
    rw [pow_one]; exact prime_step hp hE.1 hne)
  have htm : t ≤ m := Nat.log_mono_right (relIndex_le_of_le_right hmn (idx_pos K N).ne')
  have ht1 : t = 1 := by omega
  have ht' : K.relIndex M = p := by
    have h : p ^ t = K.relIndex M := pow_index hp hE.1 K M
    rwa [ht1, pow_one, eq_comm] at h
  have hrmax : Nat.card R ≤ Nat.card D := by
    rw [ht1] at hupper
    exact hupper.trans hd
  refine ⟨ht', R, ⟨inf_le_left, ?_, ?_, ?_, ?_⟩, auto_max hp hE hea hm ?_⟩
  · intro y hy k hk'
    exact (mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from
      d.fixK (MulAut.conj y) hy.2 k hk')).symm
  · exact fun y hy g => d.move (MulAut.conj y) hy.2 g
  · exact fun y hy n hn' => d.central (MulAut.conj y) hy.2 n hn'
  · intro hne'
    have h2 : 2 ≤ m := by
      by_contra! h
      have he' : m = t := by omega
      apply hne'
      apply eq_of_le_of_card_ge (sup_le hmn b.knle)
      rw [← card_index b.knle, ← card_index (show K ≤ M ⊔ K from le_sup_right),
        relIndex_sup_right]
      exact Nat.mul_le_mul_left _ (show K.relIndex N = K.relIndex M from
        (pow_index hp hE.1 K N).symm.trans ((congrArg (p ^ ·) he').trans
          (pow_index hp hE.1 K M))).le
    exact (Nat.mul_le_mul_left _ (show sCard p P ≤ sCard p P ^ (m - 1) from
      (pow_one _).ge.trans (pow_le_pow_right₀ hs.le (by omega)))).trans hlow
  · rw [hcard, ← hr]
    exact Nat.mul_le_mul_right _ hrmax
lemma line_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsMaximum p M) (hb : IsMaximum p B) (hi : K.relIndex M = p)
    (r : Realizes p N L K B R) (hint : R ⊓ (M ⊓ K) ≤ L) : Nat.card R ≤ Nat.card L * p := by
  have hc : R ≤ centralizer (↑(M ⊓ K) : Set P) := r.fix.trans (centralizer_le inf_le_right)
  have hea : IsElemAb p (R ⊔ (M ⊓ K)) := ea_join
    ⟨fun x hx y hy => hb.1.1 x (r.le hx) y (r.le hy), fun x hx => hb.1.2 x (r.le hx)⟩
    ⟨fun x hx y hy => hm.1.1 x hx.1 y hy.1, fun x hx => hm.1.2 x hx.1⟩ hc
  have h := (size_le hp hP hea).trans hm.2.ge
  rw [card_join hc, ← card_inf_index M K, hi] at h
  rw [← card_inf_index R (M ⊓ K)]
  exact Nat.mul_le_mul (card_le_of_le hint) (Nat.le_of_mul_le_mul_left h Nat.card_pos)
lemma derived_join (h : M ≤ centralizer (B : Set P)) (ha : B ≤ centralizer (B : Set P)) :
    ⁅M ⊔ B, M ⊔ B⁆ ≤ ⁅M,M⁆ := by
  have hc : M ⊔ B ≤ centralizer (B : Set P) := sup_le h ha
  have fac : ∀ x ∈ M ⊔ B, ∃ m ∈ M, ∃ b ∈ B, m * b = x := by
    intro x hx
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M B
      (h.trans (centralizer_le_normalizer _))] at hx
    exact hx
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨m, hm, z, hz, rfl⟩ := fac x hx
  obtain ⟨n, hn, w, hw, rfl⟩ := fac y hy
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.mpr (hc hy _ hz),
    mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr (h hm _ hw).symm, mul_one, mul_inv_cancel_right]
  exact commutator_mem_commutator hm hn
lemma q_le_derived [Finite P] (hm : IsMaximum p M) (hn : N.Normal) (hle : M ≤ N) :
    qInv p P ≤ Nat.log p (Nat.card ↥⁅N,N⁆) := by
  have h : normalClosure (M : Set P) ≤ N := normalClosure_le_normal hle
  have hq : qInv p P ≤ maxCost p M := Nat.sInf_le
    (s := {c | ∃ H : Subgroup P, IsMaximum p H ∧ maxCost p H = c}) ⟨M, hm, rfl⟩
  exact hq.trans (Nat.log_mono_right (card_le_of_le (commutator_mono h h)))
lemma q_zero [Finite P] (hm : IsMaximum p M) (hn : M.Normal) : qInv p P = 0 := by
  have h : ⁅M,M⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
    (fun _ hx _ hy => hm.1.1 _ hy _ hx)
  have hq := q_le_derived hm hn le_rfl
  simpa [h] using hq
lemma inn_normal (hn : N.Characteristic) : (inn N).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ a
  refine ⟨a x, characteristic_iff_le_comap.mp hn a hx, ?_⟩
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
lemma inner_loss [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    Nat.log p (Nat.card (inn N)) ≤ Nat.log p (Nat.card N) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Nat.card N := hcard.symm ▸ dvd_pow_self _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N from fun g => smul_one g)
  have hc : (z : P) ∈ center P := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g * (z : P) * g⁻¹ = (z : P) from
      congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have hbig : 1 < Nat.card ↥(N ⊓ center P) := by
    apply (N ⊓ center P).one_lt_card_iff_ne_bot.mpr
    intro he
    have hz' : (z : P) ∈ N ⊓ center P := ⟨z.property, hc⟩
    exact hz1 (Subtype.ext (mem_bot.mp (he ▸ hz')).symm)
  have hi : p ≤ Nat.card ↥(N ⊓ center P) := by
    obtain ⟨j, hj⟩ := (hP.to_subgroup (N ⊓ center P)).exists_card_eq
    rw [hj] at hbig ⊢
    have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hbig
    exact (pow_one p).ge.trans (pow_le_pow_right₀ hp.one_lt.le hpos)
  have hbound : p * Nat.card (inn N) ≤ Nat.card N := by
    have hcidx := card_inf_index N (MulAut.conj : P →* MulAut P).ker
    rw [relIndex_ker, conj_kernel] at hcidx
    exact (Nat.mul_le_mul_right _ hi).trans hcidx.le
  rw [hcard, Nat.log_pow hp.one_lt]
  refine (Nat.log_mono_right (b := p) (m := p ^ (k - 1)) ?_).trans
    (Nat.log_pow hp.one_lt _).le
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [← pow_succ', Nat.sub_add_cancel hk, ← hcard]
  exact hbound
lemma one_line [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Characteristic) (b : Layers p N L K)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (he : M ⊔ K = N) (hk : K < N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) (hd : D.Normal)
    (hmax : IsMaximum p (inn M ⊔ D)) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  have hcl : normalClosure (M : Set P) = N := by
    have hle : normalClosure (M : Set P) ≤ N := normalClosure_le_normal hmn
    apply b.generate _ inferInstance ((layer_le hp hE.1 b hm hmn).trans le_normalClosure)
    exact le_antisymm (sup_le hle b.knle) (he.ge.trans (sup_le_sup_right le_normalClosure _))
  have hne : ⁅N,N⁆ ≠ ⊥ := by
    intro hc
    have ha := commutator_eq_bot_iff_le_centralizer.mp hc
    apply hk.not_ge
    rw [← he]
    exact sup_le (fun x hx => b.lk ((b.soc x).mpr ⟨hmn hx, ha (hmn hx), hm.1.2 x hx⟩)) le_rfl
  have := inn_normal hn
  have hqA := q_le_derived hmax (show (inn N ⊔ D).Normal from inferInstance)
    (sup_le_sup_right (map_mono hmn) _)
  have hder : ⁅inn N ⊔ D, inn N ⊔ D⁆ ≤ inn ⁅N,N⁆ := by
    unfold inn
    rw [map_commutator]
    exact derived_join (shifts_comm d) (fun _ hx _ hy => d.elem.1 _ hy _ hx)
  rw [← hq, maxCost, hcl]
  exact hqA.trans ((Nat.log_mono_right (card_le_of_le hder)).trans
    (inner_loss hp hE.1 inferInstance hne))
structure MinCover (p : ℕ) (N : Subgroup P) : Prop where
  char : N.Characteristic
  min : ∀ T : Subgroup P, T.Characteristic → T ≤ N →
    ∀ B : Subgroup P, IsMaximum p B → B ≤ T → maxCost p B ≤ qInv p P → N ≤ T
lemma min_cover [Finite P] (hp : p.Prime) :
    ∃ N M : Subgroup P, MinCover p N ∧ IsMaximum p M ∧ M ≤ N ∧ maxCost p M = qInv p P := by
  let s : Set ℕ := {k | ∃ H B : Subgroup P, Nat.card H = k ∧ H.Characteristic ∧
    IsMaximum p B ∧ B ≤ H ∧ maxCost p B = qInv p P}
  obtain ⟨B, hb, hq⟩ := qInv_attained (P := P) hp
  have hs : s.Nonempty := ⟨_, ⊤, B, rfl, inferInstance, hb, le_top, hq⟩
  obtain ⟨N, M, hn, hc, hm, hmn, hmq⟩ := Nat.sInf_mem hs
  refine ⟨N, M, ⟨hc, ?_⟩, hm, hmn, hmq⟩
  intro T ht htn X hx hxt hxq
  have hqX : qInv p P ≤ maxCost p X := Nat.sInf_le
    (s := {c | ∃ H : Subgroup P, IsMaximum p H ∧ maxCost p H = c}) ⟨X, hx, rfl⟩
  exact (eq_of_le_of_card_ge htn (hn.le.trans (Nat.sInf_le
    (s := s) ⟨T, X, rfl, ht, hx, hxt, le_antisymm hxq hqX⟩))).ge
lemma invariant_closure {s : Set P} (h : ∀ a : MulAut P, ∀ x ∈ s, a x ∈ s) :
    (closure s).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a
  exact (closure_le _).mpr (fun x hx => subset_closure (h a x hx))
lemma min_span (c : MinCover p N) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hq : maxCost p M = qInv p P) {H : Subgroup P}
    (h : ∀ B : Subgroup P, IsMaximum p B → B ≤ N → maxCost p B = qInv p P → B ≤ H) :
    N ≤ H := by
  let s : Set P := {x | ∃ (a : MulAut P) (m : P), m ∈ M ∧ a m = x}
  have hc : (closure s).Characteristic := by
    apply invariant_closure
    rintro a _ ⟨f, m, hm', rfl⟩
    exact ⟨a * f, m, hm', rfl⟩
  have hs : closure s ≤ N := by
    apply (closure_le _).mpr
    rintro _ ⟨a, m, hm', rfl⟩
    exact characteristic_iff_le_comap.mp c.char a (hmn hm')
  have hms : M ≤ closure s := fun x hx => subset_closure
    (show x ∈ s from ⟨1, x, hx, rfl⟩)
  refine (c.min _ hc hs M hm hms hq.le).trans ((closure_le _).mpr ?_)
  rintro _ ⟨a, m, hm', rfl⟩
  apply h (M.map a.toMonoidHom) _ _ _ (show a m ∈ M.map a.toMonoidHom from ⟨m, hm', rfl⟩)
  · refine ⟨⟨?_, ?_⟩, by rw [card_map_of_injective a.injective, hm.2]⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, hm.1.1 x hx y hy]
    · rintro _ ⟨x, hx, rfl⟩
      rw [← map_pow, hm.1.2 x hx, map_one]
  · exact (map_mono hmn).trans (characteristic_iff_map_le.mp c.char a)
  · unfold maxCost at *
    rw [Subgroup.coe_map, ← map_normalClosure _ _ a.surjective, ← map_commutator,
      card_map_of_injective a.injective, hq]
lemma replace_cost [Finite P] (b : Layers p N L K) (r : Realizes p N L K M R)
    {y : P} (hy : y ∈ R) (hyp : y ^ p = 1) (B : Subgroup P) :
    maxCost p (zpowers y ⊔ (B ⊓ K)) ≤ maxCost p B := by
  have := b.kn
  have := b.ln
  let A := normalClosure (↑(B ⊓ K) : Set P)
  let E := zpowers y ⊔ L
  have he : E.Normal := by
    constructor
    intro z hz g
    have hc : E ≤ E.comap (MulAut.conj g).toMonoidHom := by
      apply sup_le
      · apply zpowers_le.mpr
        change MulAut.conj g y ∈ E
        rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv y g]
        exact E.mul_mem (mem_sup_right (L.inv_mem (r.move y hy g))) (mem_sup_left (mem_zpowers y))
      · exact fun x hx => mem_sup_right (b.ln.conj_mem x hx g)
    exact hc hz
  have hAk : A ≤ K := normalClosure_le_normal (show B ⊓ K ≤ K from inf_le_right)
  have hEc : E ≤ centralizer (K : Set P) := sup_le (zpowers_le.mpr (r.fix hy))
    (fun z hz => centralizer_le b.knle ((b.soc z).mp hz).2.1)
  have helem : IsElemAb p E := adjoin_elem
    ⟨fun _ hx _ hz => ((b.soc _).mp hz).2.1 _ (b.knle (b.lk hx)),
      fun _ hx => ((b.soc _).mp hx).2.2⟩ hyp (centralizer_le b.lk (r.fix hy))
  have hcl : normalClosure (↑(zpowers y ⊔ (B ⊓ K)) : Set P) ≤ A ⊔ E :=
    normalClosure_le_normal (show zpowers y ⊔ (B ⊓ K) ≤ A ⊔ E from
      sup_le (le_sup_left.trans le_sup_right) (le_normalClosure.trans le_sup_left))
  have hder := derived_join (le_centralizer_iff.mp (hEc.trans (centralizer_le hAk)))
    (fun _ hx _ hz => helem.1 _ hz _ hx)
  have hAB : A ≤ normalClosure (B : Set P) :=
    normalClosure_mono (show B ⊓ K ≤ B from inf_le_left)
  exact Nat.log_mono_right (card_le_of_le ((commutator_mono hcl hcl).trans
    (hder.trans (commutator_mono hAB hAB))))
lemma injective_realizers [Finite P] (hp : p.Prime) (hE : Edge p P)
    (c : MinCover p N) (b : Layers p N L K) (hk : K < N) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (r : Realizes p N L K M R) : R ⊓ K ≤ L := by
  have := c.char
  intro y hy
  have hyp := hm.1.2 y (r.le hy.1)
  refine (b.soc y).mpr ⟨hmn (r.le hy.1), ?_, hyp⟩
  suffices h : N ≤ centralizer ({y} : Set P) from
    fun x hx => mem_centralizer_singleton_iff.mp (h hx)
  apply min_span c hm hmn hq
  intro B hb hbn hbq
  have hbk : ¬ B ≤ K := fun h => hk.not_ge (c.min _ hkc hk.le B hb h hbq.le)
  have hi := (realize hp hE inferInstance b hb hbn hbk).1
  by_cases hyb : y ∈ B
  · exact fun x hx => mem_centralizer_singleton_iff.mpr (hb.1.1 x hx y hyb)
  have hc : y ∈ centralizer (↑(B ⊓ K) : Set P) := centralizer_le inf_le_right (r.fix hy.1)
  have ha := adjoin_elem (M := B ⊓ K)
    (p := p) ⟨fun _ hx _ hz => hb.1.1 _ hx.1 _ hz.1, fun _ hx => hb.1.2 _ hx.1⟩ hyp hc
  have hmax : IsMaximum p (zpowers y ⊔ (B ⊓ K)) := by
    refine ⟨ha, le_antisymm (size_le hp hE.1 ha) ?_⟩
    rw [card_join (zpowers_le.mpr hc), ← hb.2, ← card_inf_index B K, hi]
    exact Nat.mul_le_mul_left _ (prime_step hp hE.1 (fun h => hyb (h (mem_zpowers y)).1))
  exact (hk.not_ge (c.min _ hkc hk.le _ hmax (sup_le (zpowers_le.mpr hy.2) inf_le_right)
    ((replace_cost b r hy.1 hyp B).trans hbq.le))).elim
lemma inner_elem [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (c : MinCover p N) (b : Layers p N L K) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (hi : K.relIndex M = p) (r : Realizes p N L K M R) (hr : ¬ R ≤ K) :
    IsElemAb p (inn N) := by
  have := c.char
  let s : Set P := {x | x ∈ N ∧ x ^ p = 1 ∧ ∀ z ∈ N, ⁅x,z⁆ ∈ center P}
  have hc : (closure s).Characteristic := by
    apply invariant_closure
    rintro a x ⟨hx, hx', hxc⟩
    refine ⟨characteristic_iff_le_comap.mp c.char a hx, by rw [← map_pow, hx', map_one], ?_⟩
    intro z hz
    have hz' : a.symm z ∈ N := characteristic_iff_le_comap.mp c.char a.symm hz
    have he : a ⁅x,a.symm z⁆ ∈ center P :=
      characteristic_iff_le_comap.mp (show (center P).Characteristic from inferInstance) a
        (hxc _ hz')
    rwa [map_commutatorElement, MulEquiv.apply_symm_apply] at he
  have hL : L ≤ closure s := by
    intro x hx
    obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
    refine subset_closure (show x ∈ s from ⟨hxN, hxp, ?_⟩)
    intro z hz
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (hxC z hz).symm]
    exact one_mem _
  have hR : R ≤ closure s := fun x hx => subset_closure (show x ∈ s from
    ⟨hmn (r.le hx), hm.1.2 x (r.le hx), r.cent x hx⟩)
  have hjoin : R ⊔ K = M ⊔ K := by
    apply eq_of_le_of_card_ge (sup_le_sup_right r.le _)
    rw [← card_index (show K ≤ M ⊔ K from le_sup_right),
      ← card_index (show K ≤ R ⊔ K from le_sup_right), relIndex_sup_right, relIndex_sup_right, hi]
    exact Nat.mul_le_mul_left _ (prime_step hp hP hr)
  have hcl : closure s = N := by
    apply b.generate _ inferInstance hL
    have hle : closure s ⊔ K ≤ N := sup_le ((closure_le _).mpr fun _ hx => hx.1) b.knle
    apply le_antisymm hle
    apply c.min _ inferInstance hle M hm _ hq.le
    exact (show M ≤ M ⊔ K from le_sup_left).trans
      (hjoin.ge.trans (sup_le_sup_right hR _))
  have hcent : inn (closure s) ≤ centralizer (inn N : Set (MulAut P)) := by
    rw [inn, MonoidHom.map_closure]
    apply (closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact MonoidHom.mem_ker.mp (conj_kernel.ge (hx.2.2 z hz))
  rw [hcl] at hcent
  have hcomm : ∀ a ∈ inn N, ∀ f ∈ inn N, a * f = f * a :=
    fun _ ha _ hf => hcent hf _ ha
  refine ⟨hcomm, ?_⟩
  have hmap : inn N = closure ((MulAut.conj : P →* MulAut P) '' s) := by
    rw [← MonoidHom.map_closure, hcl]
  intro a ha
  rw [hmap] at ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    rw [← map_pow, hx.2.1, map_one]
  | one => exact one_pow _
  | mul x y hx hy ix iy =>
    rw [(show Commute x y from hcomm _ (hmap.ge hx) _ (hmap.ge hy)).mul_pow, ix, iy, one_mul]
  | inv x _ ix => rw [inv_pow, ix, inv_one]
lemma inner_size [Finite P] (hp : p.Prime) (hE : Edge p P)
    (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) (hs : sCard p P ≤ p) : Nat.card M ≤ Nat.card (inn N) := by
  have hstrict : ¬ inn N ≤ inn M := by
    intro h
    apply hne
    intro x hx
    refine b.lk ((b.soc x).mpr ⟨hmn hx, ?_, hm.1.2 x hx⟩)
    intro n hn
    obtain ⟨m, hm', he⟩ := h (show MulAut.conj n ∈ inn N from ⟨n, hn, rfl⟩)
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj n x = x
    rw [← he, MulAut.conj_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (hm.1.1 m hm' x hx)
  have hsize : Nat.card ↥(M ⊓ center P) ≤ sCard p P := by
    let f : ↥(M ⊓ center P) → {z : P // z ∈ center P ∧ z ^ p = 1} :=
      fun z => ⟨z, z.property.2, hm.1.2 z z.property.1⟩
    exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext
      (congrArg (fun z : {z : P // z ∈ center P ∧ z ^ p = 1} => z.val) h))
  have he := card_inf_index M (MulAut.conj : P →* MulAut P).ker
  rw [relIndex_ker, conj_kernel] at he
  rw [← he, ← card_index (show inn M ≤ inn N from map_mono hmn), Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (hsize.trans (hs.trans (prime_step hp hE.2.1 hstrict)))
lemma many_lines [Finite P] (hp : p.Prime) (hE : Edge p P)
    (c : MinCover p N) (b : Layers p N L K) (hk : K < N) (hkc : K.Characteristic)
    (hm : IsMaximum p M) (hmn : M ≤ N) (hq : maxCost p M = qInv p P)
    (hne : ¬ M ≤ K) (hi : K.relIndex M = p) (r : Realizes p N L K M R)
    (hmk : M ⊔ K ≠ N) : qInv p (MulAut P) = 0 := by
  have hint := injective_realizers hp hE c b hk hkc hm hmn hq r
  have hupper := line_bound hp hE.1 hm hm hi r
    (fun _ hx => hint ⟨hx.1, hx.2.2⟩)
  have hs := Nat.le_of_mul_le_mul_left ((r.large hmk).trans hupper) Nat.card_pos
  have hr : ¬ R ≤ K := by
    intro h
    have hrl : R ≤ L := fun _ hx => hint ⟨hx, h hx⟩
    exact (s_gt_one hp hE).not_ge (Nat.le_of_mul_le_mul_left
      ((r.large hmk).trans ((card_le_of_le hrl).trans (Nat.mul_one _).ge)) Nat.card_pos)
  exact q_zero (auto_max hp hE (inner_elem hp hE.1 c b hkc hm hmn hq hi r hr)
    hm (inner_size hp hE b hm hmn hne hs)) (inn_normal c.char)
end BG
open BG
variable {p : ℕ} {P : Type} [Group P]
theorem q_mono [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  obtain ⟨N, M, c, hm, hmn, hq⟩ := min_cover (P := P) hp
  have := c.char
  obtain ⟨L, K, b, hc⟩ := layers_exist hp hE.1 (show N.Normal from inferInstance)
  have hk := hc c.char
  by_cases he : L = N
  · have hmN := le_antisymm hmn (he.ge.trans (layer_le hp hE.1 b hm hmn))
    have hmc : M.Characteristic := hmN.symm ▸ c.char
    obtain ⟨J, hj, hjm, hi, hs⟩ := invariant_hyperplane hp hE hS hm hmc
    have ha : IsElemAb p J := ⟨fun x hx y hy => hm.1.1 x (hjm hx) y (hjm hy),
      fun x hx => hm.1.2 x (hjm hx)⟩
    have hsize := lifted_obstruction hp hE.1 ⟨hm, inferInstance⟩ inferInstance hjm hi hs
    have hd := shift_normal hmc hj hj le_rfl
    rw [q_zero (auto_max hp hE (shift_properties ha le_rfl M).elem hm hsize) hd]
    exact Nat.zero_le _
  have hlt : K < N := ⟨b.knle, fun h => he (b.generate L b.ln le_rfl
    (le_antisymm (sup_le (b.lk.trans b.knle) b.knle) (h.trans le_sup_right)))⟩
  have hne : ¬ M ≤ K := fun h => hlt.not_ge (c.min _ hk hlt.le M hm h hq.le)
  obtain ⟨hi, R, r, hmax⟩ := realize hp hE inferInstance b hm hmn hne
  by_cases hmk : M ⊔ K = N
  · exact one_line hp hE c.char b hm hmn hq hmk hlt
      (shift_properties (socle_elem b) b.lk N)
      (shift_normal c.char (socle_char b c.char) hk b.lk) hmax
  · rw [many_lines hp hE c b hlt hk hm hmn hq hne hi r hmk]
    exact Nat.zero_le _
end Proved_q_mono
section Proved_rank_mono
namespace RankLift
variable {p : ℕ} {P Q : Type} [Group P] [Group Q]
lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
lemma maximum_exists [Finite P] (hp : p.Prime) : ∃ M : Subgroup P, IsMaximum p M := by
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, by simp [IsElemAb], by simp⟩
  exact Nat.sSup_mem hs (rankSet_bddAbove hp)
lemma card_bound [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : IsPGroup p M := fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by simpa using hM.2 x x.property)⟩
  obtain ⟨k, hk⟩ := hm.exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le
    (le_csSup (rankSet_bddAbove (P := P) hp) ⟨M, hM, hk⟩)
lemma elem_map (f : P →* Q) {M : Subgroup P} (h : IsElemAb p M) :
    IsElemAb p (M.map f) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]
variable {M N K L : Subgroup P}
def shifts (M K L : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ (∀ x, a x * x⁻¹ ∈ L) ∧
    ∀ m ∈ M, Commute (MulAut.conj m) a}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], fun x => ?_,
      fun m hm => (ha.2.2 m hm).mul_right (hb.2.2 m hm)⟩
    simpa [mul_assoc] using L.mul_mem (ha.2.1 (b x)) (hb.2.1 x)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => ?_, fun x => ?_, fun m hm => (ha.2.2 m hm).inv_right⟩
    · rw [← ha.1 x hx, MulAut.inv_apply_self, ha.1 x hx]
    · simpa using L.inv_mem (ha.2.1 (a⁻¹ x))
lemma shifts_elem (hM : IsElemAb p M) (hlm : L ≤ M) (hlk : L ≤ K) :
    IsElemAb p (shifts M K L) := by
  have act (a : MulAut P) (ha : a ∈ shifts M K L) (x y : P) (hy : y * x⁻¹ ∈ L) :
      a y = (y * x⁻¹) * a x := by
    rw [← ha.1 _ (hlk hy), map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, act a ha x (b x) (hb.2.1 x),
      act b hb x (a x) (ha.2.1 x)]
    have h := hM.1 _ (hlm (hb.2.1 x)) _ (hlm (ha.2.1 x))
    simpa [mul_assoc] using congrArg (fun z => z * x) h
  · intro a ha
    apply MulEquiv.ext
    intro x
    have iter (n : ℕ) : (a ^ n) x = (a x * x⁻¹) ^ n * x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, ha.1 _ (hlk (ha.2.1 x)),
          pow_succ, mul_assoc, inv_mul_cancel_right]
    rw [iter, hM.2 _ (hlm (ha.2.1 x)), one_mul, MulAut.one_apply]
def FixesCharacters (A : Subgroup (MulAut P)) : Prop :=
  ∀ (B : Type) [CommGroup B] (f : P →* B), frattini P ≤ f.ker →
    ∀ a ∈ A, ∀ x, f (a x) = f x
lemma elem_range {G : Type} [Group G] {N : Subgroup Q} (f : M × N →* G) (hM : IsElemAb p M)
    (hN : IsElemAb p N) : IsElemAb p f.range := by
  constructor
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (Subtype.ext (hM.1 _ x.1.property _ y.1.property))
      (Subtype.ext (hN.1 _ x.2.property _ y.2.property)))
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, show x ^ p = 1 from Prod.ext
      (Subtype.ext (by simpa using hM.2 _ x.1.property))
      (Subtype.ext (by simpa using hN.2 _ x.2.property)), map_one]
lemma inner_product [Finite P] (hM : IsMaximum p M) (hlm : L ≤ M) (hlk : L ≤ K)
    (hφ : SLeFrat p P → L ≤ frattini P)
    (count : Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card (shifts M K L)) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  let D := shifts M K L
  let f := MulAut.conj.comp M.subtype
  let F : M × D →* MulAut P :=
    f.noncommCoprod D.subtype (fun m a => a.property.2.2 m m.property)
  have eq (u : F.ker) : MulAut.conj (u.val.1 : P) * u.val.2.val = 1 :=
    MonoidHom.mem_ker.mp u.property
  have mem (u : F.ker) : (u.val.1 : P) ∈ M ⊓ centralizer (K : Set P) := by
    refine ⟨u.val.1.property, mem_centralizer_iff.mpr fun x hx => ?_⟩
    have h := DFunLike.congr_fun (eq u) x
    rw [MulAut.mul_apply, u.val.2.property.1 x hx, MulAut.conj_apply, MulAut.one_apply] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hk : Nat.card F.ker ≤ Nat.card ↥(M ⊓ centralizer (K : Set P)) := by
    apply Nat.card_le_card_of_injective (fun u : F.ker =>
      (⟨u.val.1, mem u⟩ : ↥(M ⊓ centralizer (K : Set P))))
    intro u v huv
    have h : (u.val.1 : P) = (v.val.1 : P) :=
      congrArg (fun z : ↥(M ⊓ centralizer (K : Set P)) => z.val) huv
    refine Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext ?_))
    exact mul_left_cancel (show MulAut.conj (v.val.1 : P) * u.val.2.val =
      MulAut.conj (v.val.1 : P) * v.val.2.val by rw [eq v, ← h, eq u])
  refine ⟨F.range, elem_range F hM.1 (shifts_elem hM.1 hlm hlk), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := D))
    rw [← hM.2, ← Nat.card_prod, ← F.ker.index_mul_card, Subgroup.index_ker]
    exact Nat.mul_le_mul_left _ (hk.trans count)
  · intro hs B _ χ hχ a ha x
    obtain ⟨⟨m, b⟩, rfl⟩ := ha
    have hb := MonoidHom.mem_ker.mp (hχ (hφ hs (b.property.2.1 x)))
    rw [map_mul, map_inv, mul_inv_eq_one] at hb
    change χ ((m : P) * b.val x * (m : P)⁻¹) = χ x
    rw [map_mul, map_mul, map_inv, hb, mul_comm (χ m.val), mul_assoc, mul_inv_cancel, mul_one]
lemma central_hit [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] (hn : A ≠ ⊥) : A ⊓ center P ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  obtain ⟨k, hk, e⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp ha
  obtain ⟨x,hx,hnx⟩ := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    A (by rw [e]; exact dvd_pow_self p hk.ne') (a := 1) (fun _ => smul_one _)
  have hxc : (x : P) ∈ center P := by
    refine mem_center_iff.mpr fun g => ?_
    have e' : g * (x : P) * g⁻¹ = (x : P) := congrArg Subtype.val (hx (ConjAct.toConjAct g))
    exact mul_inv_eq_iff_eq_mul.mp e'
  intro h
  have hx' : (x : P) ∈ A ⊓ center P := ⟨x.property, hxc⟩
  rw [h, mem_bot] at hx'
  exact hnx (Subtype.ext hx'.symm)
lemma quotient_layer_size [Finite P] [K.Normal] (hkn : K ≤ N) :
    Nat.card N = Nat.card (N.map (QuotientGroup.mk' K)) * Nat.card K := by
  let q := QuotientGroup.mk' K
  have hi : (N.map q).index = N.index :=
    N.index_map_eq (QuotientGroup.mk'_surjective K) (by rwa [QuotientGroup.ker_mk'])
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N.index by rw [N.index_eq_card]; exact Nat.card_pos)
  change N.index * Nat.card N = N.index * (Nat.card (N.map q) * Nat.card K)
  rw [index_mul_card, ← mul_assoc, ← hi, index_mul_card, ← K.index_eq_card, index_mul_card]
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ K : Subgroup P, L ≤ K ∧ K < N ∧ K.Normal ∧ Nat.card N = p * Nat.card K := by
  have : Fact p.Prime := ⟨hp⟩
  let s := {J : Subgroup P | L ≤ J ∧ J < N ∧ J.Normal}
  obtain ⟨K, ⟨hlk, hkn, kn⟩, hmax⟩ := s.toFinite.exists_maximal ⟨L, le_rfl, hlt, inferInstance⟩
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  have hker : q.ker = K := QuotientGroup.ker_mk' _
  let A := N.map q
  have an : A.Normal := Normal.map inferInstance q hq
  have ha : A ≠ ⊥ := by
    rw [Ne, show A = N.map q from rfl, Subgroup.map_eq_bot_iff, hker]
    exact hkn.not_ge
  have hQ := hP.to_quotient K
  let C := A ⊓ center (P ⧸ K)
  have hnt : Nontrivial C := (nontrivial_iff_ne_bot _).mpr (central_hit hp hQ A ha)
  obtain ⟨n, hn, hc⟩ := (hQ.to_subgroup C).nontrivial_iff_card.mp hnt
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let Z := (zpowers z).map C.subtype
  have hzp : Nat.card Z = p := by
    rw [show Z = (zpowers z).map C.subtype from rfl, card_map_of_injective C.subtype_injective,
      Nat.card_zpowers, hz]
  have hzc : Z ≤ C := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have zn : Z.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [mem_center_iff.mp (hzc hx).2, mul_inv_cancel_right]
    exact hx
  let J := Z.comap q
  have hkj : K ≤ J := hker ▸ Z.ker_le_comap q
  have hjn : J ≤ N := (comap_mono (hzc.trans inf_le_left)).trans
    (comap_map_eq_self (show q.ker ≤ N by rw [hker]; exact hkn.le)).le
  have hj : J = N := by
    by_contra h
    have hjk : J ≤ K := hmax (show J ∈ s from ⟨hlk.trans hkj, lt_of_le_of_ne hjn h,
      inferInstance⟩) hkj
    have he : Z = ⊥ := (map_comap_eq_self_of_surjective hq Z).symm.trans
      ((Subgroup.map_eq_bot_iff J).mpr (by rw [hker]; exact hjk))
    rw [he, card_bot] at hzp
    exact hp.one_lt.ne hzp
  refine ⟨K, hlk, hkn, kn, ?_⟩
  rw [quotient_layer_size hkn.le, ← hj, show J = Z.comap q from rfl,
    show QuotientGroup.mk' K = q from rfl, map_comap_eq_self_of_surjective hq, hzp]
lemma span_of_prime_index [Finite P] (hp : p.Prime) (hmn : M ≤ N) (hkn : K ≤ N)
    (hc : Nat.card N = p * Nat.card K) (hne : ¬ M ≤ K) : M ⊔ K = N := by
  have hle := sup_le hmn hkn
  obtain ⟨b, hb⟩ := card_dvd_of_le (show K ≤ M ⊔ K from le_sup_right)
  obtain ⟨d, hd⟩ := card_dvd_of_le hle
  have hbd : p = b * d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [← mul_assoc, ← hb, ← hd, hc, Nat.mul_comm]
  rcases (Nat.dvd_prime hp).mp (show b ∣ p from ⟨d, hbd⟩) with h | h
  · have heq : K = M ⊔ K := eq_of_le_of_card_ge le_sup_right (by rw [hb, h, mul_one])
    exact (hne (heq.symm ▸ le_sup_left)).elim
  · exact eq_of_le_of_card_ge hle (by rw [hb, h, hc, Nat.mul_comm])
lemma centralizer_bound (hM : IsElemAb p M) (h : M ⊔ K = N) :
    M ⊓ centralizer (K : Set P) ≤ M ⊓ centralizer (N : Set P) := by
  refine le_inf inf_le_left (le_centralizer_iff.mpr ?_)
  rw [← h, sup_le_iff]
  refine ⟨le_centralizer_iff.mpr ?_, le_centralizer_iff.mpr inf_le_right⟩
  exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1 y hy x hx.1
lemma central_part_normal [Finite P] (hp : p.Prime) (hM : IsMaximum p M) [N.Normal]
    (hmn : M ≤ N) : (M ⊓ centralizer (N : Set P)).Normal := by
  let T := M ⊓ centralizer (N : Set P)
  let Z := normalClosure (T : Set P)
  have hzn : Z ≤ N := normalClosure_le_normal (show T ≤ N from inf_le_left.trans hmn)
  have hzc : Z ≤ centralizer (N : Set P) :=
    normalClosure_le_normal (show T ≤ centralizer (N : Set P) from inf_le_right)
  have he : IsElemAb p Z := by
    have comm (x : P) (hx : x ∈ Z) (y : P) (hy : y ∈ Z) : Commute x y :=
      mem_centralizer_iff.mp (hzc hy) x (hzn hx)
    refine ⟨comm, ?_⟩
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      exact isConj_one_right.mp (hM.1.2 a ha.1 ▸ hax.pow p)
    | one => exact one_pow _
    | mul x y hx hy ix iy => rw [(comm x hx y hy).mul_pow, ix, iy, one_mul]
    | inv x _ ix => rw [inv_pow, ix, inv_one]
  have comm : ∀ m z, Commute (M.subtype m) (Z.subtype z) :=
    fun m z => mem_centralizer_iff.mp (hzc z.property) m (hmn m.property)
  have hsup := elem_range (M.subtype.noncommCoprod Z.subtype comm) hM.1 he
  rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype] at hsup
  have hem : M = M ⊔ Z := eq_of_le_of_card_ge le_sup_left
    (hM.2.symm ▸ card_bound hp hsup)
  have hz : T = Z := le_antisymm le_normalClosure
    (le_inf (show Z ≤ M by exact hem.symm ▸ le_sup_right) hzc)
  change T.Normal
  rw [hz]
  infer_instance
structure Layer (p e : ℕ) (M N K L : Subgroup P) : Prop where
  mN : M ≤ N
  kN : K ≤ N
  lK : L ≤ K
  lM : L ≤ M
  nNorm : N.Normal
  kNorm : K.Normal
  lNorm : L.Normal
  central : L ≤ centralizer (N : Set P)
  index : Nat.card N = p * Nat.card K
  extra : e = 0 ∨ (e = 1 ∧ N = M ∧ K = L ∧ M ⊓ center P ≤ L)
def Useful (p e : ℕ) (M N K L : Subgroup P) : Prop :=
  Layer p e M N K L ∧ (SLeFrat p P → L ≤ frattini P) ∧
    Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card L * p ^ e
lemma layer_exists [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hM : IsMaximum p M) :
    ∃ (N K L : Subgroup P) (e : ℕ), Useful p e M N K L := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : M < ⊤ := lt_top_iff_ne_top.mpr fun h => hn
    ⟨⟨fun x y => hM.1.1 x (h.symm ▸ mem_top _) y (h.symm ▸ mem_top _)⟩⟩
  have hz : (M ⊓ center P).Normal := by
    simpa only [coe_top, centralizer_univ] using
      central_part_normal hp hM (N := ⊤) le_top
  have hs : SLeFrat p P → M ⊓ center P ≤ frattini P :=
    fun h x hx => h x hx.2 (hM.1.2 x hx.1)
  by_cases hc : M ≤ center P
  · have : M.Normal := inf_eq_left.mpr hc ▸ hz
    obtain ⟨K, hmk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP ht
    refine ⟨⊤, K, M, 0, ⟨le_top, hk.le, hmk, le_rfl, inferInstance, hkN, inferInstance,
      hc.trans (center_le_centralizer _), hindex, Or.inl rfl⟩, ?_, ?_⟩
    · exact fun h x hx => hs h ⟨hx, hc hx⟩
    · rw [pow_zero, mul_one]
      exact card_le_of_le inf_le_left
  by_cases hφ : SLeFrat p P → M ≤ frattini P
  · let N := normalClosure (M : Set P)
    have hmn : M ≤ N := le_normalClosure
    by_cases he : M = N
    · have : M.Normal := he.symm ▸ (inferInstance : N.Normal)
      have hlt : M ⊓ center P < M :=
        lt_of_le_of_ne inf_le_left (fun h => hc (inf_eq_left.mp h))
      obtain ⟨K, hsk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP hlt
      refine ⟨M, K, K, 1, ⟨le_rfl, hk.le, le_rfl, hk.le, inferInstance, hkN, hkN,
        ?_, hindex, Or.inr ⟨rfl, rfl, rfl, hsk⟩⟩, fun h => hk.le.trans (hφ h), ?_⟩
      · exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1.1 y hy x (hk.le hx)
      · rw [pow_one, Nat.mul_comm, ← hindex]
        exact card_le_of_le inf_le_left
    · let T := M ⊓ centralizer (N : Set P)
      have : T.Normal := central_part_normal hp hM hmn
      obtain ⟨K, htk, hk, hkN, hindex⟩ :=
        invariant_hyperplane hp hP (show T < N from lt_of_le_of_lt inf_le_left (lt_of_le_of_ne hmn he))
      have hmk : ¬ M ≤ K := fun h => hk.not_ge (normalClosure_le_normal h)
      refine ⟨N, K, T, 0, ⟨hmn, hk.le, htk, inf_le_left, inferInstance, hkN,
        inferInstance, inf_le_right, hindex, Or.inl rfl⟩, fun h => inf_le_left.trans (hφ h), ?_⟩
      rw [pow_zero, mul_one]
      exact card_le_of_le (centralizer_bound hM.1 (span_of_prime_index hp hmn hk.le hindex hmk))
  · obtain ⟨hS, hm⟩ := Classical.not_imp.mp hφ
    obtain ⟨x, hx, hxφ⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ frattini P from hm)
    have hex : ∃ K : Subgroup P, IsCoatom K ∧ x ∉ K := by
      by_contra h
      apply hxφ
      refine mem_iInf.mpr fun K => mem_iInf.mpr fun hK => ?_
      by_contra hxK
      exact h ⟨K, hK, hxK⟩
    obtain ⟨K, hk, hxk⟩ := hex
    have : K.Normal := ((Group.isNilpotent_of_finite_tfae (G := P)).out 0 2 rfl rfl).mp
      hP.isNilpotent K hk
    obtain ⟨J, hkj, hj, _, hindex⟩ := invariant_hyperplane hp hP (lt_top_iff_ne_top.mpr hk.1)
    have h : K = J := hkj.eq_or_lt.resolve_right fun h => hj.ne (hk.2 J h)
    subst J
    have hgen : M ⊔ K = ⊤ := hk.2 _ ⟨le_sup_right, fun h => hxk (h (mem_sup_left hx))⟩
    refine ⟨⊤, K, M ⊓ center P, 0, ⟨le_top, le_top, (hs hS).trans (frattini_le_coatom hk),
      inf_le_left, inferInstance, inferInstance, hz, inf_le_right.trans (center_le_centralizer _),
      hindex, Or.inl rfl⟩, hs, ?_⟩
    rw [pow_zero, mul_one]
    apply card_le_of_le
    simpa only [coe_top, centralizer_univ] using centralizer_bound hM.1 hgen
variable {W V : Type} [Group W] [Group V] {e : ℕ}
def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)
def Enhanced (ρ : W →* MulAut V) (β : W → W → ZMod p) : Prop :=
  ∃ (c : W → V) (a : W → W → V),
    (∀ x y, c (x * y) = c x * ρ x (c y)) ∧
    (¬ ∃ u : V, ∀ x, c x * u = ρ x u) ∧
    ∀ x y z, a (x * y) z * a x y = ρ x (a y z) * a x (y * z) * c x ^ (β y z).val
def Solutions (ρ : W →* MulAut V) (β : W → W → ZMod p) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) = z.1 ^ (β x y).val * z.2 (x * y)}
structure Coordinates (M K : Subgroup P) (q : P →* W) (ρ : W →* MulAut L)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  onto : Function.Surjective q
  trivial : M ≤ q.ker
  zero : ∀ x ∈ K, q x = 1 ∧ coord x = 0
  unit : ∃ x, q x = 1 ∧ coord x = 1
  action : ∀ x (l : L), (ρ (q x) l : P) = x * l * x⁻¹
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)
lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs
lemma prime_layer [Finite P] [N.Normal] [K.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hkn : K ≤ N) (hi : Nat.card N = p * Nat.card K) :
    ∃ f : N →* Multiplicative (ZMod p), Function.Surjective f ∧
      (∀ x : N, f x = 1 ↔ x.val ∈ K) ∧ ∀ g : P, ∀ x : N, f (MulAut.conjNormal g x) = f x := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' K
  let A := N.map q
  have ha : Nat.card A = p := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
    ((quotient_layer_size hkn).symm.trans hi)
  have an : A.Normal := Normal.map inferInstance q (QuotientGroup.mk'_surjective K)
  have hc := central_hit hp (hP.to_quotient K) A (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ K) := by
    have hd : Nat.card ↥(A ⊓ center (P ⧸ K)) ∣ p := ha ▸ card_dvd_of_le inf_le_left
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left
      ((one_lt_card_iff_ne_bot _).mpr hc).ne'
    exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [ha, he]))
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (q.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  refine ⟨E.toMonoidHom.comp f, E.surjective.comp ?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x
    change E (f x) = 1 ↔ _
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff _
  · intro g x
    apply congrArg E
    apply Subtype.ext
    change q (g * x.val * g⁻¹) = q x.val
    have hx : q x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]
lemma extra_coordinates [Fact p.Prime] [M.Normal] [L.Normal] (hM : IsElemAb p M)
    (hlm : L ≤ M) (hz : M ⊓ center P ≤ L)
    {q : P →* W} (hq : q.ker = M) {ρ : W →* MulAut L}
    {β : W → W → ZMod p} {coord : P → ZMod p} (hc : Coordinates M L q ρ β coord)
    (hβ : ScalarClass β) (hzero : ∀ m ∈ M, coord m = 0 → m ∈ L)
    (t : W → P) (ht : ∀ x, q (t x) = x) (ht0 : ∀ x, coord (t x) = 0) :
    Enhanced ρ β := by
  let : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun x y => Subtype.ext (hM.1 _ x.property _ y.property) }
  let i : L →* M := Subgroup.inclusion hlm
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun x : M => x.val) h)
  have mem (x : P) : q x = 1 ↔ x ∈ M := by rw [← MonoidHom.mem_ker, hq]
  have qm (m : M) := (mem m).mpr m.property
  have left (m : M) (x : P) : coord (m * x) = coord m + coord x := by
    rw [hc.factor, qm, (hβ.1 _).1, add_zero]
  have right (m : M) (x : P) : coord (x * m) = coord x + coord m := by
    rw [hc.factor, qm, (hβ.1 _).2, add_zero]
  let T (x : W) : MulAut M := MulAut.conjNormal (t x)
  have act (x : W) (m : M) (g : P) (hg : q g = x) :
      (T x m : P) = g * m * g⁻¹ := by
    have hn : (t x)⁻¹ * g ∈ M := (mem _).mp (by rw [map_mul, map_inv, ht, hg, inv_mul_cancel])
    have he := congrArg (fun y => t x * y * g⁻¹) (hM.1 _ hn m m.property)
    change t x * (m : P) * (t x)⁻¹ = _
    simpa [mul_assoc] using he.symm
  have acti (x : W) (l : L) : i (ρ x l) = T x (i l) := by
    apply Subtype.ext
    change (ρ x l : P) = t x * (l : P) * (t x)⁻¹
    exact (congrArg (fun u => (ρ u l : P)) (ht x).symm).trans (hc.action _ _)
  have prod (x y : W) (m : M) : T (x * y) m = T x (T y m) := by
    apply Subtype.ext
    rw [act _ _ (t x * t y) (by rw [map_mul, ht, ht])]
    simp only [T, MulAut.conjNormal_apply, mul_inv_rev, mul_assoc]
  have inv (x : W) (m : M) : coord (T x m) = coord m := by
    have h := left (T x m) (t x)
    rw [show (T x m : P) * t x = t x * m from inv_mul_cancel_right _ _, right, ht0,
      zero_add, add_zero] at h
    exact h.symm
  obtain ⟨w, hw, hw'⟩ := hc.unit
  let v : M := ⟨w, (mem _).mp hw⟩
  have hv : coord v = 1 := hw'
  have hvp : v ^ p = 1 := Subtype.ext (by simpa using hM.2 v v.property)
  have hpv (n : ℕ) : coord ((v ^ n : M) : P) = (n : ZMod p) := by
    induction n with
    | zero => rw [pow_zero, coe_one, (hc.zero _ L.one_mem).2, Nat.cast_zero]
    | succ n ih => rw [pow_succ, coe_mul, left, ih, hv, Nat.cast_succ]
  have diff (m n : M) (he : coord m = coord n) : ∃ l : L, i l * n = m := by
    have h : coord ((m / n : M) : P) = 0 := by
      apply add_right_cancel (b := coord n)
      rw [← left, ← coe_mul, div_mul_cancel, zero_add, he]
    exact ⟨⟨m / n, hzero _ (m / n).property h⟩, div_mul_cancel m n⟩
  choose c hc' using fun x => diff (T x v) v (inv x v)
  let α (x y : W) : M := ⟨t x * t y * (t (x * y))⁻¹,
    (mem _).mp (by rw [map_mul, map_mul, map_inv, ht, ht, ht, mul_inv_cancel])⟩
  have hα (x y : W) : coord (α x y) = β x y := by
    have h := left (α x y) (t (x * y))
    rw [show (α x y : P) * t (x * y) = t x * t y from inv_mul_cancel_right _ _,
      hc.factor, ht, ht, ht0, ht0, ht0, zero_add, zero_add, add_zero] at h
    exact h.symm
  choose a ha using fun x y => diff (α x y) (v ^ (β x y).val)
    (by rw [hpv, ZMod.natCast_zmod_val, hα])
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro x y
    apply hi
    apply mul_right_cancel (b := v)
    rw [hc', prod, ← hc' y, map_mul, ← hc' x, map_mul, acti]
    simp only [mul_comm, mul_left_comm]
  · rintro ⟨u, hu⟩
    have hz' : ((v / i u : M) : P) ∈ center P := by
      refine mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp ?_
      rw [← act (q g) _ g rfl]
      apply congrArg Subtype.val
      rw [map_div, ← acti, ← hu, map_mul, ← hc', mul_div_mul_left_eq_div]
    have h0 := (hc.zero _ (hz ⟨(v / i u).property, hz'⟩)).2
    have h := left (v / i u) (i u)
    rw [← coe_mul, div_mul_cancel, hv, h0, zero_add,
      show coord (i u) = 0 from (hc.zero _ u.property).2] at h
    exact one_ne_zero h
  · intro x y z
    have eq : α x y * α (x * y) z = T x (α y z) * α x (y * z) := by
      apply Subtype.ext
      simp only [coe_mul, T, MulAut.conjNormal_apply, α]
      group
    apply hi
    apply mul_right_cancel (b := v ^ (β x y + β (x * y) z).val)
    rw [map_mul, map_mul, map_mul, acti, map_pow]
    calc
      _ = α x y * α (x * y) z := by
        rw [scalar_add hvp, ← ha x y, ← ha (x * y) z]
        ac_rfl
      _ = _ := by
        rw [eq, ← ha y z, ← ha x (y * z), map_mul, map_pow, ← hc', mul_pow,
          hβ.2, scalar_add hvp]
        simp only [mul_assoc, mul_comm, mul_left_comm]
lemma extension_coordinates [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsElemAb p M) (d : Layer p e M N K L) :
    letI := d.nNorm
    ∃ (ρ : (P ⧸ N) →* MulAut L) (β : (P ⧸ N) → (P ⧸ N) → ZMod p) (coord : P → ZMod p),
      Coordinates M K (QuotientGroup.mk' N) ρ β coord ∧ ScalarClass β ∧
        (e = 1 → Enhanced ρ β) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := d.nNorm
  have := d.kNorm
  have := d.lNorm
  let q := QuotientGroup.mk' N
  have hq : q.ker = N := QuotientGroup.ker_mk' _
  have hmem (x : P) : q x = 1 ↔ x ∈ N := by rw [← MonoidHom.mem_ker, hq]
  have hact : N ≤ (MulAut.conjNormal : P →* MulAut L).ker := by
    intro n hn
    refine MonoidHom.mem_ker.mpr (MulEquiv.ext fun l => Subtype.ext ?_)
    change n * (l : P) * n⁻¹ = (l : P)
    rw [mem_centralizer_iff.mp (d.central l.property) n hn, mul_inv_cancel_right]
  let ρ := QuotientGroup.lift N MulAut.conjNormal hact
  obtain ⟨f, hf, hfk, hfinv⟩ := prime_layer hp hP d.kN d.index
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose s hs using sur
  let t : P ⧸ N → P := fun x => if x = 1 then 1 else s x
  have ht (x) : q (t x) = x := by
    unfold t
    split
    · rename_i h; rw [map_one, h]
    · exact hs x
  have ht1 : t 1 = 1 := if_pos rfl
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (hmem _).mp (by rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x : P) := (f (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (f x).toAdd := by
    have h : n x = x := Subtype.ext (by
      change x.val * (t (q x.val))⁻¹ = x.val
      rw [(hmem _).mpr x.property, ht1, inv_one, mul_one])
    simp only [coord, h]
  have ht0 (x) : coord (t x) = 0 := by
    have h : n (t x) = 1 := Subtype.ext (by
      change t x * (t (q (t x)))⁻¹ = 1
      rw [ht, mul_inv_cancel])
    simp [coord, h]
  have fac (x y : P) : coord (x * y) = coord x + coord y + β (q x) (q y) := by
    have hn : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, hn, map_mul, hfinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have co : Coordinates M K q ρ β coord := by
    refine ⟨QuotientGroup.mk'_surjective N, by rw [hq]; exact d.mN, ?_, ?_, fun _ _ => rfl, fac⟩
    · intro x hx
      exact ⟨(hmem _).mpr (d.kN hx), (hcoord ⟨x, d.kN hx⟩).trans
        (toAdd_eq_zero.mpr ((hfk _).mpr hx))⟩
    · obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
      exact ⟨x, (hmem _).mpr x.property, (hcoord x).trans (by rw [hx]; rfl)⟩
  refine ⟨ρ, β, coord, co, sc, ?_⟩
  intro he
  obtain ⟨_, rfl, rfl, hz⟩ := d.extra.resolve_left (by omega)
  refine extra_coordinates hM d.lM hz hq co sc ?_ t ht ht0
  intro m hm hm0
  exact (hfk ⟨m, hm⟩).mp (toAdd_eq_zero.mp ((hcoord ⟨m, hm⟩).symm.trans hm0))
lemma cocycle_shift (hlk : L ≤ K) (c : P → L) (hK : ∀ x ∈ K, c x = 1)
    (hM : ∀ m ∈ M, (c m : P) ∈ center P)
    (h : ∀ x y, (c (x * y) : P) = (c x : P) * (x * (c y : P) * x⁻¹)) :
    ∃ a : shifts M K L, ∀ x, a.val x = (c x : P) * x := by
  have fix (l : L) (x : P) : (c ((l : P) * x) : P) * ((l : P) * x) = l * ((c x : P) * x) := by
    rw [h, hK _ (hlk l.property), Subgroup.coe_one, one_mul]
    group
  let a : MulAut P :=
    { toFun := fun x => (c x : P) * x
      invFun := fun x => (c x : P)⁻¹ * x
      left_inv := by
        intro x
        have hc : (c ((c x : P) * x) : P) = (c x : P) * c x * (c x : P)⁻¹ := by
          rw [h, hK _ (hlk (c x).property), Subgroup.coe_one, one_mul]
        dsimp only
        rw [hc]
        group
      right_inv := by
        intro x
        simpa using fix (c x)⁻¹ x
      map_mul' := by
        intro x y
        rw [h]
        group }
  refine ⟨⟨a, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    change (c x : P) * x = x
    rw [hK x hx, Subgroup.coe_one, one_mul]
  · intro x
    change (c x : P) * x * x⁻¹ ∈ L
    rw [mul_inv_cancel_right]
    exact (c x).property
  · intro m hm
    change MulAut.conj m * a = a * MulAut.conj m
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, show a m = (c m : P) * m from rfl, mul_inv_rev, ← mul_assoc _ m⁻¹,
      mul_assoc (c m : P) m, mul_assoc (c m : P) (m * a x),
      ← mem_center_iff.mp (hM m hm) _, mul_inv_cancel_right]
lemma solutions_bound [Finite P] [Finite W] (hp : p.Prime) (hM : IsElemAb p M)
    (hlm : L ≤ M) (hlk : L ≤ K) {q : P →* W} {ρ : W →* MulAut L}
    {β : W → W → ZMod p} {coord : P → ZMod p} (hc : Coordinates M K q ρ β coord) :
    Nat.card (Solutions ρ β) ≤ Nat.card (shifts M K L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let c (z : Solutions ρ β) (x : P) := z.val.1 ^ (coord x).val * z.val.2 (q x)
  have build (z : Solutions ρ β) : ∃ a : shifts M K L, ∀ x, a.val x = (c z x : P) * x := by
    apply cocycle_shift hlk
    · intro x hx
      obtain ⟨hq, hcoord⟩ := hc.zero x hx
      simp [c, hq, hcoord, z.property.2.1]
    · intro m hm
      have hs : (z.val.1 : P) ∈ center P := by
        refine mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp ?_
        rw [← hc.action, z.property.1]
      simp only [c, MonoidHom.mem_ker.mp (hc.trivial hm), z.property.2.1, mul_one,
        Subgroup.coe_pow]
      exact (center P).pow_mem hs _
    · intro x y
      rw [← hc.action, ← Subgroup.coe_mul]
      apply congrArg Subtype.val
      have hs : z.val.1 ^ p = 1 := Subtype.ext (by simpa using hM.2 _ (hlm z.val.1.property))
      have comm (u v : L) : u * v = v * u :=
        Subtype.ext (hM.1 _ (hlm u.property) _ (hlm v.property))
      dsimp only [c]
      rw [hc.factor, scalar_add hs, scalar_add hs, map_mul q, map_mul (ρ (q x)),
        map_pow, z.property.1, mul_assoc, ← z.property.2.2]
      exact (show Commute (z.val.1 ^ (coord y).val) (z.val.2 (q x)) from
        comm _ _).mul_mul_mul_comm _ _
  choose a ha using build
  apply Nat.card_le_card_of_injective a
  intro z z' he
  have heq (x : P) : c z x = c z' x := by
    exact Subtype.ext (mul_right_cancel ((ha z x).symm.trans (by rw [he, ha])))
  obtain ⟨x, hx, hcoord⟩ := hc.unit
  have hs : z.val.1 = z'.val.1 := by
    simpa [c, hcoord, hx, z.property.2.1, z'.property.2.1, ZMod.val_one'' hp.ne_one] using heq x
  refine Subtype.ext (Prod.ext hs (funext fun w => ?_))
  obtain ⟨y, rfl⟩ := hc.onto w
  simpa [c, hs] using heq y
abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}
noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)
noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))
structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0
structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  constB : ∀ c, ∃ v, conv B v = fun _ => c
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Orbit
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
omit [Fintype W] in
lemma orbit_detection (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u))
    (S : Submodule (ZMod p) U) (stable : ∀ x u, u ∈ S → T x u ∈ S)
    (detect : ∀ u ∈ S, (∀ x, T x u = u) → u = 0) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  let _ : MulAction W S := {
    smul := fun x u => ⟨T x u, stable x _ u.property⟩
    one_smul := fun u => Subtype.ext (unit u)
    mul_smul := fun x y u => Subtype.ext (prod x y u) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S hd (a := 0) (fun x => Subtype.ext (map_zero (T x)))
  exact hne (Subtype.ext (detect v v.property (fun x => congrArg Subtype.val (hv x))).symm)
omit [Fintype W] in
lemma orbit_embedding (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Function.Injective E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => map_zero _
    add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [map_smul, hu x] }
  let r := Module.finrank (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := DFunLike.congr_fun hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := LinearMap.pi (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := congrArg π (prod t x u).symm
  refine ⟨r, E, LinearMap.ker_eq_bot.mp ?_, eq, ?_⟩
  · apply orbit_detection hW T unit prod
    · intro x u hu
      refine LinearMap.mem_ker.mpr (funext fun t => ?_)
      rw [eq, LinearMap.mem_ker.mp hu, Pi.zero_apply, Pi.zero_apply]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := congrFun (LinearMap.mem_ker.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact congrArg Subtype.val (b.injective (h'.trans (map_zero b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, funext fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]
noncomputable def translate (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma orbit_cokernel (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → translate p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (translate p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let T (x : W) := S.mapQ S (translate p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r 1 u = u from funext fun t => by
      change u (t * 1) = u t; rw [mul_one])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r (x * y) u =
      translate p r x (translate p r y u) from funext fun t => congrArg u (mul_assoc t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := orbit_embedding hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [LinearMap.comp_apply, ← map_zero E, hi.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩
lemma as_coeff (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (translate p r x u) t = E u (t * x)) :
    ∃ D : Coeff W p r h, ∀ u, conv D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (LinearMap.proj 1).comp E
  refine ⟨fun a => f.comp (LinearMap.single (ZMod p) (fun _ : W => Col p r) a),
    fun u => funext fun t => ?_⟩
  change (∑ a, f (Pi.single a ((translate p r t u) a))) = E u t
  rw [← map_sum, LinearMap.sum_single_apply]
  exact (he t u 1).trans (congrArg (E u) (one_mul _))
lemma additive_resolution (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ c, ∃ v, conv B v = fun _ => c) ∧
      (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, hgc⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro c
    obtain ⟨v, hv⟩ := hgc c
    exact ⟨v, (hb v).trans hv⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl
end Orbit
lemma regular_resolution [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) (fun v => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, he]; rfl)
  let T (x : W) := MonoidHom.toAdditive (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change Additive.ofMul (ρ 1 u.toMul) = u
    rw [map_one]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change Additive.ofMul (ρ (x * y) u.toMul) = _
    rw [map_mul]; rfl
  obtain ⟨r, h, j, D, B, I, pair, cb, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, cb, eb, ?_,
    hi.comp Additive.ofMul.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => congrFun (map_add I (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x u t => heq x (Additive.ofMul u) t
section Variation
open LinearMap Module
lemma linear_cost {k X Y Z : Type} [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup Z] [Module k Z]
    (d d' : X →ₗ[k] Y) (b b' : Y →ₗ[k] Z) (hz : ∀ x, b (d x) = 0)
    (hinj : Function.Injective (fun x => b' (d x) + b (d' x))) :
    finrank k X ≤ finrank k Y ∧ (finrank k X = finrank k Y →
      ∀ y, b y = 0 → b' y ∈ LinearMap.range b → y = 0) := by
  have hle : LinearMap.range d ≤ ker b := by
    rintro _ ⟨x, rfl⟩
    exact hz x
  let f := b.rangeRestrict.comp (d'.comp (ker d).subtype)
  have hf : Function.Injective f := by
    intro x y he
    refine Subtype.ext (hinj ?_)
    dsimp only
    rw [mem_ker.mp x.property, mem_ker.mp y.property]
    exact congrArg (b' 0 + ·) (congrArg Subtype.val he)
  have h₁ := Submodule.finrank_mono hle
  have h₂ := LinearMap.finrank_le_finrank_of_injective hf
  have hd := d.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  refine ⟨by omega, fun eq y hy hy' => ?_⟩
  have hr := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  obtain ⟨x, rfl⟩ := (show y ∈ LinearMap.range d by rw [hr]; exact hy)
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hf
  obtain ⟨u, hu⟩ := hs ⟨b' (d x) + b (d' x), (LinearMap.range b).add_mem hy' ⟨_, rfl⟩⟩
  have hx : x = u := hinj (by
    dsimp only
    rw [mem_ker.mp u.property, map_zero, zero_add]
    exact (congrArg Subtype.val hu).symm)
  rw [hx, mem_ker.mp u.property]
noncomputable def convolution (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by ext1 t; simp [conv, Finset.sum_add_distrib]
  map_smul' c u := by ext1 t; simp [conv, Finset.smul_sum]
noncomputable def variation (β : W → W → ZMod p) (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun u t := ∑ a, β a t • D a (u (a * t))
  map_add' u v := by ext1 t; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext1 t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
noncomputable def carry (β : W → W → ZMod p) (x : W) (u : W → Col p r) (t : W) :=
  β t x • u (t * x)
lemma vary_translate (hβ : ScalarClass β) (D : Coeff W p r h) (x : W) (u : W → Col p r) :
    variation β D (translate p r x u) =
      translate p h x (variation β D u) + carry β x (convolution D u) -
        convolution D (carry β x u) := by
  funext t
  simp only [variation, translate, convolution, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, Pi.add_apply, conv, carry, map_smul, Finset.smul_sum, mul_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← add_smul, ← sub_smul, add_comm, ← hβ.2, add_sub_cancel_right]
lemma conv_translate (D : Coeff W p r h) (x : W) (u : W → Col p r) :
    convolution D (translate p r x u) = translate p h x (convolution D u) := by
  funext t
  change conv D (fun a => u (a * x)) t = conv D u (t * x)
  simp only [conv, mul_assoc]
noncomputable def tangent (β : W → W → ZMod p) (D : Coeff W p r h) (B : Coeff W p h j) :=
  (variation β B).comp (convolution D) + (convolution B).comp (variation β D)
lemma tangent_translate (hβ : ScalarClass β) (hc : ComplexPair D B) (x : W)
    (u : W → Col p r) :
    tangent β D B (translate p r x u) = translate p j x (tangent β D B u) := by
  have hz (v) : convolution B (convolution D v) = 0 := hc.zero v
  have h0 : carry β x (0 : W → Col p j) = 0 := by ext1; simp [carry]
  simp only [tangent, LinearMap.add_apply, comp_apply, conv_translate, vary_translate hβ,
    map_add, map_sub, hz, h0]
  abel
lemma tangent_const (hβ : ScalarClass β) (s : Col p r) :
    tangent β D B (fun _ => s) 1 = obstruction β D B s := by
  simp only [tangent, LinearMap.add_apply, comp_apply, Pi.add_apply, variation, convolution,
    LinearMap.coe_mk, AddHom.coe_mk, conv, mul_one, fun a => (hβ.1 a).2,
    zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul, obstruction,
    LinearMap.sum_apply, LinearMap.smul_apply]
lemma obstruction_section [Fact p.Prime] (O : Col p r →ₗ[ZMod p] Col p j) :
    ∃ J : Col p (finrank (ZMod p) (LinearMap.range O)) →ₗ[ZMod p] Col p r,
      Function.Injective (O.comp J) := by
  obtain ⟨i, hi⟩ := O.rangeRestrict.exists_rightInverse_of_surjective O.range_rangeRestrict
  let e := (Module.finBasis (ZMod p) (LinearMap.range O)).equivFun.symm
  refine ⟨i.comp e.toLinearMap, fun x y h => e.injective ?_⟩
  have eq (a : LinearMap.range O) : O (i a) = a := congrArg Subtype.val (DFunLike.congr_fun hi a)
  apply Subtype.ext
  rw [← eq, ← eq (e y)]
  exact h
lemma first_order_bound (hp : p.Prime) (hW : IsPGroup p W) (hβ : ScalarClass β)
    (hc : ComplexPair D B) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h → ∀ b, conv B b = 0 →
      variation β B b ∈ LinearMap.range (convolution B) → b = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := obsRank β D B
  obtain ⟨J, hJ⟩ := obstruction_section (obstruction β D B)
  let I : (W → Col p q) →ₗ[ZMod p] (W → Col p r) :=
    LinearMap.pi (fun t => J.comp (LinearMap.proj t))
  let A := (tangent β D B).comp I
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply orbit_detection hW (translate p q)
    · exact fun u => funext fun t => congrArg u (mul_one t)
    · exact fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm
    · intro x u hu
      have eq : A (translate p q x u) = translate p j x (A u) :=
        tangent_translate hβ hc x (I u)
      exact mem_ker.mpr (eq.trans (by rw [mem_ker.mp hu, map_zero]))
    · intro u hu hfix
      have hconst : u = fun _ => u 1 := by
        funext x
        have h : u (1 * x) = u 1 := congrFun (hfix x) 1
        rwa [one_mul] at h
      have hz : A (fun _ => u 1) 1 = 0 := congrFun (hconst ▸ mem_ker.mp hu) 1
      have hzero : u 1 = 0 := hJ ((tangent_const (D := D) (B := B) hβ (J (u 1))).symm.trans
        (hz.trans (map_zero _).symm))
      exact hconst.trans (by rw [hzero]; rfl)
  have out := linear_cost ((convolution D).comp I) ((variation β D).comp I)
    (convolution B) (variation β B) (fun x => hc.zero (I x)) hinj
  have dim (n : ℕ) : finrank (ZMod p) (W → Col p n) = Fintype.card W * n := by
    rw [Module.finrank_pi_fintype]
    simp [Col]
  rw [dim, dim] at out
  refine ⟨Nat.le_of_mul_le_mul_left out.1 Fintype.card_pos, ?_⟩
  intro he
  exact out.2 (congrArg (Fintype.card W * ·) he)
end Variation
def Boundary (β : W → W → ZMod p) (s : Col p r) (f : W → W → Col p r) : Prop :=
  ∀ x y t, f x t + f y (t * x) - f (x * y) t = β x y • s
lemma variation_boundary (hc : ∀ c, ∃ v, conv B v = fun _ => c)
    {s : Col p h} {f : W → W → Col p h}
    (hf : Boundary β s f) (hB : ∀ x, conv B (f x) = 0) :
    variation β B (fun _ => s) ∈ LinearMap.range (convolution B) := by
  let u (x : W) := f x 1
  obtain ⟨v, hv⟩ := hc (conv B u 1)
  refine ⟨v - u, ?_⟩
  rw [map_sub, show convolution B v = _ from hv]
  funext t
  have eq (a : W) : β a t • B a s = B a (u a) + B a (f t a) - B a (u (a * t)) := by
    have hh := hf a t 1
    rw [one_mul] at hh
    simp only [← map_smul, ← hh, map_sub, map_add, u]
  have hz := congrFun (hB t) 1
  simp only [conv, mul_one, Pi.zero_apply] at hz
  change conv B u 1 - conv B u t = ∑ a, β a t • B a s
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, add_zero, conv, mul_one]
variable {ι : V → W → Col p r}
lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
lemma conv_equation (D : Coeff W p r h) (f g l v : W → Col p r) (x t : W)
    (he : ∀ a, f a + g (a * x) - l a = v a) :
    conv D f t + conv D g (t * x) - conv D l t = conv D v t := by
  simp only [conv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← map_add,
    ← map_sub, ← mul_assoc, he]
lemma enhanced_witness [NeZero p] (R : Resolution ρ D B ι) (he : Enhanced ρ β) :
    ∃ (b : Col p h) (f : W → W → Col p r), b ≠ 0 ∧ Boundary β b (fun x => conv D (f x)) := by
  obtain ⟨c, a, hc, hnon, ha⟩ := he
  let u (x : W) := ι (c x) 1
  have hu (t x : W) : u (t * x) = u t + ι (c x) t := by
    dsimp only [u]
    rw [hc, R.mul, R.equivariant, one_mul]
  have hconst (t : W) : conv D u t = conv D u 1 := by
    have hzero := R.vanish (c t) 1
    simp only [conv, mul_one] at hzero
    simp only [conv, mul_one, hu, map_add, Finset.sum_add_distrib, hzero, add_zero]
  let f (x t : W) := ι (a t x) 1
  refine ⟨conv D u 1, f, ?_, ?_⟩
  · intro hb
    obtain ⟨l, hl⟩ := (R.exactD u).mp (funext fun t => (hconst t).trans hb)
    refine hnon ⟨l, fun x => R.inj (funext fun t => ?_)⟩
    rw [R.mul, R.equivariant, hl, hu, add_comm]
  · intro x y t
    let v (z : W) := ι (a x y) z + β x y • u z
    have eq (z : W) : f x z + f y (z * x) - f (x * y) z = v z := by
      have hh := congrArg (fun l => ι l 1) (ha z x y)
      rw [R.mul, R.mul, R.mul, R.equivariant, one_mul, R.power] at hh
      dsimp only [f, v, u]
      rw [add_comm, hh]
      abel
    rw [conv_equation D _ _ _ v x t eq, ← hconst t]
    have hz := R.vanish (a x y) t
    simp only [conv] at hz
    simp only [conv, v, map_add, map_smul, Finset.sum_add_distrib, hz, zero_add,
      Finset.smul_sum]
lemma obstruction_bound (hp : p.Prime) (hW : IsPGroup p W)
    (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    obsRank β D B + e ≤ h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hle, hrev⟩ := first_order_bound hp hW hβ R.toComplexPair
  rcases he with rfl | rfl
  · exact hle
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨b, f, hb, hf⟩ := enhanced_witness R (hplus rfl)
    have hz := hrev heq (fun _ => b) (funext fun _ => R.augB b)
      (variation_boundary R.constB hf (fun x => R.zero (f x)))
    exact hb (congrFun hz 1)
noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s
lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]
lemma lift_potential (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : LinearMap.ker (obstruction β D B)) (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s.val t + b := by
  let v := potential β D s.val
  have h1 : conv B v 1 = 0 := by
    have hz := LinearMap.mem_ker.mp s.property
    simpa only [conv, v, potential, mul_one, map_sum, map_smul, obstruction,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply] using hz
  have hv (x : W) : conv B v x = 0 := by
    have hz := congrFun (R.zero (fun z => β z x • s.val)) 1
    change (∑ a, B a (conv D (fun z => β z x • s.val) (a * 1))) = 0 at hz
    simp only [mul_one, potential_diff R.toComplexPair hβ, map_sub, Finset.sum_sub_distrib] at hz
    simp only [conv, mul_one] at h1
    exact (sub_eq_zero.mp hz).trans h1
  have h : conv B (fun t => v t + b) = 0 := by
    funext t
    simpa only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, Pi.zero_apply] using hv t
  obtain ⟨u, hu⟩ := R.exactB _ h
  exact ⟨u, congrFun hu⟩
lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + b) :
    ∃ z : Solutions ρ β, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t - (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_sub, Finset.sum_sub_distrib, mul_assoc]
      _ = 0 := by rw [potential_diff R.toComplexPair hβ, hu, hu, add_sub_add_right_eq_sub,
        sub_self]
  choose g hg using fun x => (R.exactD _).mp (hker x)
  have hsol : Boundary β s f := by
    intro x y t
    have h : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    calc
      _ = β t x • s + β (t * x) y • s - β t (x * y) • s := by
        dsimp only [f]
        rw [mul_assoc]
        abel
      _ = _ := by rw [h, add_sub_cancel_right]
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.equivariant, R.power, hl, hg, hg, hg]
    exact sub_eq_iff_eq_add.mp (hsol x y t)
lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Solutions ρ β) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  choose w hw using lift_potential R hβ
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t = potential β D x.1.val t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X => solution_of_lift R hβ x.1.val x.2.1 (u x) (hu x)
  let F (x : X) : Solutions ρ β × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have : Finite (Solutions ρ β) := by unfold Solutions; infer_instance
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard
lemma solutions_lower [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (hexp : ∀ u : V, u ^ p = 1)
    (hβ : ScalarClass β) (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    Nat.card V * p ^ e ≤ Nat.card (Solutions ρ β) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, h, j, D, B, ι, R⟩ := regular_resolution hp hW hc hexp ρ
  have hr := obstruction_bound hp hW R hβ he hplus
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  have hle := lift_count R hβ
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos r)
  refine le_trans ?_ hle
  rw [mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.mul_comm _ (Nat.card V)]
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hp.one_lt.le (by omega))
end Regular
lemma rank_mono_strong [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  obtain ⟨M, hM⟩ := maximum_exists (P := P) hp
  obtain ⟨N, K, L, e, d, hφ, hc⟩ := layer_exists hp hP hn hM
  have := d.nNorm
  let _ := Fintype.ofFinite (P ⧸ N)
  obtain ⟨ρ, β, coord, hm, hβ, hplus⟩ := extension_coordinates hp hP hM.1 d
  have he : e = 0 ∨ e = 1 := d.extra.imp_right And.left
  have comm (x y : L) : x * y = y * x :=
    Subtype.ext (hM.1.1 _ (d.lM x.property) _ (d.lM y.property))
  have exp (x : L) : x ^ p = 1 := Subtype.ext (by simpa using hM.1.2 _ (d.lM x.property))
  exact inner_product hM d.lM d.lK hφ (hc.trans
    ((solutions_lower hp (hP.to_quotient N) comm exp hβ he hplus).trans
      (solutions_bound hp hM.1 d.lM d.lK hm)))
end RankLift
variable {p : ℕ} {P : Type} [Group P]
theorem rank_mono [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) : eaRank p P ≤ eaRank p (MulAut P) := by
  obtain ⟨A, ha, hcard, _⟩ := RankLift.rank_mono_strong hp hP hn
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp (hcard.trans (RankLift.card_bound hp ha))
end Proved_rank_mono
section Proved_uniq_above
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
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z
variable {M B : Subgroup P}
variable {L J : Subgroup P}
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
end Proved_uniq_above
section Proved_normal_max_unique
namespace Unique30
open scoped commutatorElement
variable {p : ℕ} {P : Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
variable {N L K M B R J : Subgroup P}
abbrev inn (H : Subgroup P) := H.map (MulAut.conj : P →* MulAut P)
structure Shifts (p : ℕ) (N L K : Subgroup P) (D : Subgroup (MulAut P)) : Prop where
  elem : IsElemAb p D
  move : ∀ a ∈ D, ∀ g : P, a g * g⁻¹ ∈ L
  central : ∀ a ∈ D, ∀ n ∈ N, a n * n⁻¹ ∈ center P
  fixK : ∀ a ∈ D, ∀ k ∈ K, a k = k
lemma displacement_mul (a b : MulAut P) (x : P) (hf : a (b x * x⁻¹) = b x * x⁻¹) :
    (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) := by
  rw [map_mul, map_inv] at hf
  rw [MulAut.mul_apply, ← hf, mul_assoc, inv_mul_cancel_left]
def shiftGroup (N L K : Subgroup P) (lk : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ g : P, a g * g⁻¹ ∈ L) ∧
    (∀ n ∈ N, a n * n⁻¹ ∈ center P) ∧ ∀ k ∈ K, a k = k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have he (x : P) := displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
    exact ⟨fun g => (he g).symm ▸ L.mul_mem (hb.1 g) (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).mul_mem (hb.2.1 n hn) (ha.2.1 n hn),
      fun k hk => by rw [MulAut.mul_apply, hb.2.2 k hk, ha.2.2 k hk]⟩
  inv_mem' := by
    intro a ha
    have he (x : P) : a⁻¹ x * x⁻¹ = (a x * x⁻¹)⁻¹ := by
      apply a.injective
      rw [map_mul, MulAut.apply_inv_self, map_inv, map_inv, ha.2.2 _ (lk (ha.1 x)),
        mul_inv_rev, inv_inv]
    refine ⟨fun g => (he g).symm ▸ L.inv_mem (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).inv_mem (ha.2.1 n hn), ?_⟩
    intro k hk
    apply a.injective
    rw [MulAut.apply_inv_self, ha.2.2 k hk]
lemma shift_properties (hl : IsElemAb p L) (lk : L ≤ K) (N : Subgroup P) :
    Shifts p N L K (shiftGroup N L K lk) := by
  have he (a : MulAut P) (ha : a ∈ shiftGroup N L K lk)
      (b : MulAut P) (hb : b ∈ shiftGroup N L K lk) (x : P) :
      (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) :=
    displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
  refine ⟨⟨?_, ?_⟩, fun _ ha => ha.1, fun _ ha => ha.2.1, fun _ ha => ha.2.2⟩
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [he a ha b hb, he b hb a ha, hl.1 _ (hb.1 x) _ (ha.1 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have hh (i : ℕ) : (a ^ i) x * x⁻¹ = (a x * x⁻¹) ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, he _ ((shiftGroup N L K lk).pow_mem ha i) _ ha, ih, ← pow_succ']
    exact mul_inv_eq_one.mp ((hh p).trans (hl.2 _ (ha.1 x)))
lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center P ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Nat.card N := hcard.symm ▸ dvd_pow_self _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N from fun g => smul_one g)
  have hc : (z : P) ∈ center P := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g * (z : P) * g⁻¹ = (z : P) from
      congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have hz' : (z : P) ≠ 1 := fun h => hz1 (Subtype.ext h.symm)
  exact ⟨_, N.pow_mem z.property _, (center P).pow_mem hc _,
    orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hP.dvd_orderOf hz')⟩
lemma central_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : M.Normal) (hn : N.Normal) (hlt : M < N) :
    ∃ x : P, let J := zpowers x ⊔ M
             M < J ∧ J ≤ N ∧ J.Normal ∧ Nat.card J = Nat.card M * p ∧
               ⁅(⊤ : Subgroup P), J⁆ ≤ M ∧ ∀ y ∈ J, y ^ p ∈ M := by
  let f := QuotientGroup.mk' M
  have hk : f.ker = M := QuotientGroup.ker_mk' _
  have hn' : N.map f ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, hk]
    exact hlt.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩, hxc, ho⟩ :=
    central_line hp (hP.to_quotient M) (hn.map f (QuotientGroup.mk'_surjective M)) hn'
  let J := zpowers x ⊔ M
  have hmj : M ≤ J := le_sup_right
  have hi : M.relIndex J = p := by
    have h := relIndex_ker (zpowers x) f
    rw [hk, MonoidHom.map_zpowers, Nat.card_zpowers, ho] at h
    exact (relIndex_sup_right _ _).trans h
  have hc : J.map f = zpowers (f x) := by
    rw [show J = zpowers x ⊔ M from rfl, Subgroup.map_sup, MonoidHom.map_zpowers,
      (Subgroup.map_eq_bot_iff M).mpr hk.ge, sup_bot_eq]
  have hcomm : ⁅(⊤ : Subgroup P), J⁆ ≤ M := by
    apply commutator_le.mpr
    intro g _ y hy
    have hy' : f y ∈ center (P ⧸ M) :=
      (hc.le.trans (zpowers_le.mpr hxc)) (mem_map_of_mem f hy)
    rw [← hk, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp hy' _
  refine ⟨x, ⟨hmj, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩,
    sup_le (zpowers_le.mpr hx) hlt.le, commutator_top_left_le_iff.mp (hcomm.trans hmj),
    ?_, hcomm, ?_⟩
  · simpa only [relIndex_bot_left, hi] using
      (relIndex_mul_relIndex ⊥ M J bot_le hmj).symm
  · intro y hy
    rw [← hk, MonoidHom.mem_ker, map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers (hc.le (mem_map_of_mem f hy))).trans ho.dvd)
lemma size_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (ha : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le (show k ≤ eaRank p P from
    le_csSup (rankSet_bddAbove hp) ⟨M, ha, hk⟩)
lemma card_index (h : M ≤ N) : Nat.card M * M.relIndex N = Nat.card N := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ M N bot_le h
lemma card_inf_index (M K : Subgroup P) :
    Nat.card ↥(M ⊓ K) * K.relIndex M = Nat.card M := by
  rw [← inf_relIndex_left M K, card_index inf_le_left]
lemma card_join (hc : M ≤ centralizer (K : Set P)) :
    Nat.card ↥(M ⊔ K) = Nat.card K * K.relIndex M := by
  let := normal_subgroupOf_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  let := normal_subgroupOf_sup_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  have he : K.relIndex (M ⊔ K) = K.relIndex M :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient M K
      (hc.trans (centralizer_le_normalizer _))).toEquiv.symm
  rw [← he, card_index le_sup_right]
lemma ea_join (hm : IsElemAb p M) (hk : IsElemAb p K)
    (hc : M ≤ centralizer (K : Set P)) : IsElemAb p (M ⊔ K) := by
  have comm : M ⊔ K ≤ centralizer (↑(M ⊔ K) : Set P) := by
    have h1 : M ≤ centralizer (M : Set P) := fun _ hx _ hy => hm.1 _ hy _ hx
    have h2 : K ≤ centralizer (K : Set P) := fun _ hx _ hy => hk.1 _ hy _ hx
    exact sup_le (le_centralizer_iff.mpr (sup_le h1 (le_centralizer_iff.mp hc)))
      (le_centralizer_iff.mpr (sup_le hc h2))
  refine ⟨fun x hx y hy => comm hy x hx, ?_⟩
  intro x hx
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M K
    (hc.trans (centralizer_le_normalizer _))] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [(show Commute y z from (hc hy z hz).symm).mul_pow, hm.2 y hy, hk.2 z hz, one_mul]
lemma adjoin_elem (hm : IsElemAb p M) {y : P} (hy : y ^ p = 1)
    (hc : y ∈ centralizer (M : Set P)) : IsElemAb p (zpowers y ⊔ M) := by
  refine ea_join ⟨?_, ?_⟩ hm (zpowers_le.mpr hc)
  · rintro x hx z hz
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hz
    exact ((Commute.refl y).zpow_left i |>.zpow_right j).eq
  · exact fun x hx => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers hx).trans (orderOf_dvd_of_pow_eq_one hy))
lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hm : IsMaximum p M)
    {y : P} (hy : y ^ p = 1) (hc : y ∈ centralizer (M : Set P)) : y ∈ M := by
  have he : M = zpowers y ⊔ M := eq_of_le_of_card_ge le_sup_right
    ((size_le hp hP (adjoin_elem hm.1 hy hc)).trans hm.2.ge)
  exact (he.ge : zpowers y ⊔ M ≤ M) (mem_sup_left (mem_zpowers y))
lemma conj_kernel : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · exact fun h y => (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · exact fun h => MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm
lemma conj_comm {a : MulAut P} {y : P} (hz : a y * y⁻¹ ∈ center P) :
    MulAut.conj y * a = a * MulAut.conj y := by
  rw [← conj_kernel, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hz
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulAut.mul_apply]
  conv_lhs => rw [← hz]
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
lemma shifts_comm {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    inn N ≤ centralizer (D : Set (MulAut P)) := by
  rintro _ ⟨n, hn, rfl⟩ a ha
  exact (conj_comm (d.central a ha n hn)).symm
lemma s_gt_one [Finite P] (hp : p.Prime) (hE : Edge p P) : 1 < sCard p P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hE.2.2.1 ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have := hE.1.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center P)
  have hz' : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
  have ho := orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hE.1.dvd_orderOf hz')
  obtain ⟨he, hn⟩ := orderOf_eq_prime_iff.mp ho
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨_, (center P).pow_mem z.property _, he⟩, ⟨1, one_mem _, one_pow _⟩,
      fun h => hn (congrArg Subtype.val h)⟩⟩
lemma inn_ea (hm : IsElemAb p M) : IsElemAb p (inn M) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hm.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hm.2 x hx, map_one]
lemma shift_product {D : Subgroup (MulAut P)} (d : Shifts p N L K D)
    (hm : IsMaximum p M) (hmn : M ≤ N) :
    IsElemAb p (inn M ⊔ D) ∧ Nat.card ↥(inn M ⊔ D) =
      Nat.card D * (D.comap MulAut.conj).relIndex M := by
  have hc := (map_mono hmn).trans (shifts_comm d)
  exact ⟨ea_join (inn_ea hm.1) d.elem hc, by rw [card_join hc, relIndex_comap]⟩
lemma idx_pos [Finite P] (K M : Subgroup P) : 0 < K.relIndex M :=
  Nat.pos_of_ne_zero (fun h => (Nat.card_pos (α := M)).ne' (by
    have he := card_inf_index M K
    rw [h, mul_zero] at he
    exact he.symm))
lemma shift_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card D ≤ Nat.card ↥(M ⊓ D.comap MulAut.conj) := by
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  apply Nat.le_of_mul_le_mul_right _ (idx_pos (D.comap MulAut.conj) M)
  rw [card_inf_index, ← hcard, hm.2, ← hE.2.2.2]
  exact size_le hp hE.2.1 hea
section Plane
variable {W V : Type} [Group W] [Group V]
def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)
def Fibre (ρ : W →* MulAut V) (β γ : W → W → ZMod p) (t : V) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) =
      z.1 ^ (β x y).val * t ^ (γ x y).val * z.2 (x * y)}
instance [Finite W] [Finite V] (ρ : W →* MulAut V)
    (β γ : W → W → ZMod p) (t : V) : Finite (Fibre ρ β γ t) := by
  unfold Fibre
  infer_instance
abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}
noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)
noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))
structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0
structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Orbit
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
omit [Fintype W] in
lemma orbit_detection (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u))
    (S : Submodule (ZMod p) U) (stable : ∀ x u, u ∈ S → T x u ∈ S)
    (detect : ∀ u ∈ S, (∀ x, T x u = u) → u = 0) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  let _ : MulAction W S := {
    smul := fun x u => ⟨T x u, stable x _ u.property⟩
    one_smul := fun u => Subtype.ext (unit u)
    mul_smul := fun x y u => Subtype.ext (prod x y u) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S hd (a := 0) (fun x => Subtype.ext (map_zero (T x)))
  exact hne (Subtype.ext (detect v v.property (fun x => congrArg Subtype.val (hv x))).symm)
lemma orbit_embedding (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Function.Injective E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => map_zero _
    add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [map_smul, hu x] }
  let r := Module.finrank (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := DFunLike.congr_fun hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := LinearMap.pi (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := congrArg π (prod t x u).symm
  refine ⟨r, E, LinearMap.ker_eq_bot.mp ?_, eq, ?_⟩
  · apply orbit_detection hW T unit prod
    · intro x u hu
      refine LinearMap.mem_ker.mpr (funext fun t => ?_)
      rw [eq, LinearMap.mem_ker.mp hu, Pi.zero_apply, Pi.zero_apply]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := congrFun (LinearMap.mem_ker.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact congrArg Subtype.val (b.injective (h'.trans (map_zero b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, funext fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]
noncomputable def translate (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma orbit_cokernel (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → translate p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (translate p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let T (x : W) := S.mapQ S (translate p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r 1 u = u from funext fun t => by
      change u (t * 1) = u t; rw [mul_one])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r (x * y) u =
      translate p r x (translate p r y u) from funext fun t => congrArg u (mul_assoc t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := orbit_embedding hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [LinearMap.comp_apply, ← map_zero E, hi.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩
lemma as_coeff (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (translate p r x u) t = E u (t * x)) :
    ∃ D : Coeff W p r h, ∀ u, conv D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (LinearMap.proj 1).comp E
  refine ⟨fun a => f.comp (LinearMap.single (ZMod p) (fun _ : W => Col p r) a),
    fun u => funext fun t => ?_⟩
  change (∑ a, f (Pi.single a ((translate p r t u) a))) = E u t
  rw [← map_sum, LinearMap.sum_single_apply]
  exact (he t u 1).trans (congrArg (E u) (one_mul _))
lemma additive_resolution (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, _⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl
end Orbit
lemma regular_resolution [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) (fun v => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, he]; rfl)
  let T (x : W) := MonoidHom.toAdditive (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change Additive.ofMul (ρ 1 u.toMul) = u
    rw [map_one]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change Additive.ofMul (ρ (x * y) u.toMul) = _
    rw [map_mul]; rfl
  obtain ⟨r, h, j, D, B, I, pair, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, eb, ?_,
    hi.comp Additive.ofMul.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => congrFun (map_add I (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x u t => heq x (Additive.ofMul u) t
variable {ι : V → W → Col p r}
lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s
lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]
noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) : Col p h := ∑ a, β a t • D a (u (a * t))
noncomputable def defect (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) (u : W → Col p r) (t : W) : Col p j :=
  ∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))
lemma derivative (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    twist β B (conv D u) + conv B (twist β D u) = defect β D B u := by
  funext t
  have hz := congrFun (hc.zero (fun z => β (z * t⁻¹) t • u z)) t
  simp only [conv, map_sum, map_smul, ← mul_assoc, mul_inv_cancel_right, Pi.zero_apply] at hz
  change twist β B (conv D u) t + conv B (twist β D u) t = defect β D B u t
  unfold defect
  rw [← add_zero (∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))), ← hz]
  simp only [twist, conv, map_sum, map_smul, Finset.smul_sum, ← mul_assoc,
    ← Finset.sum_add_distrib, ← add_smul, hβ.2]
lemma defect_const (s : Col p r) :
    defect β D B (fun _ => s) = fun _ => obstruction β D B s := by
  ext t i
  simp only [defect, obstruction, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
lemma potential_const (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) :
    conv B (potential β D s) = fun _ => obstruction β D B s := by
  have h := derivative hc hβ (fun _ => s)
  have hz : conv D (fun _ => s) = 0 := funext fun _ => hc.augD _
  have hz' : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, hz', zero_add, defect_const] at h
  exact h
noncomputable def clinear (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by funext t; simp only [conv, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext t
    simp only [conv, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
lemma defect_injective [Fact p.Prime] (hW : IsPGroup p W)
    (σ : LinearMap.range (obstruction β D B) →ₗ[ZMod p] Col p r)
    (hs : ∀ c, obstruction β D B (σ c) = c.val) :
    Function.Injective (fun u : W → LinearMap.range (obstruction β D B) =>
      defect β D B (fun x => σ (u x))) := by
  let U := LinearMap.range (obstruction β D B)
  let A : (W → U) →ₗ[ZMod p] (W → Col p j) := {
    toFun := fun u => defect β D B (fun x => σ (u x))
    map_add' := by
      intro u v
      funext t
      simp only [defect, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      funext t
      simp only [defect, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _ }
  let T (x : W) : (W → U) →ₗ[ZMod p] (W → U) := {
    toFun := fun u t => u (t * x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Function.Injective A
  apply LinearMap.ker_eq_bot.mp
  apply orbit_detection hW T (fun u => funext fun t => congrArg u (mul_one _))
    (fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm)
  · intro x u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have h := congrFun (LinearMap.mem_ker.mp hu) (t * x)
    change defect β D B (fun y => σ (u (y * x))) t = 0
    change defect β D B (fun y => σ (u y)) (t * x) = 0 at h
    simpa only [defect, mul_assoc] using h
  · intro u hu hfix
    have eq : u = fun _ => u 1 := by
      funext x
      have h : u (1 * x) = u 1 := congrFun (hfix x) 1
      rwa [one_mul] at h
    have ha := LinearMap.mem_ker.mp hu
    rw [eq] at ha ⊢
    change defect β D B (fun _ => σ (u 1)) = 0 at ha
    rw [defect_const, hs] at ha
    exact funext fun x => Subtype.ext (congrFun ha x)
lemma derivative_bound (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ComplexPair D B) (hβ : ScalarClass β) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h →
      ∀ s, (fun _ : W => s) ∈ LinearMap.range (clinear B) →
        ∃ c, obstruction β D B c = s) := by
  have : Fact p.Prime := ⟨hp⟩
  let U := LinearMap.range (obstruction β D B)
  let F := clinear B
  let f := (obstruction β D B).rangeRestrict
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective
    (obstruction β D B).range_rangeRestrict
  have hs (c) : obstruction β D B (σ c) = c.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ c)
  let lift (u : W → U) := fun x => σ (u x)
  let pair (u : W → U) : LinearMap.ker F × LinearMap.range F :=
    (⟨conv D (lift u), hc.zero _⟩, ⟨conv B (twist β D (lift u)), _, rfl⟩)
  have de (u : W → U) :
      twist β B (pair u).1.val + (pair u).2.val = defect β D B (lift u) :=
    derivative hc hβ _
  have inj : Function.Injective pair := by
    intro u v e
    apply defect_injective hW σ hs
    change defect β D B (lift u) = defect β D B (lift v)
    rw [← de, ← de, e]
  have card1 : Nat.card (W → U) = (p ^ obsRank β D B) ^ Nat.card W := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rfl
  have card2 : Nat.card (LinearMap.ker F × LinearMap.range F) =
      (p ^ h) ^ Nat.card W := by
    rw [Nat.card_prod, mul_comm]
    conv_lhs => rhs; rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), ← pow_add, F.finrank_range_add_finrank_ker,
      ← Module.natCard_eq_pow_finrank (K := ZMod p)]
    simp only [Col, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  constructor
  · have bound := Nat.card_le_card_of_injective pair inj
    rw [card1, card2, Nat.pow_le_pow_iff_left Nat.card_pos.ne',
      Nat.pow_le_pow_iff_right hp.one_lt] at bound
    exact bound
  intro eq s hmem
  have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj, by rw [card1, card2, eq]⟩).2
  obtain ⟨u,hu⟩ := sur (0, ⟨_, hmem⟩)
  have h := de u
  rw [hu] at h
  change twist β B 0 + (fun _ => s) = defect β D B (lift u) at h
  have hz : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, zero_add] at h
  have eu : (fun _ : W => u 1) = u := by
    have fix (x : W) : (fun y => u (y * x)) = u := by
      apply defect_injective hW σ hs
      funext t
      change defect β D B (fun z => σ (u (z * x))) t = defect β D B (lift u) t
      rw [← h]
      simpa only [lift, defect, mul_assoc] using congrFun h.symm (t * x)
    funext x
    have e : u (1 * x) = u 1 := congrFun (fix x) 1
    simpa using e.symm
  rw [← eu] at h
  change (fun _ : W => s) = defect β D B (fun _ => σ (u 1)) at h
  rw [defect_const] at h
  exact ⟨_, congrFun h.symm 1⟩
variable {γ : W → W → ZMod p}
lemma affine_lift (R : Resolution ρ D B ι) (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (s d : Col p r) (hz : obstruction β D B s + obstruction γ D B d = 0)
    (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s t + potential γ D d t + b := by
  have he : conv B (fun t => potential β D s t + potential γ D d t + b) = 0 := by
    funext t
    have e1 := congrFun (potential_const R.toComplexPair hβ s) t
    have e2 := congrFun (potential_const R.toComplexPair hγ d) t
    simp only [conv] at e1 e2
    simp only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, e1, e2,
      hz, Pi.zero_apply]
  obtain ⟨u,hu⟩ := R.exactB _ he
  exact ⟨u, congrFun hu⟩
lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + potential γ D d t + b) :
    ∃ z : Fibre ρ β γ v, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s + γ t x • d - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s + γ t x • d - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t + conv D (fun z => γ z x • d) t -
          (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc]
      _ = 0 := by
        rw [potential_diff R.toComplexPair hβ, potential_diff R.toComplexPair hγ, hu, hu]
        abel
  choose g hg using fun x => (R.exactD _).mp (hker x)
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2, (hγ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.mul, R.equivariant, R.power, R.power, hl, hd, hg, hg, hg]
    have e1 : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    have e2 : γ t x • d + γ (t * x) y • d = γ x y • d + γ t (x * y) • d := by
      rw [← add_smul, ← add_smul, hγ.2]
    dsimp only [f]
    rw [mul_assoc, eq_sub_iff_add_eq.mpr e1, eq_sub_iff_add_eq.mpr e2]
    abel
lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Fibre ρ β γ v) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  have hzero (s : S) : obstruction β D B (a + s.val) + obstruction γ D B d = 0 := by
    rw [map_add, LinearMap.mem_ker.mp s.property, add_zero, ha]
  choose w hw using fun s : S => affine_lift R hβ hγ _ _ (hzero s)
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t =
      potential β D (a + x.1.val) t + potential γ D d t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X =>
    solution_of_lift R hβ hγ v d hd (a + x.1.val) x.2.1 (u x) (hu x)
  let F (x : X) : Fibre ρ β γ v × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact add_left_cancel hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard
lemma fibre_lower [Finite V] (hp : p.Prime) (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card V * p ^ h ≤ Nat.card (Fibre ρ β γ v) * p ^ obsRank β D B := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  let k := Module.finrank (ZMod p) (LinearMap.ker (obstruction β D B))
  have hle := lift_count R hβ hγ v d hd a ha
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    show p ^ r = p ^ obsRank β D B * p ^ k by rw [← pow_add, hn]] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos k)
  rw [mul_assoc (Nat.card (Fibre ρ β γ v)), mul_comm _ (p ^ k), mul_comm (Nat.card V)]
  exact hle
end Regular
lemma affine_count [Finite W] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1)
    (ρ : W →* MulAut V) {β γ : W → W → ZMod p} (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (h : Nat.card (Fibre ρ β γ 1) ≤ Nat.card V) (t : V) (ht : ∀ x, ρ x t = t) :
    Nat.card V ≤ Nat.card (Fibre ρ β γ t) := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, m, j, D, B, ι, R⟩ := regular_resolution hp hW hc he ρ
  obtain ⟨hupper,hlift⟩ := derivative_bound hp hW R.toComplexPair hβ
  have h1 (x) : ι 1 x = 0 := by
    have e := R.mul (1 : V) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := fibre_lower hp R hβ hγ 1 0 h1 0 (by simp)
  have eq : obsRank β D B = m := by
    apply le_antisymm hupper
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    exact Nat.le_of_mul_le_mul_left
      (hlow.trans (Nat.mul_le_mul_right _ h)) Nat.card_pos
  let d := ι t 1
  have hd (x) : ι t x = d := by
    have h := R.equivariant x t 1
    rw [ht, one_mul] at h
    exact h.symm
  obtain ⟨s,hs⟩ := hlift eq (obstruction γ D B d)
    ⟨potential γ D d, potential_const R.toComplexPair hγ d⟩
  have hh := fibre_lower hp R hβ hγ t d hd (-s) (by rw [map_neg, hs, neg_add_cancel])
  rw [eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hp.pos _)
lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs
structure Coordinates (J K : Subgroup P) (q : P →* W)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  zero : ∀ x ∈ J, coord x = 0
  unit : ∃ x ∈ K, coord x = 1
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)
lemma coordinates [Finite P] [N.Normal] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hjk : J ⊔ K = N) (hi : J.relIndex N = p) :
    ∃ β coord, Coordinates J K (QuotientGroup.mk' N) β coord ∧ ScalarClass (p := p) β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := QuotientGroup.mk' J
  let A := N.map r
  have ha : Nat.card A = p := by
    have hr := relIndex_ker N r
    rw [show r.ker = J from QuotientGroup.ker_mk' _, hi] at hr
    exact hr.symm
  have an : A.Normal := Normal.map inferInstance r (QuotientGroup.mk'_surjective J)
  obtain ⟨z, hz, hzc, hzo⟩ := central_line hp (hP.to_quotient J) an
    (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ J) := by
    have hza : zpowers z = A := eq_of_le_of_card_ge (zpowers_le.mpr hz)
      (by rw [Nat.card_zpowers, hzo, ha])
    exact hza ▸ zpowers_le.mpr hzc
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (r.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  let u := E.toMonoidHom.comp f
  have hinv (g : P) (x : N) : u (MulAut.conjNormal g x) = u x := by
    apply congrArg E
    apply Subtype.ext
    change r (g * x.val * g⁻¹) = r x.val
    have hx : r x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]
  let q := QuotientGroup.mk' N
  have hmem (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose s hs using sur
  let t : P ⧸ N → P := fun x => if x = 1 then 1 else s x
  have ht (x) : q (t x) = x := by
    unfold t
    split
    · rename_i h; rw [map_one, h]
    · exact hs x
  have ht1 : t 1 = 1 := if_pos rfl
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (hmem _).mp (by rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x : P) := (u (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (u x).toAdd := by
    have h : n x = x := Subtype.ext (by
      change x.val * (t (q x.val))⁻¹ = x.val
      rw [(hmem _).mpr x.property, ht1, inv_one, mul_one])
    simp only [coord, h]
  have ht0 (x) : coord (t x) = 0 := by
    have h : n (t x) = 1 := Subtype.ext (by
      change t x * (t (q (t x)))⁻¹ = 1
      rw [ht, mul_inv_cancel])
    simp [coord, h]
  have fac (x y : P) : coord (x * y) = coord x + coord y + β (q x) (q y) := by
    have h : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, h, map_mul, hinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have zero (x) (hx : x ∈ J) : coord x = 0 := by
    have hxN := hjk.le (mem_sup_left hx)
    rw [hcoord ⟨x, hxN⟩, toAdd_eq_zero]
    change E _ = 1
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  refine ⟨β, coord, ⟨zero, ?_, fac⟩, sc⟩
  obtain ⟨⟨_,x,hx,rfl⟩, hx'⟩ := E.surjective (Multiplicative.ofAdd 1)
  have h1 : coord x = 1 := (hcoord ⟨x,hx⟩).trans (congrArg Multiplicative.toAdd hx')
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_sup_of_normal_left.mp (hjk.ge hx)
  rw [fac, zero _ hj, (hmem _).mpr (hjk.le (mem_sup_left hj)), (sc.1 _).1,
    zero_add, add_zero] at h1
  exact ⟨k,hk,h1⟩
lemma shift_of_cocycle [Finite P] [L.Normal] {H : Subgroup P} (lh : L ≤ H)
    (c : P → L) (hfix : ∀ x ∈ H, c x = 1)
    (hcent : ∀ x ∈ N, (c x).val ∈ center P)
    (hmul : ∀ x y, c (x * y) = c x * MulAut.conjNormal x (c y)) :
    ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c x).val * x := by
  let α : P →* P := {
    toFun := fun x => (c x).val * x
    map_one' := by simp [hfix _ H.one_mem]
    map_mul' := by
      intro x y
      rw [hmul, Subgroup.coe_mul, MulAut.conjNormal_apply]
      group }
  have fix (x) (hx : x ∈ H) : α x = x := by
    change (c x).val * x = x
    simp [hfix x hx]
  have inj : Function.Injective α := by
    intro x y e
    have he : x * y⁻¹ ∈ H := by
      change (c x).val * x = (c y).val * y at e
      exact lh (show x * y⁻¹ ∈ L from by
        have ht : x * y⁻¹ = (c x).val⁻¹ * (c y).val := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
          exact e
        rw [ht]
        exact L.mul_mem (L.inv_mem (c x).property) (c y).property)
    apply mul_inv_eq_one.mp
    rw [← fix _ he, map_mul, map_inv, e, mul_inv_cancel]
  let a : MulAut P := MulEquiv.ofBijective α
    ((Nat.bijective_iff_injective_and_card α).mpr ⟨inj, rfl⟩)
  have move (x) : a x * x⁻¹ = (c x).val := mul_inv_cancel_right _ _
  exact ⟨⟨a, fun x => (move x).symm ▸ (c x).property,
    fun x hx => (move x).symm ▸ hcent x hx, fix⟩, fun _ => rfl⟩
lemma fibre_bound [Finite P] [L.Normal] {H : Subgroup P} (hp : p.Prime)
    (he : IsElemAb p L) (lh : L ≤ H) (hj : H ≤ J) (hjk : J ⊔ K = N)
    (q : P →* W) (sur : Function.Surjective q) (hker : ∀ x ∈ N, q x = 1)
    (ρ : W →* MulAut L) (hρ : ∀ x, ρ (q x) = MulAut.conjNormal x)
    {β γ : W → W → ZMod p} {b g : P → ZMod p}
    (hb : Coordinates J K q β b) (hg : Coordinates K J q γ g)
    {T : Type} (t : T → L) (hi : Function.Injective t)
    (ht : ∀ u x, ρ x (t u) = t u) (hz : ∀ u x, x ∈ H → t u ^ (g x).val = 1) :
    Nat.card (Σ u, Fibre ρ β γ (t u)) ≤ Nat.card (shiftGroup N L H lh) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun a d => Subtype.ext (he.1 _ a.property _ d.property) }
  have exp (a : L) : a ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ a.property)
  have cent (a : L) (ha : ∀ x, ρ x a = a) : a.val ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have e := ha (q x)
    rw [hρ] at e
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)
  let D := Σ u, Fibre ρ β γ (t u)
  let c (w : D) (x : P) := w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val * w.2.val.2 (q x)
  have cn (w : D) (x) (hx : x ∈ N) :
      c w x = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val := by
    simp only [c, hker x hx, w.2.property.2.1, mul_one]
  have ex (w : D) : ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c w x).val * x := by
    apply shift_of_cocycle lh (c w)
    · intro x hx
      have h := hj hx
      rw [cn w x (hjk.le (mem_sup_left h)), hb.zero x h, ZMod.val_zero, pow_zero,
        one_mul, hz _ _ hx]
    · intro x hx
      rw [cn w x hx]
      apply cent
      intro y
      rw [map_mul, map_pow, map_pow, w.2.property.1, ht]
    · intro x y
      have hw := w.2.property.2.2 (q x) (q y)
      simp only [c, ← hρ, hb.factor, hg.factor, scalar_add (exp _), map_mul, map_pow,
        w.2.property.1, ht]
      calc
        _ = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val *
            (w.2.val.1 ^ (b y).val * t w.1 ^ (g y).val) *
            (w.2.val.1 ^ (β (q x) (q y)).val * t w.1 ^ (γ (q x) (q y)).val *
            w.2.val.2 (q x * q y)) := by ac_rfl
        _ = _ := by rw [← hw, mul_mul_mul_comm]
  choose a ha using ex
  apply Nat.card_le_card_of_injective a
  intro w v e
  have ec (x) : c w x = c v x := by
    apply Subtype.ext
    apply mul_right_cancel (b := x)
    rw [← ha, ← ha, e]
  obtain ⟨x,hx,ex⟩ := hg.unit
  obtain ⟨y,hy,ey⟩ := hb.unit
  have hxN := hjk.le (mem_sup_left hx)
  have hyN := hjk.le (mem_sup_right hy)
  have eu : w.1 = v.1 := by
    apply hi
    simpa only [cn w x hxN, cn v x hxN, hb.zero x hx, ex, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, one_mul] using ec x
  have es : w.2.val.1 = v.2.val.1 := by
    simpa only [cn w y hyN, cn v y hyN, hg.zero y hy, ey, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, mul_one] using ec y
  have ef : w.2.val.2 = v.2.val.2 := by
    funext z
    obtain ⟨r,rfl⟩ := sur z
    have h := ec r
    simp only [c, es, eu, mul_right_inj] at h
    exact h
  obtain ⟨u,w⟩ := w
  obtain ⟨u',v⟩ := v
  change u = u' at eu
  subst u'
  exact congrArg (Sigma.mk u) (Subtype.ext (Prod.ext es ef))
end Plane
lemma plane_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hk : K.Normal) (hl : L.Normal)
    (he : IsElemAb p L) (hc : L ≤ centralizer (N : Set P))
    (hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hlj : L ≤ J) (hlk : L ≤ K)
    (h : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card L * sCard p P ≤ Nat.card (shiftGroup N L (J ⊓ K) (le_inf hlj hlk)) := by
  classical
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
  have hρ (x) : ρ (q x) = MulAut.conjNormal x := rfl
  obtain ⟨β,b,hb,hβ⟩ := coordinates hp hP hjk hij
  obtain ⟨γ,g,hg,hγ⟩ := coordinates hp hP ((sup_comm K J).trans hjk) hik
  have atOne : Nat.card (Fibre ρ β γ 1) ≤ Nat.card L := by
    have h1 := fibre_bound hp he hlj le_rfl hjk q sur hker ρ hρ hb hg
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1.trans h
  let T := {z : P // z ∈ center P ∧ z ^ p = 1}
  let : Fintype T := Fintype.ofFinite _
  let t : T → L := fun u => ⟨u.val, hs u.val u.property.1 u.property.2⟩
  have ht (u : T) (x) : ρ x (t u) = t u := by
    obtain ⟨x,rfl⟩ := sur x
    rw [hρ]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, mem_center_iff.mp (show (t u).val ∈ center P from u.property.1),
      mul_inv_cancel_right]
  have hlow (u : T) := affine_count hp (hP.to_quotient N)
    (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property))
    ρ hβ hγ atOne (t u) (ht u)
  refine le_trans ?_ (fibre_bound hp he (le_inf hlj hlk) inf_le_left hjk q sur hker ρ hρ hb hg
    t (fun _ _ e => Subtype.ext (congrArg (fun a : L => a.val) e)) ht
    (fun u x hx => by rw [hg.zero x hx.2, ZMod.val_zero, pow_zero]))
  rw [Nat.card_sigma]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hlow u))
  change Nat.card L * Nat.card T ≤ ∑ _u : T, Nat.card L
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := T),
    mul_comm]
lemma hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hlt : H < N) :
    ∃ J : Subgroup P, H ≤ J ∧ J.Normal ∧ J ≤ N ∧ J.relIndex N = p := by
  let s : Set (Subgroup P) := {J | H ≤ J ∧ J.Normal ∧ J < N}
  obtain ⟨J, ⟨hhj, hj, hjn⟩, hmax⟩ := s.toFinite.exists_maximal ⟨H, le_rfl, hh, hlt⟩
  obtain ⟨x, hjx, hxn, hx, hi, _, _⟩ := central_step hp hP hj hn hjn
  have heq : zpowers x ⊔ J = N := by
    by_contra hne
    exact hjx.not_ge (hmax ⟨hhj.trans hjx.le, hx, lt_of_le_of_ne hxn hne⟩ hjx.le)
  rw [heq] at hi
  exact ⟨J, hhj, hj, hjn.le, Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((card_index hjn.le).trans hi)⟩
lemma realizer_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsMaximum p M) (hb : IsMaximum p B) (hr : R ≤ B)
    (hc : R ≤ centralizer (↑(M ⊓ K) : Set P)) :
    Nat.card R ≤ Nat.card ↥(M ⊓ B) * K.relIndex M := by
  have hea : IsElemAb p (R ⊔ (M ⊓ K)) := ea_join
    ⟨fun x hx y hy => hb.1.1 x (hr hx) y (hr hy), fun x hx => hb.1.2 x (hr hx)⟩
    ⟨fun x hx y hy => hm.1.1 x hx.1 y hy.1, fun x hx => hm.1.2 x hx.1⟩ hc
  have h := (size_le hp hP hea).trans hm.2.ge
  rw [card_join hc, ← card_inf_index M K] at h
  rw [← card_inf_index R (M ⊓ K)]
  exact Nat.mul_le_mul (card_le_of_le (show R ⊓ (M ⊓ K) ≤ M ⊓ B from
    fun _ hy => ⟨hy.2.1, hr hy.1⟩)) (Nat.le_of_mul_le_mul_left h Nat.card_pos)
lemma plane_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsNormalMax p M) (hb : IsNormalMax p B) (hn : N.Normal)
    (hj : J.Normal) (hk : K.Normal) (hmj : M ≤ J) (hbk : B ≤ K)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hc : M ⊓ B ≤ centralizer (N : Set P)) :
    sCard p P ≤ K.relIndex M := by
  have := hm.2
  have := hb.2
  let L := M ⊓ B
  have hbN : B ≤ N := hbk.trans (le_sup_right.trans hjk.le)
  have he : IsElemAb p L :=
    ⟨fun x hx y hy => hm.1.1.1 x hx.1 y hy.1, fun x hx => hm.1.1.2 x hx.1⟩
  have hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L := fun _ hz hz' =>
    ⟨max_contains hp hE.1 hm.1 hz' (center_le_centralizer _ hz),
      max_contains hp hE.1 hb.1 hz' (center_le_centralizer _ hz)⟩
  have hlj : L ≤ J := inf_le_left.trans hmj
  have hlk : L ≤ K := inf_le_right.trans hbk
  have hu : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L := by
    refine (shift_compare hp hE hb.1 hbN (shift_properties he hlj N)).trans
      (card_le_of_le ?_)
    intro x hx
    refine ⟨max_contains hp hE.1 hm.1 (hb.1.1.2 x hx.1) ?_, hx.1⟩
    intro m hmem
    exact (mul_inv_eq_iff_eq_mul.mp (show x * m * x⁻¹ = m from
      hx.2.2.2 _ (hmj hmem))).symm
  let D := shiftGroup N L (J ⊓ K) (le_inf hlj hlk)
  have hd : Shifts p N L (J ⊓ K) D := shift_properties he _ _
  have hlow := plane_obstruction hp hE.1 hn hj hk inferInstance he hc hs hjk hij hik hlj hlk hu
  have hfix : B ⊓ D.comap MulAut.conj ≤ centralizer (↑(M ⊓ K) : Set P) := by
    intro x hx m hmem
    exact (mul_inv_eq_iff_eq_mul.mp (show x * m * x⁻¹ = m from
      hd.fixK _ hx.2 m ⟨hmj hmem.1, hmem.2⟩)).symm
  exact Nat.le_of_mul_le_mul_left
    (hlow.trans ((shift_compare hp hE hb.1 hbN hd).trans
      (realizer_bound hp hE.1 hm.1 hb.1 inf_le_left hfix))) Nat.card_pos
end Unique30
open Unique30
variable {p : ℕ} {P : Type} [Group P]
theorem normal_max_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (h : p < sCard p P ∨ M < centralizer (M : Set P)) : B = M := by
  have := hM.2
  have := hB.2
  by_contra hne
  have hbm : ¬ B ≤ M := fun hle =>
    hne (eq_of_le_of_card_ge hle (hM.1.2.trans hB.1.2.symm).le)
  have hmb : ¬ M ≤ B := fun hle =>
    hne (eq_of_le_of_card_ge hle (hB.1.2.trans hM.1.2.symm).le).symm
  have hc : M ⊓ B ≤ centralizer (↑(M ⊔ B) : Set P) := by
    apply le_centralizer_iff.mpr
    exact sup_le (fun _ hx _ hy => hM.1.1.1 _ hy.1 _ hx)
      (fun _ hx _ hy => hB.1.1.1 _ hy.2 _ hx)
  rcases h with hr | hC
  · have hn : (M ⊔ B).Normal := inferInstance
    obtain ⟨J, hmj, hj, hjn, hij⟩ := hyperplane hp hE.1 hn hM.2
      ⟨le_sup_left, fun h => hbm (le_sup_right.trans h)⟩
    obtain ⟨K, hbk, hk, hkn, hik⟩ := hyperplane hp hE.1 hn hB.2
      ⟨le_sup_right, fun h => hmb (le_sup_left.trans h)⟩
    have heq := le_antisymm (sup_le hjn hkn) (sup_le_sup hmj hbk)
    have bound := plane_compare hp hE hM hB hn hj hk hmj hbk heq hij hik hc
    exact hr.not_ge (bound.trans ((relIndex_le_of_le_right le_sup_left
      (idx_pos K (M ⊔ B)).ne').trans hik.le))
  ·
    let C := centralizer (M : Set P)
    let N := C ⊔ B
    have hn : N.Normal := inferInstance
    have hbc : B ⊓ C ≤ M := fun x hx =>
      max_contains hp hE.1 hM.1 (hB.1.1.2 x hx.1) hx.2
    have hcN : C < N := ⟨le_sup_left, fun h => hbm
      (le_trans (le_inf le_rfl (le_sup_right.trans h)) hbc)⟩
    have hmbN : M ⊔ B < N := by
      refine ⟨sup_le_sup_right hC.le _, fun h => hC.not_ge ?_⟩
      intro x hx
      obtain ⟨m,hm,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (h (mem_sup_left hx))
      have hbC : b ∈ C := by simpa using C.mul_mem (C.inv_mem (hC.le hm)) hx
      exact M.mul_mem hm (hbc ⟨hb, hbC⟩)
    obtain ⟨J, hcj, hj, hjn, hij⟩ := hyperplane hp hE.1 hn inferInstance hcN
    obtain ⟨K, hmk, hk, hkn, hik⟩ := hyperplane hp hE.1 hn inferInstance hmbN
    have hbk : B ≤ K := le_sup_right.trans hmk
    have heq := le_antisymm (sup_le hjn hkn) (sup_le_sup hcj hbk)
    have hc' : M ⊓ B ≤ centralizer (N : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (centralizer_le inf_le_left) (le_sup_right.trans (le_centralizer_iff.mp hc))
    have bound := plane_compare hp hE hM hB hn hj hk (hC.le.trans hcj) hbk heq hij hik hc'
    rw [relIndex_eq_one.mpr (show M ≤ K from le_sup_left.trans hmk)] at bound
    exact (s_gt_one hp hE).not_ge bound
end Proved_normal_max_unique
section Proved_rank_strict_of_abelian_factor
namespace StrictLift
variable {p : ℕ} {P Q : Type} [Group P] [Group Q]
lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
lemma maximum_exists [Finite P] (hp : p.Prime) : ∃ M : Subgroup P, IsMaximum p M := by
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, by simp [IsElemAb], by simp⟩
  exact Nat.sSup_mem hs (rankSet_bddAbove hp)
lemma card_bound [Finite P] (hp : p.Prime) {M : Subgroup P} (hM : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : IsPGroup p M := fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by simpa using hM.2 x x.property)⟩
  obtain ⟨k, hk⟩ := hm.exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le
    (le_csSup (rankSet_bddAbove (P := P) hp) ⟨M, hM, hk⟩)
lemma elem_map (f : P →* Q) {M : Subgroup P} (h : IsElemAb p M) :
    IsElemAb p (M.map f) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]
lemma rank_sub (e : P ≃* Q) :
    {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} ⊆
      {k : ℕ | ∃ H : Subgroup Q, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  rintro k ⟨H, hH, hc⟩
  exact ⟨H.map e.toMonoidHom, elem_map _ hH, by
    rw [Subgroup.card_map_of_injective e.injective]; exact hc⟩
lemma rank_congr (e : P ≃* Q) : eaRank p P = eaRank p Q := by
  unfold eaRank
  rw [Set.Subset.antisymm (rank_sub e) (rank_sub e.symm)]
lemma elem_prod {M : Subgroup P} {N : Subgroup Q} (hM : IsElemAb p M) (hN : IsElemAb p N) :
    IsElemAb p (M.prod N) := by
  exact ⟨fun x hx y hy => Prod.ext (hM.1 _ hx.1 _ hy.1) (hN.1 _ hx.2 _ hy.2),
    fun x hx => Prod.ext (by simpa using hM.2 _ hx.1) (by simpa using hN.2 _ hx.2)⟩
lemma rank_prod [Finite P] [Finite Q] (hp : p.Prime) :
    eaRank p (P × Q) = eaRank p P + eaRank p Q := by
  obtain ⟨M, hM⟩ := maximum_exists (P := P) hp
  obtain ⟨N, hN⟩ := maximum_exists (P := Q) hp
  obtain ⟨T, hT⟩ := maximum_exists (P := P × Q) hp
  have size : Nat.card (M.prod N) = p ^ (eaRank p P + eaRank p Q) := by
    rw [Nat.card_congr (M.prodEquiv N).toEquiv, Nat.card_prod, hM.2, hN.2, pow_add]
  refine le_antisymm ?_ (le_csSup (rankSet_bddAbove (P := P × Q) hp)
    ⟨M.prod N, elem_prod hM.1 hN.1, size⟩)
  apply (pow_le_pow_iff_right₀ hp.one_lt).mp
  rw [← hT.2, pow_add]
  have hle : T ≤ (T.map (MonoidHom.fst P Q)).prod (T.map (MonoidHom.snd P Q)) :=
    fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  refine (Subgroup.card_le_of_le hle).trans ?_
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  exact Nat.mul_le_mul (card_bound hp (elem_map _ hT.1)) (card_bound hp (elem_map _ hT.1))
variable {M N K L : Subgroup P}
def shifts (M K L : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ (∀ x, a x * x⁻¹ ∈ L) ∧
    ∀ m ∈ M, Commute (MulAut.conj m) a}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], fun x => ?_,
      fun m hm => (ha.2.2 m hm).mul_right (hb.2.2 m hm)⟩
    simpa [mul_assoc] using L.mul_mem (ha.2.1 (b x)) (hb.2.1 x)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => ?_, fun x => ?_, fun m hm => (ha.2.2 m hm).inv_right⟩
    · rw [← ha.1 x hx, MulAut.inv_apply_self, ha.1 x hx]
    · simpa using L.inv_mem (ha.2.1 (a⁻¹ x))
lemma shifts_elem (hM : IsElemAb p M) (hlm : L ≤ M) (hlk : L ≤ K) :
    IsElemAb p (shifts M K L) := by
  have act (a : MulAut P) (ha : a ∈ shifts M K L) (x y : P) (hy : y * x⁻¹ ∈ L) :
      a y = (y * x⁻¹) * a x := by
    rw [← ha.1 _ (hlk hy), map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, act a ha x (b x) (hb.2.1 x),
      act b hb x (a x) (ha.2.1 x)]
    have h := hM.1 _ (hlm (hb.2.1 x)) _ (hlm (ha.2.1 x))
    simpa [mul_assoc] using congrArg (fun z => z * x) h
  · intro a ha
    apply MulEquiv.ext
    intro x
    have iter (n : ℕ) : (a ^ n) x = (a x * x⁻¹) ^ n * x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, ha.1 _ (hlk (ha.2.1 x)),
          pow_succ, mul_assoc, inv_mul_cancel_right]
    rw [iter, hM.2 _ (hlm (ha.2.1 x)), one_mul, MulAut.one_apply]
def FixesCharacters (A : Subgroup (MulAut P)) : Prop :=
  ∀ (B : Type) [CommGroup B] (f : P →* B), frattini P ≤ f.ker →
    ∀ a ∈ A, ∀ x, f (a x) = f x
lemma elem_range {G : Type} [Group G] {N : Subgroup Q} (f : M × N →* G) (hM : IsElemAb p M)
    (hN : IsElemAb p N) : IsElemAb p f.range := by
  constructor
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (Subtype.ext (hM.1 _ x.1.property _ y.1.property))
      (Subtype.ext (hN.1 _ x.2.property _ y.2.property)))
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, show x ^ p = 1 from Prod.ext
      (Subtype.ext (by simpa using hM.2 _ x.1.property))
      (Subtype.ext (by simpa using hN.2 _ x.2.property)), map_one]
lemma inner_product [Finite P] (hM : IsMaximum p M) (hlm : L ≤ M) (hlk : L ≤ K)
    (hφ : SLeFrat p P → L ≤ frattini P)
    (count : Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card (shifts M K L)) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  let D := shifts M K L
  let f := MulAut.conj.comp M.subtype
  let F : M × D →* MulAut P :=
    f.noncommCoprod D.subtype (fun m a => a.property.2.2 m m.property)
  have eq (u : F.ker) : MulAut.conj (u.val.1 : P) * u.val.2.val = 1 :=
    MonoidHom.mem_ker.mp u.property
  have mem (u : F.ker) : (u.val.1 : P) ∈ M ⊓ centralizer (K : Set P) := by
    refine ⟨u.val.1.property, mem_centralizer_iff.mpr fun x hx => ?_⟩
    have h := DFunLike.congr_fun (eq u) x
    rw [MulAut.mul_apply, u.val.2.property.1 x hx, MulAut.conj_apply, MulAut.one_apply] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hk : Nat.card F.ker ≤ Nat.card ↥(M ⊓ centralizer (K : Set P)) := by
    apply Nat.card_le_card_of_injective (fun u : F.ker =>
      (⟨u.val.1, mem u⟩ : ↥(M ⊓ centralizer (K : Set P))))
    intro u v huv
    have h : (u.val.1 : P) = (v.val.1 : P) :=
      congrArg (fun z : ↥(M ⊓ centralizer (K : Set P)) => z.val) huv
    refine Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext ?_))
    exact mul_left_cancel (show MulAut.conj (v.val.1 : P) * u.val.2.val =
      MulAut.conj (v.val.1 : P) * v.val.2.val by rw [eq v, ← h, eq u])
  refine ⟨F.range, elem_range F hM.1 (shifts_elem hM.1 hlm hlk), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := D))
    rw [← hM.2, ← Nat.card_prod, ← F.ker.index_mul_card, Subgroup.index_ker]
    exact Nat.mul_le_mul_left _ (hk.trans count)
  · intro hs B _ χ hχ a ha x
    obtain ⟨⟨m, b⟩, rfl⟩ := ha
    have hb := MonoidHom.mem_ker.mp (hχ (hφ hs (b.property.2.1 x)))
    rw [map_mul, map_inv, mul_inv_eq_one] at hb
    change χ ((m : P) * b.val x * (m : P)⁻¹) = χ x
    rw [map_mul, map_mul, map_inv, hb, mul_comm (χ m.val), mul_assoc, mul_inv_cancel, mul_one]
abbrev Line (p : ℕ) := Multiplicative (ZMod p)
theorem primeQuotient {G H : Type} [Group G] [Group H] [Finite G] [Nontrivial G]
    [hp : Fact p.Prime] (hg : IsPGroup p G) (hh : Nat.card H = p) :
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
lemma character_onto [Fact p.Prime] {G : Type} [Group G] {f : G →* Line p}
    (h : f ≠ 1) : Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 1 := by
    by_contra! hh
    exact h (MonoidHom.ext hh)
  intro y
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (show Nat.card (Line p) = p from Nat.card_zmod _) hx (g' := y))
  exact ⟨x ^ m, by rw [map_zpow, hm]⟩
lemma invariant_character [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ f : N →* Line p, Function.Surjective f ∧ (∀ x : N, x.val ∈ L → f x = 1) ∧
      (∀ g : P, ∀ x : N, f (MulAut.conjNormal g x) = f x) := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Subgroup (N →* Line p) :=
    { carrier := {f | ∀ x : N, x.val ∈ L → f x = 1}
      one_mem' := fun _ _ => rfl
      mul_mem' := by intro f g hf hg x hx; rw [MonoidHom.mul_apply, hf x hx, hg x hx, one_mul]
      inv_mem' := by intro f hf x hx; rw [MonoidHom.inv_apply, hf x hx, inv_one] }
  have : Finite (N →* Line p) :=
    Finite.of_injective (fun f : N →* Line p => (f : N → Line p)) DFunLike.coe_injective
  have : Nontrivial (N ⧸ L.subgroupOf N) := not_subsingleton_iff_nontrivial.mp fun h =>
    hlt.not_ge (subgroupOf_eq_top.mp (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  obtain ⟨v, hv⟩ := primeQuotient ((hP.to_subgroup N).to_quotient (L.subgroupOf N)) hc
  let u := v.comp (QuotientGroup.mk' (L.subgroupOf N))
  have hu : u ∈ A := by
    intro x hx
    change v (QuotientGroup.mk x) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr (show x ∈ L.subgroupOf N from hx), map_one]
  have : Nontrivial A := by
    obtain ⟨y, hy⟩ := exists_ne (1 : Line p)
    obtain ⟨x, rfl⟩ := (hv.comp (QuotientGroup.mk'_surjective (L.subgroupOf N))) y
    exact ⟨⟨u, hu⟩, 1, fun h => hy (congrArg (fun f : A => f.val x) h)⟩
  have ha : IsPGroup p A := by
    intro f
    refine ⟨1, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change (f.val ^ p ^ 1) x = 1
    rw [pow_one, MonoidHom.pow_apply]
    simpa only [hc] using (show f.val x ^ Nat.card (Line p) = 1 from pow_card_eq_one')
  obtain ⟨n, hn, hcard⟩ := ha.nontrivial_iff_card.mp inferInstance
  let : MulAction P A :=
    { smul := fun g f => ⟨f.val.comp (MulAut.conjNormal (H := N) g⁻¹).toMonoidHom,
        fun x hx => f.property (MulAut.conjNormal g⁻¹ x)
          (Subgroup.Normal.conj_mem inferInstance _ hx g⁻¹)⟩
      one_smul := by
        intro f
        exact Subtype.ext (MonoidHom.ext fun x => congrArg f.val
          (show MulAut.conjNormal (1 : P)⁻¹ x = x by simp))
      mul_smul := by
        intro g h f
        exact Subtype.ext (MonoidHom.ext fun x => congrArg f.val
          (show MulAut.conjNormal (g*h)⁻¹ x = MulAut.conjNormal h⁻¹ (MulAut.conjNormal g⁻¹ x)
            by rw [mul_inv_rev, map_mul, MulAut.mul_apply])) }
  obtain ⟨f, hf, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (hcard.symm ▸ dvd_pow_self p hn.ne') (a := 1) (fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl))
  refine ⟨f.val, character_onto (fun h => hne (Subtype.ext h.symm)), f.property, ?_⟩
  intro g x
  have eq : f.val (MulAut.conjNormal (g⁻¹)⁻¹ x) = f.val x :=
    congrArg (fun u : A => u.val x) (hf g⁻¹)
  rwa [inv_inv] at eq
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [N.Normal] [L.Normal] (hlt : L < N) :
    ∃ K : Subgroup P, L ≤ K ∧ K < N ∧ K.Normal ∧ Nat.card N = p * Nat.card K := by
  obtain ⟨f, honto, hL, hf⟩ := invariant_character hp hP hlt
  let K := f.ker.map N.subtype
  have hk : K ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  have he : Nat.card N = p * Nat.card K := by
    rw [← f.ker.index_mul_card, index_ker, MonoidHom.range_eq_top.mpr honto,
      card_top, hc, show Nat.card K = Nat.card f.ker from card_map_of_injective N.subtype_injective]
  refine ⟨K, fun x hx => ⟨⟨x, hlt.le hx⟩, hL _ hx, rfl⟩, lt_of_le_of_ne hk ?_, ?_, he⟩
  · intro h
    rw [h] at he
    exact (lt_mul_of_one_lt_left Nat.card_pos hp.one_lt).ne he
  · constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, MonoidHom.mem_ker.mpr ?_, rfl⟩
    exact (hf g x).trans (MonoidHom.mem_ker.mp hx)
lemma span_of_prime_index [Finite P] (hp : p.Prime) (hmn : M ≤ N) (hkn : K ≤ N)
    (hc : Nat.card N = p * Nat.card K) (hne : ¬ M ≤ K) : M ⊔ K = N := by
  have hle := sup_le hmn hkn
  obtain ⟨b, hb⟩ := card_dvd_of_le (show K ≤ M ⊔ K from le_sup_right)
  obtain ⟨d, hd⟩ := card_dvd_of_le hle
  have hbd : p = b * d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [← mul_assoc, ← hb, ← hd, hc, Nat.mul_comm]
  rcases (Nat.dvd_prime hp).mp (show b ∣ p from ⟨d, hbd⟩) with h | h
  · have heq : K = M ⊔ K := eq_of_le_of_card_ge le_sup_right (by rw [hb, h, mul_one])
    exact (hne (heq.symm ▸ le_sup_left)).elim
  · exact eq_of_le_of_card_ge hle (by rw [hb, h, hc, Nat.mul_comm])
lemma centralizer_bound (hM : IsElemAb p M) (h : M ⊔ K = N) :
    M ⊓ centralizer (K : Set P) ≤ M ⊓ centralizer (N : Set P) := by
  refine le_inf inf_le_left (le_centralizer_iff.mpr ?_)
  rw [← h, sup_le_iff]
  refine ⟨le_centralizer_iff.mpr ?_, le_centralizer_iff.mpr inf_le_right⟩
  exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1 y hy x hx.1
lemma central_part_normal [Finite P] (hp : p.Prime) (hM : IsMaximum p M) [N.Normal]
    (hmn : M ≤ N) : (M ⊓ centralizer (N : Set P)).Normal := by
  let T := M ⊓ centralizer (N : Set P)
  let Z := normalClosure (T : Set P)
  have hzn : Z ≤ N := normalClosure_le_normal (show T ≤ N from inf_le_left.trans hmn)
  have hzc : Z ≤ centralizer (N : Set P) :=
    normalClosure_le_normal (show T ≤ centralizer (N : Set P) from inf_le_right)
  have he : IsElemAb p Z := by
    have comm (x : P) (hx : x ∈ Z) (y : P) (hy : y ∈ Z) : Commute x y :=
      mem_centralizer_iff.mp (hzc hy) x (hzn hx)
    refine ⟨comm, ?_⟩
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      exact isConj_one_right.mp (hM.1.2 a ha.1 ▸ hax.pow p)
    | one => exact one_pow _
    | mul x y hx hy ix iy => rw [(comm x hx y hy).mul_pow, ix, iy, one_mul]
    | inv x _ ix => rw [inv_pow, ix, inv_one]
  have comm : ∀ m z, Commute (M.subtype m) (Z.subtype z) :=
    fun m z => mem_centralizer_iff.mp (hzc z.property) m (hmn m.property)
  have hsup := elem_range (M.subtype.noncommCoprod Z.subtype comm) hM.1 he
  rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype] at hsup
  have hem : M = M ⊔ Z := eq_of_le_of_card_ge le_sup_left
    (hM.2.symm ▸ card_bound hp hsup)
  have hz : T = Z := le_antisymm le_normalClosure
    (le_inf (show Z ≤ M by exact hem.symm ▸ le_sup_right) hzc)
  change T.Normal
  rw [hz]
  infer_instance
structure Layer (p e : ℕ) (M N K L : Subgroup P) : Prop where
  mN : M ≤ N
  kN : K ≤ N
  lK : L ≤ K
  lM : L ≤ M
  nNorm : N.Normal
  kNorm : K.Normal
  lNorm : L.Normal
  central : L ≤ centralizer (N : Set P)
  index : Nat.card N = p * Nat.card K
  extra : e = 0 ∨ (e = 1 ∧ N = M ∧ K = L ∧ M ⊓ center P ≤ L)
def Useful (p e : ℕ) (M N K L : Subgroup P) : Prop :=
  Layer p e M N K L ∧ (SLeFrat p P → L ≤ frattini P) ∧
    Nat.card ↥(M ⊓ centralizer (K : Set P)) ≤ Nat.card L * p ^ e
lemma layer_exists [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hM : IsMaximum p M) :
    ∃ (N K L : Subgroup P) (e : ℕ), Useful p e M N K L := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : M < ⊤ := lt_top_iff_ne_top.mpr fun h => hn
    ⟨⟨fun x y => hM.1.1 x (h.symm ▸ mem_top _) y (h.symm ▸ mem_top _)⟩⟩
  have hz : (M ⊓ center P).Normal := by
    simpa only [coe_top, centralizer_univ] using
      central_part_normal hp hM (N := ⊤) le_top
  have hs : SLeFrat p P → M ⊓ center P ≤ frattini P :=
    fun h x hx => h x hx.2 (hM.1.2 x hx.1)
  by_cases hc : M ≤ center P
  · have : M.Normal := inf_eq_left.mpr hc ▸ hz
    obtain ⟨K, hmk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP ht
    refine ⟨⊤, K, M, 0, ⟨le_top, hk.le, hmk, le_rfl, inferInstance, hkN, inferInstance,
      hc.trans (center_le_centralizer _), hindex, Or.inl rfl⟩, ?_, ?_⟩
    · exact fun h x hx => hs h ⟨hx, hc hx⟩
    · rw [pow_zero, mul_one]
      exact card_le_of_le inf_le_left
  by_cases hφ : SLeFrat p P → M ≤ frattini P
  · let N := normalClosure (M : Set P)
    have hmn : M ≤ N := le_normalClosure
    by_cases he : M = N
    · have : M.Normal := he.symm ▸ (inferInstance : N.Normal)
      have hlt : M ⊓ center P < M :=
        lt_of_le_of_ne inf_le_left (fun h => hc (inf_eq_left.mp h))
      obtain ⟨K, hsk, hk, hkN, hindex⟩ := invariant_hyperplane hp hP hlt
      refine ⟨M, K, K, 1, ⟨le_rfl, hk.le, le_rfl, hk.le, inferInstance, hkN, hkN,
        ?_, hindex, Or.inr ⟨rfl, rfl, rfl, hsk⟩⟩, fun h => hk.le.trans (hφ h), ?_⟩
      · exact fun x hx => mem_centralizer_iff.mpr fun y hy => hM.1.1 y hy x (hk.le hx)
      · rw [pow_one, Nat.mul_comm, ← hindex]
        exact card_le_of_le inf_le_left
    · let T := M ⊓ centralizer (N : Set P)
      have : T.Normal := central_part_normal hp hM hmn
      obtain ⟨K, htk, hk, hkN, hindex⟩ :=
        invariant_hyperplane hp hP (show T < N from lt_of_le_of_lt inf_le_left (lt_of_le_of_ne hmn he))
      have hmk : ¬ M ≤ K := fun h => hk.not_ge (normalClosure_le_normal h)
      refine ⟨N, K, T, 0, ⟨hmn, hk.le, htk, inf_le_left, inferInstance, hkN,
        inferInstance, inf_le_right, hindex, Or.inl rfl⟩, fun h => inf_le_left.trans (hφ h), ?_⟩
      rw [pow_zero, mul_one]
      exact card_le_of_le (centralizer_bound hM.1 (span_of_prime_index hp hmn hk.le hindex hmk))
  · obtain ⟨hS, hm⟩ := Classical.not_imp.mp hφ
    obtain ⟨x, hx, hxφ⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ frattini P from hm)
    have hex : ∃ K : Subgroup P, IsCoatom K ∧ x ∉ K := by
      by_contra h
      apply hxφ
      refine mem_iInf.mpr fun K => mem_iInf.mpr fun hK => ?_
      by_contra hxK
      exact h ⟨K, hK, hxK⟩
    obtain ⟨K, hk, hxk⟩ := hex
    have : K.Normal := ((Group.isNilpotent_of_finite_tfae (G := P)).out 0 2 rfl rfl).mp
      hP.isNilpotent K hk
    obtain ⟨J, hkj, hj, _, hindex⟩ := invariant_hyperplane hp hP (lt_top_iff_ne_top.mpr hk.1)
    have h : K = J := hkj.eq_or_lt.resolve_right fun h => hj.ne (hk.2 J h)
    subst J
    have hgen : M ⊔ K = ⊤ := hk.2 _ ⟨le_sup_right, fun h => hxk (h (mem_sup_left hx))⟩
    refine ⟨⊤, K, M ⊓ center P, 0, ⟨le_top, le_top, (hs hS).trans (frattini_le_coatom hk),
      inf_le_left, inferInstance, inferInstance, hz, inf_le_right.trans (center_le_centralizer _),
      hindex, Or.inl rfl⟩, hs, ?_⟩
    rw [pow_zero, mul_one]
    apply card_le_of_le
    simpa only [coe_top, centralizer_univ] using centralizer_bound hM.1 hgen
variable {W V : Type} [Group W] [Group V] {e : ℕ}
def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)
def Enhanced (ρ : W →* MulAut V) (β : W → W → ZMod p) : Prop :=
  ∃ (c : W → V) (a : W → W → V),
    (∀ x y, c (x * y) = c x * ρ x (c y)) ∧
    (¬ ∃ u : V, ∀ x, c x * u = ρ x u) ∧
    ∀ x y z, a (x * y) z * a x y = ρ x (a y z) * a x (y * z) * c x ^ (β y z).val
def Solutions (ρ : W →* MulAut V) (β : W → W → ZMod p) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) = z.1 ^ (β x y).val * z.2 (x * y)}
structure Coordinates (M K : Subgroup P) (q : P →* W) (ρ : W →* MulAut L)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  onto : Function.Surjective q
  trivial : M ≤ q.ker
  zero : ∀ x ∈ K, q x = 1 ∧ coord x = 0
  unit : ∃ x, q x = 1 ∧ coord x = 1
  action : ∀ x (l : L), (ρ (q x) l : P) = x * l * x⁻¹
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)
lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs
lemma enhanced_of_module [Fact p.Prime] {A : Type} [CommGroup A]
    (i : V →* A) (hi : Function.Injective i) (f : A →* Line p)
    (hk : ∀ a, f a = 1 ↔ ∃ u, i u = a) (v : A) (hv : (f v).toAdd = 1) (hpv : v^p = 1)
    (ρ : W →* MulAut V) (π : W →* MulAut A)
    (he : ∀ x u, i (ρ x u) = π x (i u)) (hf : ∀ x a, f (π x a) = f a)
    (hfix : ∀ a, (∀ x, π x a = a) → f a = 1)
    (α : W → W → A) (β : W → W → ZMod p)
    (hα : ∀ x y z, α x y * α (x*y) z = π x (α y z) * α x (y*z))
    (hβ : ScalarClass β) (hfβ : ∀ x y, (f (α x y)).toAdd = β x y) :
    Enhanced ρ β := by
  have hexc (x : W) : ∃ c, i c * v = π x v := by
    obtain ⟨c, hc⟩ := (hk (π x v / v)).mp (by rw [map_div, hf, div_self'])
    exact ⟨c, by rw [hc, div_mul_cancel]⟩
  choose c hc using hexc
  have hexa (x y : W) : ∃ a, i a * v ^ (β x y).val = α x y := by
    have hz : f (α x y / v ^ (β x y).val) = 1 := by
      rw [map_div, map_pow, div_eq_one]
      apply Multiplicative.ext
      rw [hfβ, toAdd_pow, hv, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := (hk _).mp hz
    exact ⟨a, by rw [ha, div_mul_cancel]⟩
  choose a ha using hexa
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro x y
    apply hi
    apply mul_right_cancel (b := v)
    rw [hc, map_mul π, MulAut.mul_apply, ← hc y, map_mul, ← hc x, map_mul i, he]
    ac_rfl
  · rintro ⟨u,hu⟩
    have hz : f (v / i u) = 1 := hfix _ (fun x => by
      rw [map_div, ← hc, ← he, ← hu, map_mul, mul_div_mul_left_eq_div])
    rw [map_div, (hk _).mpr ⟨u, rfl⟩, div_one] at hz
    rw [hz, toAdd_one] at hv
    exact zero_ne_one hv
  · intro x y z
    apply hi
    have hsc := congrArg (fun t : ZMod p => v ^ t.val) (hβ.2 x y z)
    rw [scalar_add hpv, scalar_add hpv] at hsc
    have h := hα x y z
    rw [← ha, ← ha, ← ha, ← ha, map_mul, map_pow, ← hc, mul_pow] at h
    rw [map_mul, map_mul, map_mul, he, map_pow]
    apply mul_right_cancel (b := v ^ (β x y).val * v ^ (β (x*y) z).val)
    have shuffle (a b c d e : A) : a * (b * c) * (d * e) = a * d * b * (c * e) := by ac_rfl
    exact (show _ = i (a x y) * v ^ (β x y).val *
      (i (a (x*y) z) * v ^ (β (x*y) z).val) by ac_rfl).trans
      (h.trans (by rw [hsc]; exact shuffle _ _ _ _ _))
set_option maxHeartbeats 600000 in
lemma extension_coordinates [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsElemAb p M) (d : Layer p e M N K L) :
    letI := d.nNorm
    ∃ (ρ : (P ⧸ N) →* MulAut L) (β : (P ⧸ N) → (P ⧸ N) → ZMod p) (coord : P → ZMod p),
      Coordinates M K (QuotientGroup.mk' N) ρ β coord ∧ ScalarClass β ∧
        (e = 1 → Enhanced ρ β) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn := d.nNorm
  have hk := d.kNorm
  have hl := d.lNorm
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have qone (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have hlt : K < N := lt_of_le_of_ne d.kN fun h =>
    (lt_mul_of_one_lt_left (Nat.card_pos (α := K)) hp.one_lt).ne
      ((congrArg (fun T : Subgroup P => Nat.card T) h).trans d.index)
  obtain ⟨f,honto,hf,hconj⟩ := invariant_character hp hP hlt
  have hker : K.subgroupOf N = f.ker := by
    apply eq_of_le_of_card_ge (fun x hx => hf x hx)
    rw [Nat.card_congr (subgroupOfEquivOfLe d.kN).toEquiv]
    have h := f.ker.index_mul_card
    rw [index_ker, MonoidHom.range_eq_top.mpr honto, card_top,
      show Nat.card (Line p) = p from Nat.card_zmod _, d.index] at h
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h).le
  obtain ⟨v,hv⟩ := honto (Multiplicative.ofAdd 1)
  have hex (w : P ⧸ N) : ∃ g, q g = w ∧ (w = 1 → g = 1) := by
    by_cases hw : w = 1
    · exact ⟨1,(map_one q).trans hw.symm, fun _ => rfl⟩
    obtain ⟨g,hg⟩ := hq w
    exact ⟨g,hg,fun h => (hw h).elim⟩
  choose t ht h1 using hex
  have ht1 := h1 1 rfl
  let α (x y : P ⧸ N) : N := ⟨t x * t y * (t (x*y))⁻¹, (qone _).mp (by
    rw [map_mul, map_mul, map_inv, ht, ht, ht, mul_inv_cancel])⟩
  have hα (x y z) : α x y * α (x*y) z =
      MulAut.conjNormal (t x) (α y z) * α x (y*z) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, α, MulAut.conjNormal_apply, mul_assoc]
    group
  let β (x y) := (f (α x y)).toAdd
  have hb : ScalarClass β := by
    constructor
    · intro x
      have hleft : α 1 x = 1 := Subtype.ext (by simp [α,ht1])
      have hright : α x 1 = 1 := Subtype.ext (by simp [α,ht1])
      simp [β, hleft, hright]
    · intro x y z
      have h := congrArg f (hα x y z)
      rw [map_mul, map_mul, hconj] at h
      exact congrArg Multiplicative.toAdd h
  have hact : N ≤ (MulAut.conjNormal (H := L) : P →* MulAut L).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro u
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
      (mem_centralizer_iff.mp (d.central u.property) x hx))
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) hact
  have hr (x) : ρ x = MulAut.conjNormal (H := L) (t x) :=
    congrArg ρ (ht x).symm
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (qone _).mp (by
    rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x) := (f (n x)).toAdd
  have nc (x : N) : n x = x := Subtype.ext (by simp [n,(qone _).mpr x.property,ht1])
  refine ⟨ρ, β, coord, ⟨hq, fun x hx => (qone _).mpr (d.mN hx), ?_,
    ⟨v, (qone _).mpr v.property, by simp [coord, nc, hv]⟩, fun _ _ => rfl, ?_⟩, hb, ?_⟩
  · intro x hx
    have hx' := (qone _).mpr (d.kN hx)
    refine ⟨hx', toAdd_eq_zero.mpr (hf _ ?_)⟩
    simpa [n,hx',ht1] using hx
  · intro x y
    have he : n (x*y) = n x * MulAut.conjNormal (t (q x)) (n y) * α (q x) (q y) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, n, MulAut.conjNormal_apply, α, map_mul]
      group
    simp only [coord, β, he, map_mul, hconj, toAdd_mul]
    rfl
  · intro h
    obtain ⟨_,hne,hke,hs⟩ := d.extra.resolve_left (by omega)
    have hcomm (x y : N) : x*y = y*x := Subtype.ext (hM.1 _ (hne ▸ x.property) _ (hne ▸ y.property))
    let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
    let i := inclusion (d.lK.trans d.kN)
    have hker' (a : N) : f a = 1 ↔ ∃ u, i u = a := by
      rw [← MonoidHom.mem_ker, ← hker]
      constructor
      · intro ha
        exact ⟨⟨a,hke ▸ (show a.val ∈ K from ha)⟩,rfl⟩
      · rintro ⟨u,rfl⟩
        exact d.lK u.property
    have ha : N ≤ (MulAut.conjNormal (H := N) : P →* MulAut N).ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr
        (congrArg Subtype.val (hcomm ⟨x,hx⟩ a)))
    let π := QuotientGroup.lift N (MulAut.conjNormal (H := N)) ha
    have hπ (x) : π x = MulAut.conjNormal (H := N) (t x) :=
      congrArg π (ht x).symm
    have hfix (a : N) (hfa : ∀ x, π x a = a) : f a = 1 := by
      apply hf
      apply (hs.trans d.lK)
      refine ⟨hne ▸ a.property, mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp ?_⟩
      exact congrArg Subtype.val (hfa (q g))
    refine enhanced_of_module i (inclusion_injective _) f hker' v
      (congrArg Multiplicative.toAdd hv) (Subtype.ext (by simpa using hM.2 _ (hne ▸ v.property)))
      ρ π ?_ ?_ hfix α β ?_ hb (fun _ _ => rfl)
    · intro x u
      rw [hr, hπ]
      rfl
    · intro x a
      rw [hπ, hconj]
    · intro x y z
      rw [hπ, hα]
lemma cocycle_shift (hlk : L ≤ K) (c : P → L) (hK : ∀ x ∈ K, c x = 1)
    (hM : ∀ m ∈ M, (c m : P) ∈ center P)
    (h : ∀ x y, (c (x * y) : P) = (c x : P) * (x * (c y : P) * x⁻¹)) :
    ∃ a : shifts M K L, ∀ x, a.val x = (c x : P) * x := by
  have fix (l : L) (x : P) : (c ((l : P) * x) : P) * ((l : P) * x) = l * ((c x : P) * x) := by
    rw [h, hK _ (hlk l.property), Subgroup.coe_one, one_mul]
    group
  let a : MulAut P :=
    { toFun := fun x => (c x : P) * x
      invFun := fun x => (c x : P)⁻¹ * x
      left_inv := by
        intro x
        have hc : (c ((c x : P) * x) : P) = (c x : P) * c x * (c x : P)⁻¹ := by
          rw [h, hK _ (hlk (c x).property), Subgroup.coe_one, one_mul]
        dsimp only
        rw [hc]
        group
      right_inv := by
        intro x
        simpa using fix (c x)⁻¹ x
      map_mul' := by
        intro x y
        rw [h]
        group }
  refine ⟨⟨a, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    change (c x : P) * x = x
    rw [hK x hx, Subgroup.coe_one, one_mul]
  · intro x
    change (c x : P) * x * x⁻¹ ∈ L
    rw [mul_inv_cancel_right]
    exact (c x).property
  · intro m hm
    change MulAut.conj m * a = a * MulAut.conj m
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, show a m = (c m : P) * m from rfl, mul_inv_rev, ← mul_assoc _ m⁻¹,
      mul_assoc (c m : P) m, mul_assoc (c m : P) (m * a x),
      ← mem_center_iff.mp (hM m hm) _, mul_inv_cancel_right]
lemma solutions_bound [Finite P] [Finite W] (hp : p.Prime) (hM : IsElemAb p M)
    (hlm : L ≤ M) (hlk : L ≤ K) {q : P →* W} {ρ : W →* MulAut L}
    {β : W → W → ZMod p} {coord : P → ZMod p} (hc : Coordinates M K q ρ β coord) :
    Nat.card (Solutions ρ β) ≤ Nat.card (shifts M K L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let c (z : Solutions ρ β) (x : P) := z.val.1 ^ (coord x).val * z.val.2 (q x)
  have build (z : Solutions ρ β) : ∃ a : shifts M K L, ∀ x, a.val x = (c z x : P) * x := by
    apply cocycle_shift hlk
    · intro x hx
      obtain ⟨hq, hcoord⟩ := hc.zero x hx
      simp [c, hq, hcoord, z.property.2.1]
    · intro m hm
      have hs : (z.val.1 : P) ∈ center P := by
        refine mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp ?_
        rw [← hc.action, z.property.1]
      simp only [c, MonoidHom.mem_ker.mp (hc.trivial hm), z.property.2.1, mul_one,
        Subgroup.coe_pow]
      exact (center P).pow_mem hs _
    · intro x y
      rw [← hc.action, ← Subgroup.coe_mul]
      apply congrArg Subtype.val
      have hs : z.val.1 ^ p = 1 := Subtype.ext (by simpa using hM.2 _ (hlm z.val.1.property))
      have comm (u v : L) : u * v = v * u :=
        Subtype.ext (hM.1 _ (hlm u.property) _ (hlm v.property))
      dsimp only [c]
      rw [hc.factor, scalar_add hs, scalar_add hs, map_mul q, map_mul (ρ (q x)),
        map_pow, z.property.1, mul_assoc, ← z.property.2.2]
      exact (show Commute (z.val.1 ^ (coord y).val) (z.val.2 (q x)) from
        comm _ _).mul_mul_mul_comm _ _
  choose a ha using build
  apply Nat.card_le_card_of_injective a
  intro z z' he
  have heq (x : P) : c z x = c z' x := by
    exact Subtype.ext (mul_right_cancel ((ha z x).symm.trans (by rw [he, ha])))
  obtain ⟨x, hx, hcoord⟩ := hc.unit
  have hs : z.val.1 = z'.val.1 := by
    simpa [c, hcoord, hx, z.property.2.1, z'.property.2.1, ZMod.val_one'' hp.ne_one] using heq x
  refine Subtype.ext (Prod.ext hs (funext fun w => ?_))
  obtain ⟨y, rfl⟩ := hc.onto w
  simpa [c, hs] using heq y
abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}
noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)
noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))
structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0
structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  constants : ∀ z, ∃ v, conv B v = fun _ => z
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Linear
variable {k X Y Z : Type} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [Finite X] [Finite Y]
lemma rank_test (D : X →ₗ[k] Y) (B : Y →ₗ[k] Z) (C : X →ₗ[k] Z)
    (hi : Function.Injective C) (hzero : ∀ x, B (D x) = 0)
    (hl : ∀ x, D x = 0 → C x ∈ LinearMap.range B) :
    Module.finrank k X ≤ Module.finrank k Y ∧
      (Module.finrank k X = Module.finrank k Y →
        (∀ y, B y = 0 → ∃ x, D x = y) ∧ (∀ x, C x ∈ LinearMap.range B → D x = 0)) := by
  let T := C.comp (LinearMap.ker D).subtype
  have ht : LinearMap.range T ≤ LinearMap.range B := by
    rintro _ ⟨x,rfl⟩
    exact hl _ x.property
  have hd : LinearMap.range D ≤ LinearMap.ker B := by
    rintro _ ⟨x,rfl⟩
    exact hzero x
  have eq := LinearMap.finrank_range_of_inj (f := T) (hi.comp Subtype.val_injective)
  have h₁ := Submodule.finrank_mono ht
  have h₂ := Submodule.finrank_mono hd
  have h₃ := D.finrank_range_add_finrank_ker
  have h₄ := B.finrank_range_add_finrank_ker
  refine ⟨by omega, fun he => ?_⟩
  have et := Submodule.eq_of_le_of_finrank_eq ht (by omega)
  have ed := Submodule.eq_of_le_of_finrank_eq hd (by omega)
  constructor
  · intro y hy
    change y ∈ LinearMap.range D
    rw [ed]
    exact hy
  · intro x hx
    rw [← et] at hx
    obtain ⟨u,hu⟩ := hx
    rw [← show u.val = x from hi hu]
    exact u.property
end Linear
noncomputable def con (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' := by intro x y; funext t; simp [conv, Finset.sum_add_distrib]
  map_smul' := by intro a x; funext t; simp [conv, Finset.smul_sum]
noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) := ∑ a, β a t • D a (u (a*t))
noncomputable def firstOrder (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : (W → Col p r) →ₗ[ZMod p] (W → Col p j) where
  toFun u t := ∑ b, ∑ a, β a b • B b (D a (u (a*(b*t))))
  map_add' := by intro x y; funext t; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext t
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _
lemma firstOrder_eq (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    firstOrder β D B u = twist β B (conv D u) + conv B (twist β D u) := by
  funext t
  have hz := congrFun (hc.zero (fun a => β a t • u (a * t))) 1
  simp only [conv, mul_one, map_sum, map_smul, Pi.zero_apply, mul_assoc] at hz
  rw [Pi.add_apply, ← sub_zero (_ + _), ← hz]
  simp only [firstOrder, LinearMap.coe_mk, AddHom.coe_mk, twist, conv,
    map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← add_smul, ← sub_smul, ← hβ.2, add_sub_cancel_right]
omit [Fintype W] in
lemma fixed_kernel [Fact p.Prime] (hW : IsPGroup p W) {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] (π : W → X →ₗ[ZMod p] X)
    (h1 : ∀ x, π 1 x = x) (hm : ∀ g h x, π (g*h) x = π g (π h x))
    (S : Submodule (ZMod p) X) (hs : ∀ g, ∀ x ∈ S, π g x ∈ S)
    (h : ∀ x ∈ S, (∀ g, π g x = x) → x = 0) : ∀ x ∈ S, x = 0 := by
  intro x hx
  by_contra hne
  have : Nontrivial S := ⟨⟨x, hx⟩, 0, fun e => hne (congrArg Subtype.val e)⟩
  let : MulAction W S :=
    { smul g x := ⟨π g x, hs g _ x.property⟩
      one_smul x := Subtype.ext (h1 _)
      mul_smul g h x := Subtype.ext (hm _ _ _) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hv0⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hd
    (a := 0) (fun g => Subtype.ext (map_zero (π g)))
  exact hv0 (Subtype.ext (h v v.property (fun g => congrArg Subtype.val (hv g))).symm)
omit [Fintype W] in
lemma embed_regular [Fact p.Prime] (hW : IsPGroup p W) {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] (π : W → X →ₗ[ZMod p] X)
    (h1 : ∀ x, π 1 x = x) (hm : ∀ g h x, π (g*h) x = π g (π h x)) :
    ∃ (r : ℕ) (i : X →ₗ[ZMod p] (W → Col p r)), Function.Injective i ∧
      (∀ z, ∃ x, i x = fun _ => z) ∧ (∀ g x t, i (π g x) t = i x (t*g)) := by
  let S : Submodule (ZMod p) X :=
    { carrier := {x | ∀ g, π g x = x}
      zero_mem' := fun g => map_zero _
      add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
      smul_mem' := fun a x hx g => by rw [map_smul, hx g] }
  let r := Module.finrank (ZMod p) S
  let e : S ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) S).equivFun
  obtain ⟨b, hb⟩ := e.toLinearMap.exists_extend
  have bs (x : S) : b x = e x := DFunLike.congr_fun hb x
  let i : X →ₗ[ZMod p] (W → Col p r) := LinearMap.pi fun t => b.comp (π t)
  have eq (g : W) (x : X) (t : W) : i (π g x) t = i x (t*g) :=
    congrArg b (hm t g x).symm
  refine ⟨r, i, (injective_iff_map_eq_zero i).mpr ?_, ?_, eq⟩
  · refine fixed_kernel hW π h1 hm (LinearMap.ker i) ?_ ?_
    · intro g x hx
      exact LinearMap.mem_ker.mpr (funext fun t =>
        (eq g x t).trans (congrFun (LinearMap.mem_ker.mp hx) (t*g)))
    · intro x hx hf
      have hz : b (π 1 x) = 0 := congrFun (LinearMap.mem_ker.mp hx) 1
      rw [h1] at hz
      exact congrArg Subtype.val (e.injective (show e ⟨x,hf⟩ = e 0 by
        rw [← bs, map_zero]; exact hz))
  · intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    exact ⟨x, funext fun t => (congrArg b (x.property t)).trans (bs x)⟩
lemma next_regular [Fact p.Prime] (hW : IsPGroup p W)
    (S : Submodule (ZMod p) (W → Col p r))
    (hs : ∀ x, ∀ u ∈ S, (fun t => u (t*x)) ∈ S) (hc : ∀ z, (fun _ => z) ∈ S) :
    ∃ (h : ℕ) (D : Coeff W p r h), (∀ z, ∑ a, D a z = 0) ∧
      (∀ u, conv D u = 0 ↔ u ∈ S) ∧ (∀ z, ∃ u, conv D u = fun _ => z) := by
  classical
  let π (x : W) : (W → Col p r) →ₗ[ZMod p] (W → Col p r) :=
    { toFun := fun u t => u (t*x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let σ (x : W) := S.mapQ S (π x) (fun u hu => hs x u hu)
  have h1 (u) : σ 1 u = u := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show π 1 v = v from funext fun t => congrArg v (mul_one t))
  have hm (g h u) : σ (g*h) u = σ g (σ h u) := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show π (g*h) v = π g (π h v) from
      funext fun t => congrArg v (mul_assoc t g h).symm)
  obtain ⟨h,i,hi,hconst,he⟩ := embed_regular hW σ h1 hm
  let b : (W → Col p r) →ₗ[ZMod p] Col p h :=
    (LinearMap.proj 1).comp (i.comp S.mkQ)
  let D : Coeff W p r h := fun a => b.comp (LinearMap.single _ (fun _ : W => Col p r) a)
  have hD (u) : conv D u = i (S.mkQ u) := by
    funext t
    change (∑ a, b (Pi.single a ((π t u) a))) = _
    rw [← map_sum, Finset.univ_sum_single]
    change i (σ t (S.mkQ u)) 1 = _
    rw [he, one_mul]
  have hk (u) : conv D u = 0 ↔ u ∈ S := by
    rw [hD, ← map_zero i, hi.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨h, D, fun z => ?_, hk, fun z => ?_⟩
  · exact congrFun ((hk _).mpr (hc z)) 1
  · obtain ⟨v,hv⟩ := hconst z
    obtain ⟨u,rfl⟩ := S.mkQ_surjective v
    exact ⟨u,(hD u).trans hv⟩
lemma regular_resolution_linear {V : Type} [CommGroup V] [Finite V]
    [Fact p.Prime] [Module (ZMod p) (Additive V)] (hW : IsPGroup p W) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  let π (x : W) : Additive V →ₗ[ZMod p] Additive V :=
    ((ρ x).toMonoidHom.toAdditive).toZModLinearMap p
  have h1 (u : Additive V) : π 1 u = u := congrArg Additive.ofMul
    (show ρ 1 u.toMul = u.toMul by rw [map_one, MulAut.one_apply])
  have hm (x y : W) (u : Additive V) : π (x*y) u = π x (π y u) :=
    congrArg Additive.ofMul (DFunLike.congr_fun (map_mul ρ x y) u.toMul)
  obtain ⟨r,i,hi,hconst,heq⟩ := embed_regular hW π h1 hm
  obtain ⟨h,D,hD,hd,hcD⟩ := next_regular hW (LinearMap.range i) (by
    rintro x _ ⟨u,rfl⟩
    exact ⟨π x u, funext (heq x u)⟩) hconst
  obtain ⟨j,B,hB,hb,hcB⟩ := next_regular hW (LinearMap.range (con D)) (by
    rintro x _ ⟨u,rfl⟩
    refine ⟨fun t => u (t*x), funext fun t => ?_⟩
    simp [con, conv, mul_assoc]) hcD
  refine ⟨r,h,j,D,B,fun v => i (Additive.ofMul v),
    ⟨⟨hD,hB,fun u => (hb _).mpr ⟨u,rfl⟩⟩,hcB,fun v hv => (hb v).mp hv,?_,?_,?_,?_⟩⟩
  · intro u
    rw [hd]
    exact ⟨fun ⟨v,hv⟩ => ⟨v.toMul,hv⟩, fun ⟨v,hv⟩ => ⟨Additive.ofMul v,hv⟩⟩
  · exact fun x y h => congrArg Additive.toMul (hi h)
  · exact fun u v t => congrFun (map_add i (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x v t => heq x (Additive.ofMul v) t
lemma regular_resolution {V : Type} [CommGroup V] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive V) :=
    AddCommGroup.zmodModule (fun v => congrArg Additive.ofMul (he v.toMul))
  exact regular_resolution_linear hW ρ
lemma firstOrder_inj [Fact p.Prime] (hW : IsPGroup p W)
    {X : Type} [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (s : X →ₗ[ZMod p] Col p r) (hi : Function.Injective ((obstruction β D B).comp s))
    (C : (W → X) →ₗ[ZMod p] (W → Col p j))
    (he : ∀ u, C u = firstOrder β D B (fun t => s (u t))) : Function.Injective C := by
  let π (x : W) : (W → X) →ₗ[ZMod p] (W → X) :=
    { toFun := fun u t => u (t*x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply (injective_iff_map_eq_zero C).mpr
  refine fixed_kernel hW π (fun u => funext fun t => congrArg u (mul_one t))
    (fun g h u => funext fun t => congrArg u (mul_assoc t g h).symm)
    (LinearMap.ker C) ?_ ?_
  · intro g u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have hz := congrFun (LinearMap.mem_ker.mp hu) (t*g)
    simpa [he, firstOrder, π, mul_assoc] using hz
  · intro u hu hfix
    have hv (t : W) : u t = u 1 := by simpa [π] using congrFun (hfix t) 1
    have hz := congrFun (LinearMap.mem_ker.mp hu) 1
    have h0 : ((obstruction β D B).comp s) (u 1) = 0 := by
      simpa only [he, firstOrder, LinearMap.coe_mk, AddHom.coe_mk, hv, Pi.zero_apply,
        obstruction, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using hz
    exact funext fun t => (hv t).trans (hi (h0.trans (map_zero _).symm))
def Boundary (β : W → W → ZMod p) (s : Col p r) (f : W → W → Col p r) : Prop :=
  ∀ x y t, f x t + f y (t * x) - f (x * y) t = β x y • s
lemma boundary_twist (hs : ∀ z, ∃ v, conv D v = fun _ => z) {s : Col p r} {f : W → W → Col p r}
    (hf : Boundary β s f) (hD : ∀ x, conv D (f x) = 0) :
    twist β D (fun _ => s) ∈ LinearMap.range (con D) := by
  let u (x : W) := f x 1
  have step (b : W) : (∑ a, β a b • D a s) = conv D u 1 - conv D u b := by
    have eq (a : W) : β a b • D a s = D a (u a) + D a (f b a) - D a (u (a * b)) := by
      have hh := hf a b 1
      rw [one_mul] at hh
      simp only [← map_smul, ← hh, map_sub, map_add, u]
    have hz := congrFun (hD b) 1
    simp only [conv, mul_one, Pi.zero_apply] at hz
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz, add_zero, conv, mul_one]
  obtain ⟨v, hv⟩ := hs (conv D u 1)
  refine ⟨v-u, ?_⟩
  rw [map_sub]
  exact funext fun t => (congrArg (· - conv D u t) (congrFun hv t)).trans (step t).symm
variable {ι : V → W → Col p r}
lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
lemma conv_equation (D : Coeff W p r h) (f g l v : W → Col p r) (x t : W)
    (he : ∀ a, f a + g (a * x) - l a = v a) :
    conv D f t + conv D g (t * x) - conv D l t = conv D v t := by
  simp only [conv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← map_add,
    ← map_sub, ← mul_assoc, he]
lemma enhanced_witness [NeZero p] (R : Resolution ρ D B ι) (he : Enhanced ρ β) :
    ∃ (b : Col p h) (f : W → W → Col p r), b ≠ 0 ∧ Boundary β b (fun x => conv D (f x)) := by
  obtain ⟨c, a, hc, hnon, ha⟩ := he
  let u (x : W) := ι (c x) 1
  have hu (t x : W) : u (t * x) = u t + ι (c x) t := by
    dsimp only [u]
    rw [hc, R.mul, R.equivariant, one_mul]
  have hconst (t : W) : conv D u t = conv D u 1 := by
    have hzero := R.vanish (c t) 1
    simp only [conv, mul_one] at hzero
    simp only [conv, mul_one, hu, map_add, Finset.sum_add_distrib, hzero, add_zero]
  let f (x t : W) := ι (a t x) 1
  refine ⟨conv D u 1, f, ?_, ?_⟩
  · intro hb
    obtain ⟨l, hl⟩ := (R.exactD u).mp (funext fun t => (hconst t).trans hb)
    refine hnon ⟨l, fun x => R.inj (funext fun t => ?_)⟩
    rw [R.mul, R.equivariant, hl, hu, add_comm]
  · intro x y t
    let v (z : W) := ι (a x y) z + β x y • u z
    have eq (z : W) : f x z + f y (z * x) - f (x * y) z = v z := by
      have hh := congrArg (fun l => ι l 1) (ha z x y)
      rw [R.mul, R.mul, R.mul, R.equivariant, one_mul, R.power] at hh
      dsimp only [f, v, u]
      rw [add_comm, hh]
      abel
    rw [conv_equation D _ _ _ v x t eq, ← hconst t]
    have hz := R.vanish (a x y) t
    simp only [conv] at hz
    simp only [conv, v, map_add, map_smul, Finset.sum_add_distrib, hz, zero_add,
      Finset.smul_sum]
lemma obstruction_bound (hp : p.Prime) (hW : IsPGroup p W)
    (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    obsRank β D B + e ≤ h := by
  have : Fact p.Prime := ⟨hp⟩
  let U := obstruction β D B
  let X := LinearMap.range U
  obtain ⟨s, hs⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hs' (x : X) : U (s x) = x := congrArg Subtype.val (DFunLike.congr_fun hs x)
  have hi : Function.Injective (U.comp s) := fun x y h => Subtype.ext
    ((hs' x).symm.trans (h.trans (hs' y)))
  let S : (W → X) →ₗ[ZMod p] (W → Col p r) :=
    { toFun u t := s (u t)
      map_add' := fun u v => funext fun t => map_add s (u t) (v t)
      map_smul' := fun a u => funext fun t => map_smul s a (u t) }
  let C := (firstOrder β D B).comp S
  let D' := (con D).comp S
  have hC : Function.Injective C := firstOrder_inj hW s hi C (fun _ => rfl)
  have hc (u : W → X) : C u = twist β B (D' u) + con B (twist β D (S u)) :=
    firstOrder_eq R.toComplexPair hβ _
  have test := rank_test D' (con B) C hC (fun u => R.zero (S u)) (by
    intro u hu
    rw [hc, hu, show twist β B 0 = 0 by funext t; simp [twist], zero_add]
    exact LinearMap.mem_range_self _ _)
  have hdim : Module.finrank (ZMod p) (W → X) = Fintype.card W * obsRank β D B := by
    rw [Module.finrank_pi_fintype]
    simp [X, U, obsRank]
  have hdim' : Module.finrank (ZMod p) (W → Col p h) = Fintype.card W * h := by
    rw [Module.finrank_pi_fintype]
    simp [Col]
  rw [hdim, hdim'] at test
  have hle := Nat.le_of_mul_le_mul_left test.1 Fintype.card_pos
  rcases he with rfl | rfl
  · exact hle
  · apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨sur, ker⟩ := test.2 (by rw [heq])
    obtain ⟨b, f, hb, hf⟩ := enhanced_witness R (hplus rfl)
    obtain ⟨u, hu⟩ := sur (fun _ => b) (funext fun _ => R.augB b)
    have hz : D' u = 0 := ker u (by
      rw [hc, hu]
      exact (LinearMap.range (con B)).add_mem (boundary_twist R.constants hf (fun x => R.zero _))
        (LinearMap.mem_range_self _ _))
    exact hb (congrFun (hu.symm.trans hz) 1)
noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s
lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]
lemma lift_potential (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : LinearMap.ker (obstruction β D B)) (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s.val t + b := by
  let v := potential β D s.val
  have h1 : conv B v 1 = 0 := by
    have hz := LinearMap.mem_ker.mp s.property
    simpa only [conv, v, potential, mul_one, map_sum, map_smul, obstruction,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply] using hz
  have hv (x : W) : conv B v x = 0 := by
    have hz := congrFun (R.zero (fun z => β z x • s.val)) 1
    change (∑ a, B a (conv D (fun z => β z x • s.val) (a * 1))) = 0 at hz
    simp only [mul_one, potential_diff R.toComplexPair hβ, map_sub, Finset.sum_sub_distrib] at hz
    simp only [conv, mul_one] at h1
    exact (sub_eq_zero.mp hz).trans h1
  have h : conv B (fun t => v t + b) = 0 := by
    funext t
    simpa only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, Pi.zero_apply] using hv t
  obtain ⟨u, hu⟩ := R.exactB _ h
  exact ⟨u, congrFun hu⟩
lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β)
    (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + b) :
    ∃ z : Solutions ρ β, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t - (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_sub, Finset.sum_sub_distrib, mul_assoc]
      _ = 0 := by rw [potential_diff R.toComplexPair hβ, hu, hu, add_sub_add_right_eq_sub,
        sub_self]
  choose g hg using fun x => (R.exactD _).mp (hker x)
  have hsol : Boundary β s f := by
    intro x y t
    have h : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    calc
      _ = β t x • s + β (t * x) y • s - β t (x * y) • s := by
        dsimp only [f]
        rw [mul_assoc]
        abel
      _ = _ := by rw [h, add_sub_cancel_right]
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.equivariant, R.power, hl, hg, hg, hg]
    exact sub_eq_iff_eq_add.mp (hsol x y t)
lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι) (hβ : ScalarClass β) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Solutions ρ β) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  choose w hw using lift_potential R hβ
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t = potential β D x.1.val t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X => solution_of_lift R hβ x.1.val x.2.1 (u x) (hu x)
  let F (x : X) : Solutions ρ β × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have : Finite (Solutions ρ β) := by unfold Solutions; infer_instance
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard
lemma solutions_lower [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (hexp : ∀ u : V, u ^ p = 1)
    (hβ : ScalarClass β) (he : e = 0 ∨ e = 1) (hplus : e = 1 → Enhanced ρ β) :
    Nat.card V * p ^ e ≤ Nat.card (Solutions ρ β) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { ‹Group V› with mul_comm := hc }
  obtain ⟨r, h, j, D, B, ι, R⟩ := regular_resolution hp hW hexp ρ
  have hr := obstruction_bound hp hW R hβ he hplus
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  have hle := lift_count R hβ
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos r)
  refine le_trans ?_ hle
  rw [mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.mul_comm _ (Nat.card V)]
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hp.one_lt.le (by omega))
end Regular
lemma rank_mono_strong [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ A : Subgroup (MulAut P), IsElemAb p A ∧ p ^ eaRank p P ≤ Nat.card A ∧
      (SLeFrat p P → FixesCharacters A) := by
  obtain ⟨M, hM⟩ := maximum_exists (P := P) hp
  obtain ⟨N, K, L, e, d, hφ, hc⟩ := layer_exists hp hP hn hM
  have := d.nNorm
  let _ := Fintype.ofFinite (P ⧸ N)
  obtain ⟨ρ, β, coord, hm, hβ, hplus⟩ := extension_coordinates hp hP hM.1 d
  have he : e = 0 ∨ e = 1 := d.extra.imp_right And.left
  have comm (x y : L) : x * y = y * x :=
    Subtype.ext (hM.1.1 _ (d.lM x.property) _ (d.lM y.property))
  have exp (x : L) : x ^ p = 1 := Subtype.ext (by simpa using hM.1.2 _ (d.lM x.property))
  exact inner_product hM d.lM d.lK hφ (hc.trans
    ((solutions_lower hp (hP.to_quotient N) comm exp hβ he hplus).trans
      (solutions_bound hp hM.1 d.lM d.lK hm)))
lemma two_characters [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ q : P →* Line p × Line p, Function.Surjective q ∧ frattini P ≤ q.ker := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun h =>
    hn (IsMulCommutative.of_comm fun _ _ => h.elim _ _)
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  obtain ⟨f,hf⟩ := primeQuotient hP hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨M,hm,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩).isMulCommutative).elim
  have := hP.isNilpotent
  have : M.Normal := NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have : Nontrivial (P ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  obtain ⟨g,hg'⟩ := primeQuotient (hP.to_quotient M) hc
  let b := g.comp (QuotientGroup.mk' M)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective M)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  have hbot : IsCoatom (⊥ : Subgroup (Line p)) := by
    refine ⟨bot_ne_top, fun K hK => ?_⟩
    apply eq_top_iff.mpr
    obtain ⟨z,hz,hne⟩ := Set.not_subset.mp
      (show ¬ (K : Set (Line p)) ⊆ (⊥ : Subgroup (Line p)) from hK.not_ge)
    intro y _
    exact zpowers_le.mpr hz (mem_zpowers_of_prime_card hc (fun h => hne (mem_bot.mpr h)))
  refine ⟨f.prod b, ?_, fun z hz => Prod.ext (mem_bot.mp
    (frattini_le_coatom (isCoatom_comap_of_surjective hf hbot) hz : f z ∈ (⊥ : Subgroup _)))
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hb hbot) hz :
      b z ∈ (⊥ : Subgroup _)))⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]
section Shears
variable {H B : Type} [Group H] [CommGroup B]
def shearSpace (p : ℕ) (H B : Type) [Group H] [CommGroup B] : Subgroup (H →* B) where
  carrier := {f | frattini H ≤ f.ker ∧ ∀ x, f x ^ p = 1}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · rw [MonoidHom.mul_apply, MonoidHom.mem_ker.mp (hf.1 hx),
        MonoidHom.mem_ker.mp (hg.1 hx), one_mul]
    · rw [MonoidHom.mul_apply, mul_pow, hf.2 x, hg.2 x, one_mul]
  inv_mem' := by
    intro f hf
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · rw [MonoidHom.inv_apply, MonoidHom.mem_ker.mp (hf.1 hx), inv_one]
    · rw [MonoidHom.inv_apply, inv_pow, hf.2 x, inv_one]
lemma shear_elem : IsElemAb p (shearSpace p H B) := by
  refine ⟨fun x _ y _ => mul_comm x y, fun f hf => MonoidHom.ext fun x => ?_⟩
  rw [MonoidHom.pow_apply, hf.2, MonoidHom.one_apply]
lemma shear_count [Finite H] [Finite B] [Nontrivial B] (hp : p.Prime)
    (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hB : IsPGroup p B) :
    p ^ eaRank p B < Nat.card (shearSpace p H B) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq, hk⟩ := two_characters hp hH hn
  obtain ⟨T, ht⟩ := maximum_exists (P := B) hp
  have hpos : 1 < Nat.card T := by
    obtain ⟨k, hk, he⟩ := hB.nontrivial_iff_card.mp (inferInstance : Nontrivial B)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := B) p
      (he.symm ▸ dvd_pow_self p hk.ne')
    have h : IsElemAb p (zpowers x) := by
      refine ⟨fun a _ b _ => mul_comm a b, fun y hy => ?_⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (hx ▸ orderOf_dvd_of_mem_zpowers hy)
    have hle := card_bound hp h
    rw [Nat.card_zpowers, hx, ← ht.2] at hle
    exact hp.one_lt.trans_le hle
  let f (z : T × T) : H →* B :=
    { toFun := fun x => z.1.val ^ (q x).1.toAdd.val * z.2.val ^ (q x).2.toAdd.val
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul,
          scalar_add (ht.1.2 _ z.1.property), scalar_add (ht.1.2 _ z.2.property)]
        ac_rfl }
  have mem (z : T × T) : f z ∈ shearSpace p H B := by
    refine ⟨fun x hx => MonoidHom.mem_ker.mpr ?_, fun x => ?_⟩
    · simp [f, MonoidHom.mem_ker.mp (hk hx)]
    · exact ht.1.2 _ (T.mul_mem (T.pow_mem z.1.property _) (T.pow_mem z.2.property _))
  have hinj : Function.Injective (fun z : T × T => (⟨f z, mem z⟩ : shearSpace p H B)) := by
    intro z z' he
    obtain ⟨x, hx⟩ := hq (Multiplicative.ofAdd 1, 1)
    obtain ⟨y, hy⟩ := hq (1, Multiplicative.ofAdd 1)
    have h : f z = f z' := congrArg (fun g : shearSpace p H B => g.val) he
    apply Prod.ext <;> apply Subtype.ext
    · simpa [f, hx, ZMod.val_one'' hp.ne_one] using DFunLike.congr_fun h x
    · simpa [f, hy, ZMod.val_one'' hp.ne_one] using DFunLike.congr_fun h y
  have : Finite (H →* B) :=
    Finite.of_injective (fun f : H →* B => (f : H → B)) DFunLike.coe_injective
  refine lt_of_lt_of_le ?_ (Nat.card_le_card_of_injective _ hinj)
  rw [← ht.2, Nat.card_prod]
  simpa using Nat.mul_lt_mul_of_pos_left hpos (Nat.card_pos (α := T))
def combine {A : Subgroup (MulAut H)} (hf : FixesCharacters A) :
    A × shearSpace p H B →* MulAut (H × B) where
  toFun z :=
    { toFun := fun x => (z.1.val x.1, z.2.val x.1 * x.2)
      invFun := fun x => (z.1.val⁻¹ x.1, (z.2.val (z.1.val⁻¹ x.1))⁻¹ * x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Prod.mk_mul_mk]
        congr 1
        ac_rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change ((1 : MulAut H) x.1, (1 : H →* B) x.1 * x.2) = x
    simp
  map_mul' := by
    intro z w
    apply MulEquiv.ext
    intro x
    change (z.1.val (w.1.val x.1), (z.2.val x.1 * w.2.val x.1) * x.2) =
      (z.1.val (w.1.val x.1), z.2.val (w.1.val x.1) * (w.2.val x.1 * x.2))
    rw [hf B z.2.val z.2.property.1 _ w.1.property, mul_assoc]
lemma combine_injective {A : Subgroup (MulAut H)} (hf : FixesCharacters A) :
    Function.Injective (combine (p := p) (B := B) hf) := by
  intro z w h
  have hh (x : H) : (z.1.val x, z.2.val x * (1 : B)) = (w.1.val x, w.2.val x * 1) :=
    DFunLike.congr_fun h (x, 1)
  refine Prod.ext (Subtype.ext (MulEquiv.ext fun x => (Prod.mk.inj (hh x)).1))
    (Subtype.ext (MonoidHom.ext fun x => ?_))
  exact mul_right_cancel (Prod.mk.inj (hh x)).2
lemma strict_reduced [Finite H] [Finite B] [Nontrivial B] (hp : p.Prime)
    (hH : IsPGroup p H) (hn : ¬ IsMulCommutative H) (hs : SLeFrat p H) (hB : IsPGroup p B) :
    eaRank p (H × B) < eaRank p (MulAut (H × B)) := by
  obtain ⟨A, ha, hc, hf⟩ := rank_mono_strong hp hH hn
  let f := combine (p := p) (B := B) (hf hs)
  have hi : Function.Injective f := combine_injective (hf hs)
  have hle := card_bound hp (elem_range f ha shear_elem)
  rw [Nat.card_congr (MonoidHom.ofInjective hi).toEquiv.symm, Nat.card_prod] at hle
  rw [rank_prod hp]
  apply (pow_lt_pow_iff_right₀ hp.one_lt).mp
  rw [pow_add]
  refine lt_of_lt_of_le ?_ hle
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (shear_count hp hH hn hB) (pow_pos hp.pos _))
    (Nat.mul_le_mul_right _ hc)
end Shears
lemma split_disjoint [Finite P] (hp : p.Prime) {z : P} (hzp : z ^ p = 1)
    {H : Subgroup P} (hzH : z ∉ H) : Disjoint H (zpowers z) := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : z ≠ 1 := fun h => hzH (h ▸ one_mem _)
  have hcard := (Nat.card_zpowers z).trans (orderOf_eq_prime hzp hz1)
  have hle : H ⊓ zpowers z ≤ zpowers z := inf_le_right
  have hdvd := card_dvd_of_le hle
  rw [hcard, Nat.dvd_prime hp] at hdvd
  rcases hdvd with h | h
  · exact disjoint_iff.mpr (eq_bot_of_card_eq _ h)
  · have heq := eq_of_le_of_card_ge hle (hcard.trans h.symm).le
    have hz : z ∈ H ⊓ zpowers z := heq.symm ▸ mem_zpowers z
    exact (hzH hz.1).elim
lemma split_smaller [Finite P] (hp : p.Prime) {z : P} (hz : z ∈ center P)
    (hzp : z ^ p = 1) (hzf : z ∉ frattini P) :
    ∃ H : Subgroup P, Nat.card H < Nat.card P ∧ Nonempty (P ≃* H × zpowers z) := by
  have hex : ∃ H : Subgroup P, IsCoatom H ∧ z ∉ H := by
    by_contra h
    apply hzf
    refine mem_iInf.mpr fun H => mem_iInf.mpr fun hH => ?_
    by_contra hzH
    exact h ⟨H, hH, hzH⟩
  obtain ⟨H, hH, hzH⟩ := hex
  have hcomm : ∀ x y, Commute (H.subtype x) ((zpowers z).subtype y) :=
    fun x y => mem_center_iff.mp (zpowers_le.mpr hz y.property) x
  let f := H.subtype.noncommCoprod (zpowers z).subtype hcomm
  refine ⟨H, ?_, ⟨(MulEquiv.ofBijective f ⟨mul_injective_of_disjoint
    (split_disjoint hp hzp hzH), ?_⟩).symm⟩⟩
  · exact lt_of_not_ge (fun h => hH.1 (eq_of_le_of_card_ge le_top (by simpa using h)))
  · apply MonoidHom.range_eq_top.mp
    refine (MonoidHom.noncommCoprod_range _ _ hcomm).trans ?_
    rw [range_subtype, range_subtype]
    exact hH.2 _ ⟨le_sup_left, fun h => hzH (h (mem_sup_right (mem_zpowers z)))⟩
lemma strict_transport [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  by_cases hs : SLeFrat p H
  · have hh := (hP.of_equiv e).of_injective (MonoidHom.inl H B) (fun _ _ h => congrArg Prod.fst h)
    have hb := (hP.of_equiv e).of_injective (MonoidHom.inr H B) (fun _ _ h => congrArg Prod.snd h)
    have hnc : ¬ IsMulCommutative H := by
      intro h
      refine hn (IsMulCommutative.of_comm fun x y => e.injective ?_)
      rw [map_mul, map_mul]
      exact Prod.ext (mul_comm' _ _) (hB _ _)
    let _ : CommGroup B := { ‹Group B› with mul_comm := hB }
    rw [rank_congr e, rank_congr (MulAut.congr e)]
    exact strict_reduced hp hh hnc hs hb
  · unfold SLeFrat at hs
    push Not at hs
    obtain ⟨z, hz, hpz, hφ⟩ := hs
    obtain ⟨T, ht, ⟨u⟩⟩ := split_smaller hp hz hpz hφ
    let v : P ≃* T × (zpowers z × B) :=
      e.trans ((u.prodCongr (MulEquiv.refl B)).trans MulEquiv.prodAssoc)
    have hcomm : ∀ x y : zpowers z × B, x * y = y * x := by
      intro x y
      exact Prod.ext (Subtype.ext (mem_center_iff.mp (zpowers_le.mpr hz y.1.property) x.1))
        (hB _ _)
    exact strict_transport hp hP hn v hcomm
termination_by Nat.card H
decreasing_by exact ht
end StrictLift
variable {p : ℕ} {P : Type} [Group P]
theorem rank_strict_of_abelian_factor [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  exact StrictLift.strict_transport hp hP hn e hB
end Proved_rank_strict_of_abelian_factor
section Proved_big_contra
variable {p : ℕ} {P : Type} [Group P]
namespace BigContra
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
variable {M B : Subgroup P} {Q : Type} [Group Q]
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
lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]
lemma inner_shift (hM : IsNormalMax p M) {m : P} (hm : m ∈ M) : MulAut.conj m ∈ shifts M := by
  refine ⟨(inner_fixes _).mpr (mem_centralizer_iff.mpr fun z hz => hM.1.1.1 z hz m hm), ?_⟩
  intro x
  rw [MulAut.conj_apply, ← mul_assoc, ← mul_assoc]
  simpa only [inv_inv] using M.mul_mem (hM.2.conj_mem m hm x⁻¹) (M.inv_mem hm)
def OneLine (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ H K : Subgroup P, Nat.card H = p → Nat.card K = p → H = K
lemma quotient_line [Finite P] [M.Normal] (hU : UniqAbove p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) :
    OneLine p (P ⧸ M) := by
  obtain ⟨T, _, hu⟩ := hU M hM hC
  have aux (H : Subgroup (P ⧸ M)) (hc : Nat.card H = p) :
      H.comap (QuotientGroup.mk' M) = T :=
    hu _ ⟨QuotientGroup.le_comap_mk' M H, by rw [comap_card, hc]⟩
  intro H K hH hK
  have h := congrArg (Subgroup.map (QuotientGroup.mk' M)) ((aux H hH).trans (aux K hK).symm)
  simpa only [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)] using h
lemma nested_powers [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hU : OneLine p P)
    {x y : P} (hc : Commute x y) (ho : orderOf x ≤ orderOf y) : x ∈ zpowers y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := hP.exists_orderOf_eq_pow x
  obtain ⟨k,hk⟩ := hP.exists_orderOf_eq_pow y
  have hx : x ^ (p ^ k) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hj]
    rw [hj,hk] at ho
    exact pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp ho)
  clear hj ho
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero,pow_one] at hx
    exact hx.symm ▸ (zpowers y).one_mem
  | succ k ih =>
    have hy : orderOf (y ^ p) = p ^ k := by
      rw [orderOf_pow_of_dvd hp.ne_zero (by rw [hk,pow_succ']; exact dvd_mul_right _ _),
        hk,pow_succ',Nat.mul_div_cancel_left _ hp.pos]
    have hx' : (x ^ p) ^ (p ^ k) = 1 := by rw [← pow_mul,← pow_succ',hx]
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (ih ((hc.pow_left p).pow_right p) hy hx')
    have he : (y ^ i) ^ p = x ^ p := by
      rw [← zpow_natCast,← zpow_mul,zpow_mul',zpow_natCast,hi]
    have hz : (x * (y ^ i)⁻¹) ^ p = 1 := by
      rw [(Commute.inv_right_iff.mpr (hc.zpow_right i)).mul_pow,inv_pow,he,mul_inv_cancel]
    have hmem : x * (y ^ i)⁻¹ ∈ zpowers y := by
      by_cases ht : x * (y ^ i)⁻¹ = 1
      · rw [ht]; exact one_mem _
      have hline := hU (zpowers (x * (y ^ i)⁻¹)) (zpowers (y ^ (orderOf y / p)))
        ((Nat.card_zpowers _).trans (orderOf_eq_prime hz ht))
        ((Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos _).ne'
          (by rw [hk,pow_succ']; exact dvd_mul_right _ _)))
      exact (zpowers_le.mpr ((zpowers y).pow_mem (mem_zpowers y) _)) (hline.le (mem_zpowers _))
    simpa only [inv_mul_cancel_right] using
      (zpowers y).mul_mem hmem ((zpowers y).zpow_mem (mem_zpowers _) i)
lemma line_cyclic [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hU : OneLine p P)
    (hc : IsMulCommutative P) : IsCyclic P := by
  obtain ⟨x, _, hmax⟩ := Set.exists_max_image (Set.univ : Set P) orderOf
    (Set.finite_univ) Set.univ_nonempty
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, (zpowers x).eq_top_iff'.mpr
    fun y => nested_powers hp hP hU (hc.is_comm.comm y x) (hmax y (Set.mem_univ _))⟩
lemma commute_of_image_power (f : P →* Q) (hk : f.ker ≤ center P)
    {x y : P} (h : f x ∈ zpowers (f y)) : Commute x y := by
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp h
  have hz : x * (y ^ n)⁻¹ ∈ center P := by
    apply hk
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  have hc : Commute (x * (y ^ n)⁻¹) y := (mem_center_iff.mp hz y).symm
  simpa only [inv_mul_cancel_right] using hc.mul_left ((Commute.refl y).zpow_left n)
lemma second_center [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    ∃ b : P, b ∉ center P ∧ ∀ a : P, b⁻¹ * MulAut.conj a b ∈ center P ∧
      (b⁻¹ * MulAut.conj a b) ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' (center P)
  have : Nontrivial (P ⧸ center P) := not_subsingleton_iff_nontrivial.mp fun h => by
    apply hn
    exact isMulCommutative_iff.mpr fun a b =>
      mem_center_iff.mp ((QuotientGroup.eq_one_iff b).mp (Subsingleton.elim _ _)) a
  have hQ := hP.to_quotient (center P)
  have : Nontrivial (center (P ⧸ center P)) := hQ.center_nontrivial
  have hd := (hQ.to_subgroup (center (P ⧸ center P))).card_eq_or_dvd.resolve_left
    (ne_of_gt (Finite.one_lt_card (α := center (P ⧸ center P))))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center (P ⧸ center P)) p hd
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (center P) z.val
  change q b = z.val at hb
  have hbp : b ^ p ∈ center P := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (b ^ p) = 1
    rw [map_pow, hb, ← coe_pow, ← hz, pow_orderOf_eq_one, coe_one]
  refine ⟨b, ?_, fun a => ?_⟩
  · intro h
    have he : z = 1 := Subtype.ext (hb.symm.trans ((QuotientGroup.eq_one_iff b).mpr h))
    exact hp.ne_one (by rw [← hz, he, orderOf_one])
  · have hc : b⁻¹ * MulAut.conj a b ∈ center P := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (b⁻¹ * MulAut.conj a b) = 1
      rw [MulAut.conj_apply, map_mul, map_inv, map_mul, map_mul, map_inv, hb,
        mem_center_iff.mp z.property (q a), mul_assoc z.val, mul_inv_cancel, mul_one, inv_mul_cancel]
    refine ⟨hc, ?_⟩
    have he := (show Commute b (b⁻¹ * MulAut.conj a b) from mem_center_iff.mp hc b).mul_pow p
    rw [mul_inv_cancel_left, ← map_pow, MulAut.conj_apply,
      mem_center_iff.mp hbp a, mul_assoc, mul_inv_cancel, mul_one] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
lemma cyclic_from_lines [Finite P] [Finite Q] (hp : p.Prime) (hP : IsPGroup p P)
    (hQ : IsPGroup p Q) (hU : OneLine p P) (hV : OneLine p Q)
    (f : P →* Q) (hk : f.ker ≤ center P)
    (ht : ∀ z ∈ center P, z ^ p = 1 → f z = 1) : IsCyclic P := by
  apply line_cyclic hp hP hU
  by_contra hn
  obtain ⟨b, hb, hd⟩ := second_center hp hP hn
  apply hb
  refine mem_center_iff.mpr fun a => ?_
  have he := ht _ (hd a).1 (hd a).2
  rw [MulAut.conj_apply, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv,
    eq_comm, mul_inv_eq_iff_eq_mul] at he
  rcases le_total (orderOf (f a)) (orderOf (f b)) with h | h
  · exact commute_of_image_power f hk (nested_powers hp hQ hV he h)
  · exact (commute_of_image_power f hk (nested_powers hp hQ hV he.symm h)).symm
lemma inner_cosets [M.Normal] (x : P) :
    MulAut.conj x ∈ onCosets M ↔ QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have aux (y : P) : y⁻¹ * MulAut.conj x y ∈ M ↔ q y * q x = q x * q y := by
    rw [← QuotientGroup.eq_one_iff]
    change q (y⁻¹ * MulAut.conj x y) = 1 ↔ _
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul, eq_comm]
  constructor
  · intro h
    apply mem_center_iff.mpr
    intro w
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M w
    exact (aux y).mp (h y)
  · exact fun h y => (aux y).mpr (mem_center_iff.mp h (q y))
lemma torsion_centralizes [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (_hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hx : (QuotientGroup.mk' M x) ^ p = 1) :
    x ∈ centralizer (M : Set P) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hm : QuotientGroup.mk' M x = 1
  · exact hC.le ((QuotientGroup.eq_one_iff _).mp hm)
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
  obtain ⟨U, hUC, hu, hz⟩ := central_line hp (hE.1.to_quotient M) hne
  have ht : U.comap q ≤ C := (comap_mono hUC).trans he.le
  have he := hU (zpowers (q x)) U ((Nat.card_zpowers _).trans (orderOf_eq_prime hx hm)) hu
  exact ht (show q x ∈ U from he.le (mem_zpowers _))
lemma killed_mem [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hx : x ^ p = 1) : x ∈ M := by
  apply max_contains hp hE.1 hM.1 hx
  apply torsion_centralizes hp hE hM hC hU
  rw [← map_pow, hx, map_one]
variable {N : Subgroup (MulAut P)}
lemma central_of_conj_one {x : P} (hx : MulAut.conj x = 1) : x ∈ center P :=
  mem_center_iff.mpr fun y => (mul_inv_eq_iff_eq_mul.mp
    (show x * y * x⁻¹ = y from DFunLike.congr_fun hx y)).symm
lemma inner_kernel [Finite P] [M.Normal] [N.Normal] (hp : p.Prime)
    (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hW : OneLine p (P ⧸ M))
    (hN : IsNormalMax p N) (hNC : N < centralizer (N : Set (MulAut P)))
    (hV : OneLine p (MulAut P ⧸ N)) {x : P} (hx : MulAut.conj x ∈ N) :
    QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have hxp : x ^ p ∈ center P := central_of_conj_one (by
    rw [map_pow]; exact hN.1.1.2 _ hx)
  have step (y : P) (hy : MulAut.conj (y ^ p) ∈ N) : Commute (q y) (q x) := by
    have hc : MulAut.conj y ∈ centralizer (N : Set (MulAut P)) := by
      apply torsion_centralizes hp hEA hN hNC hV
      rw [← map_pow, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hy
    have hcomm := mem_centralizer_iff.mp hc _ hx
    have hz : x⁻¹ * MulAut.conj y x ∈ center P := by
      apply central_of_conj_one
      rw [MulAut.conj_apply, map_mul, map_inv, map_mul, map_mul, map_inv, ← hcomm,
        mul_inv_cancel_right, inv_mul_cancel]
    have he := (show Commute x (x⁻¹ * MulAut.conj y x) from mem_center_iff.mp hz x).mul_pow p
    rw [mul_inv_cancel_left, ← map_pow, MulAut.conj_apply,
      mem_center_iff.mp hxp y, mul_assoc, mul_inv_cancel, mul_one] at he
    have hm := killed_mem hp hE hM hC hW (mul_left_cancel (he.symm.trans (mul_one _).symm))
    have hq : q (x⁻¹ * MulAut.conj y x) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul] at hq
    exact hq
  apply mem_center_iff.mpr
  intro w
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M w
  obtain ⟨k,hk⟩ := hE.1 y
  change Commute (q y) (q x)
  induction k generalizing y with
  | zero =>
    simp only [pow_zero,pow_one] at hk
    rw [hk,map_one]
    exact Commute.one_left _
  | succ k ih =>
    have hc := ih (y ^ p) (by rw [← pow_mul,← pow_succ',hk])
    rcases le_total (orderOf (q (y ^ p))) (orderOf (q x)) with h | h
    · obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (nested_powers hp (hE.1.to_quotient M) hW hc h)
      rw [← map_zpow] at hi
      obtain ⟨m,hm,he⟩ := (QuotientGroup.mk'_eq_mk' M).mp hi
      apply step
      rw [← he, map_mul, map_zpow]
      exact N.mul_mem (N.zpow_mem hx i)
        (killed_mem hp hEA hN hNC hV (by rw [← map_pow, hM.1.1.2 _ hm, map_one]))
    · obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (nested_powers hp (hE.1.to_quotient M) hW hc.symm h)
      rw [← hi,map_pow]
      exact ((Commute.refl (q y)).pow_right p).zpow_right i
lemma cyclic_quotient [Finite P] [M.Normal] [N.Normal] (hp : p.Prime)
    (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P)) (hW : OneLine p (P ⧸ M))
    (hN : IsNormalMax p N) (hNC : N < centralizer (N : Set (MulAut P)))
    (hV : OneLine p (MulAut P ⧸ N)) : IsCyclic (P ⧸ M) := by
  have hs : shifts M ≤ N := fun d hd => killed_mem hp hEA hN hNC hV (shift_elem hM.1.1 |>.2 d hd)
  let f := QuotientGroup.map M N MulAut.conj (fun _ h => hs (inner_shift hM h))
  apply cyclic_from_lines hp (hE.1.to_quotient M) (hEA.1.to_quotient N) hW hV f
  · intro w hw
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    apply inner_kernel hp hE hEA hM hC hW hN hNC hV
    exact (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hw)
  · intro w hw hwp
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
    have hc := torsion_centralizes hp hE hM hC hW hwp
    exact (QuotientGroup.eq_one_iff (MulAut.conj x)).mpr
      (hs ⟨(inner_fixes _).mpr hc, (inner_cosets _).mpr hw⟩)
lemma normal_form [M.Normal] {x : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) (y : P) :
    ∃ i : ℤ, ∃ m ∈ M, x ^ i * m = y := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hg (QuotientGroup.mk' M y))
  rw [← map_zpow] at hi
  exact ⟨i, (QuotientGroup.mk'_eq_mk' M).mp hi⟩
lemma central_power [M.Normal] {x : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) {n : ℕ}
    (hc : x ^ n ∈ centralizer (M : Set P)) : x ^ n ∈ center P := by
  apply mem_center_iff.mpr
  intro y
  obtain ⟨i, m, hm, rfl⟩ := normal_form hg y
  exact (((Commute.refl x).pow_right n).zpow_left i).mul_left
    (show Commute m (x ^ n) from mem_centralizer_iff.mp hc _ hm)
lemma generator_acts [M.Normal] {x : P} (hM : IsElemAb p M) (hn : ¬ IsMulCommutative P)
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) :
    x ∉ centralizer (M : Set P) := by
  intro hc
  have hz : x ∈ center P := by simpa using central_power hg (n := 1) (by simpa using hc)
  apply hn
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨i, m, hm, rfl⟩ := normal_form hg a
  obtain ⟨j, t, ht, rfl⟩ := normal_form hg b
  have h1 : Commute (x ^ i) (x ^ j * t) :=
    (show Commute x (x ^ j * t) from (mem_center_iff.mp hz _).symm).zpow_left i
  exact h1.mul_left ((show Commute m x from mem_center_iff.mp hz _).zpow_right j
    |>.mul_right (show Commute m t from hM.1 m hm t ht))
lemma shift_of_relation [Finite P] [M.Normal] (hM : IsElemAb p M) {x y : P}
    (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    (hy : QuotientGroup.mk' M y = QuotientGroup.mk' M x)
    (hr : y ^ orderOf (QuotientGroup.mk' M x) = x ^ orderOf (QuotientGroup.mk' M x)) :
    ∃ a ∈ shifts M, a x = y := by
  let q := QuotientGroup.mk' M
  let d (i : ℤ) := y ^ i * (x ^ i)⁻¹
  have hd (i : ℤ) : d i ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y ^ i * (x ^ i)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,map_zpow,show q y = q x from hy,mul_inv_cancel]
  have well (i j : ℤ) (he : q x ^ i = q x ^ j) : d i = d j := by
    obtain ⟨n,hn⟩ := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
    have h : y ^ (i-j) = x ^ (i-j) := by
      rw [hn,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hr]
    change y ^ i * (x ^ i)⁻¹ = y ^ j * (x ^ j)⁻¹
    rw [show y ^ i = y ^ j * y ^ (i-j) by rw [← zpow_add]; congr 1; omega,
      h, show x ^ (i-j) = (x ^ j)⁻¹ * x ^ i by
        rw [show i-j = -j+i by omega,zpow_add,zpow_neg],mul_assoc,mul_assoc,
      mul_inv_cancel,mul_one]
  choose idx hi using fun g : P => mem_zpowers_iff.mp (hg (q g))
  let f (g : P) := d (idx g) * g
  have eval (g : P) (i : ℤ) (h : q x ^ i = q g) : f g = d i * g := by
    unfold f
    rw [well _ i ((hi g).trans h.symm)]
  have fix (g : P) (h : g ∈ M) : f g = g := by
    rw [eval g 0 ((zpow_zero _).trans ((QuotientGroup.eq_one_iff _).mpr h).symm)]
    simp [d]
  have mul (g t : P) : f (g * t) = f g * f t := by
    let i := idx g
    let j := idx t
    have h : (x ^ i)⁻¹ * g ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ((x ^ i)⁻¹ * g) = 1
      rw [map_mul,map_inv,map_zpow,show q x ^ i = q g from hi g,inv_mul_cancel]
    rw [eval _ (i+j) (by rw [zpow_add,map_mul]; exact congrArg₂ (· * ·) (hi g) (hi t))]
    change (y ^ (i+j) * (x ^ (i+j))⁻¹) * (g * t) =
      (y ^ i * (x ^ i)⁻¹ * g) * (d j * t)
    rw [zpow_add,zpow_add,mul_inv_rev, mul_assoc (y ^ i) (y ^ j),
      ← mul_assoc (y ^ j), mul_assoc (y ^ i), mul_assoc (y ^ i), mul_assoc (d j),
      ← mul_assoc ((x ^ i)⁻¹), ← mul_assoc (d j), hM.1 _ (hd j) _ h]
    simp only [mul_assoc]
  let F : P →* P := { toFun := f, map_one' := fix 1 M.one_mem, map_mul' := mul }
  have cosets (g : P) : g⁻¹ * F g ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g⁻¹ * (d (idx g) * g)) = 1
    rw [map_mul,map_inv,map_mul,show q (d (idx g)) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (hd _), one_mul,inv_mul_cancel]
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_one F).mpr
    intro g he
    have hm := cosets g
    rw [he,mul_one] at hm
    exact (fix g (by simpa using M.inv_mem hm)).symm.trans he
  refine ⟨MulEquiv.ofBijective F ⟨inj,Finite.surjective_of_injective inj⟩,⟨fix,cosets⟩,?_⟩
  change f x = y
  rw [eval x 1 (zpow_one _)]
  simp [d]
lemma shift_at_generator [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    (m : P) (hm : m ∈ M) : ∃ a ∈ shifts M, a x = x * m := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hy : q (x * m) = q x := by
    rw [map_mul,show q m = 1 from (QuotientGroup.eq_one_iff _).mpr hm,mul_one]
  apply shift_of_relation hM.1.1 hg hy
  have hx : q x ≠ 1 := fun he => generator_acts hM.1.1 hE.2.2.1 hg
    (hC.le ((QuotientGroup.eq_one_iff _).mp he))
  obtain ⟨n,hn⟩ := (hE.1.to_quotient M).dvd_orderOf hx
  have hc : x ^ n ∈ centralizer (M : Set P) := by
    apply torsion_centralizes hp hE hM hC hU
    rw [map_pow, ← pow_mul, Nat.mul_comm, ← hn, pow_orderOf_eq_one]
  have eq : q (x ^ n) = q ((x * m) ^ n) := by rw [map_pow,map_pow,hy]
  obtain ⟨t,ht,he⟩ := (QuotientGroup.mk'_eq_mk' M).mp eq
  have hcomm : Commute (x ^ n) t := (mem_centralizer_iff.mp hc _ ht).symm
  change (x * m) ^ orderOf (q x) = x ^ orderOf (q x)
  rw [hn,Nat.mul_comm,pow_mul,pow_mul,← he,hcomm.mul_pow,hM.1.1.2 t ht,mul_one]
lemma power_lift [Finite P] [M.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hM : IsElemAb p M) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x))
    {n : ℕ} (hn : p ∣ n) (hc : x ^ n ∈ center P) :
    ∃ a : MulAut P, a ∈ fixes M ∧ a x = x ^ (n + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hd : orderOf (x ^ n) ∣ orderOf (q x) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have hm : x ^ orderOf (q x) ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (x ^ orderOf (q x)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (hM.2 _ hm)).trans hn)
  let f : P ⧸ M →* P := monoidHomOfForallMemZpowers hg hd
  have hfx : f (q x) = x ^ n := monoidHomOfForallMemZpowers_apply_gen hg hd
  have hfc (w : P ⧸ M) : f w ∈ center P := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (hg w)
    rw [map_zpow, hfx]
    exact (center P).zpow_mem hc i
  let A : P →* P :=
    { toFun := fun g => g * f (q g)
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc h,
          mem_center_iff.mp (hfc (q g)) h, mul_assoc] }
  have ha (m : P) (hm : m ∈ M) : A m = m := by
    have hqm : q m = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    change m * f (q m) = m
    rw [hqm, map_one, mul_one]
  have hax : A x = x ^ (n + 1) := by
    change x * f (q x) = _
    rw [hfx, pow_succ']
  have hcop : p.Coprime (n + 1) :=
    hp.coprime_iff_not_dvd.mpr fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hn).mp h))
  have hx : x ∈ A.range := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP x
    have hpw : x ∈ zpowers (x ^ (n + 1)) := mem_zpowers_pow_iff.mpr (by
      rw [hk]
      exact (hcop.pow_left k).symm)
    exact (zpowers_le.mpr (show x ^ (n + 1) ∈ A.range from ⟨x, hax⟩)) hpw
  have hs : Function.Surjective A := by
    intro y
    obtain ⟨i, m, hm, rfl⟩ := normal_form hg y
    exact A.range.mul_mem (A.range.zpow_mem hx i) (show m ∈ A.range from ⟨m, ha _ hm⟩)
  exact ⟨MulEquiv.ofBijective A ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, ha, hax⟩
lemma nontrivial_power [Finite P] [M.Normal] (hp : p.Prime) (hE : Edge p P)
    (hM : IsNormalMax p M) (hC : M < centralizer (M : Set P))
    (hU : OneLine p (P ⧸ M)) {x : P} (hg : ∀ w, w ∈ zpowers (QuotientGroup.mk' M x)) :
    ∃ a ∈ fixes M, a ∉ onCosets M := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' M
  have hnp : (q x) ^ p ≠ 1 := fun h =>
    generator_acts hM.1.1 hE.2.2.1 hg (torsion_centralizes hp hE hM hC hU h)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (hE.1.to_quotient M) (q x)
  have h2 : 2 ≤ k := by
    by_contra! h
    apply hnp
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hk]
    simpa only [pow_one] using pow_dvd_pow p (show k ≤ 1 by omega)
  let n := p ^ (k - 1)
  have hn : p ∣ n := by
    simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ k - 1 by omega)
  have horder : orderOf (q x) = n * p := by
    rw [hk, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ho : orderOf (q (x ^ n)) = p := by
    rw [map_pow, orderOf_pow_of_dvd (x := q x) (show n ≠ 0 from pow_ne_zero _ hp.ne_zero)
      (by rw [horder]; exact dvd_mul_right _ _), horder,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hcen := torsion_centralizes hp hE hM hC hU (orderOf_eq_prime_iff.mp ho).1
  obtain ⟨a, ha, hax⟩ := power_lift hp hE.1 hM.1.1 hg hn (central_power hg hcen)
  refine ⟨a, ha, fun h => (orderOf_eq_prime_iff.mp ho).2 ?_⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  have hm := h x
  rwa [hax, pow_succ', inv_mul_cancel_left] at hm
lemma two_factors [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H K : Subgroup P)
    [(H ⊓ K : Subgroup P).Normal] (hU : OneLine p (P ⧸ (H ⊓ K : Subgroup P)))
    {a b : P} (ha : a ∈ H) (ha' : a ∉ K) (hb : b ∈ K) (hb' : b ∉ H) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let D := H ⊓ K
  let q := QuotientGroup.mk' D
  have hQ := hP.to_quotient D
  have subline (x : P) (hx : x ∉ D) : ∃ n : ℕ, orderOf (q (x ^ n)) = p := by
    have he : q x ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff _).mp h)
    exact ⟨orderOf (q x) / p, by
      rw [map_pow, orderOf_pow_orderOf_div (orderOf_pos _).ne' (hQ.dvd_orderOf he)]⟩
  obtain ⟨i, hi⟩ := subline a (fun h => ha' h.2)
  obtain ⟨j, hj⟩ := subline b (fun h => hb' h.1)
  have hline := hU _ _ ((Nat.card_zpowers _).trans hi) ((Nat.card_zpowers _).trans hj)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hline.le (mem_zpowers _))
  rw [← map_zpow] at hk
  obtain ⟨d, hd, he⟩ := (QuotientGroup.mk'_eq_mk' D).mp hk
  have hka : a ^ i ∈ K := he ▸ K.mul_mem (K.zpow_mem (K.pow_mem hb j) k) hd.2
  exact (orderOf_eq_prime_iff.mp hi).2 ((QuotientGroup.eq_one_iff _).mpr
    (show a ^ i ∈ D from ⟨H.pow_mem ha i, hka⟩))
end BigContra
open BigContra in
theorem big_contra [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hB : BigCent p P) (hBA : BigCent p (MulAut P))
    (hU : UniqAbove p P) (hUA : UniqAbove p (MulAut P)) : False := by
  clear hS hSA
  obtain ⟨M, hM, hC⟩ := hB
  obtain ⟨N, hN, hNC⟩ := hBA
  have : M.Normal := hM.2
  have : N.Normal := hN.2
  have hW := quotient_line hU hM hC
  have hV := quotient_line hUA hN hNC
  have hcyc := cyclic_quotient hp hE hEA hM hC hW hN hNC hV
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := P ⧸ M)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M w
  have hs : shifts M ≤ N := fun d hd => killed_mem hp hEA hN hNC hV ((shift_elem hM.1.1).2 d hd)
  have heq : shifts M = N := by
    apply eq_of_le_of_card_ge hs
    rw [hN.1.2, hE.2.2.2, ← hM.1.2]
    choose a ha he using fun m : M => shift_at_generator hp hE hM hC hW hw m m.property
    apply Nat.card_le_card_of_injective (fun m : M => (⟨a m, ha m⟩ : shifts M))
    intro m n h
    exact Subtype.ext (mul_left_cancel ((he m).symm.trans
      ((DFunLike.congr_fun (congrArg Subtype.val h) x).trans (he n))))
  have hD : IsNormalMax p (shifts M) := heq.symm ▸ hN
  have hDC : shifts M < centralizer (shifts M : Set (MulAut P)) := by rwa [heq]
  have : (shifts M).Normal := hD.2
  have hV' := quotient_line hUA hD hDC
  obtain ⟨a, ha, hna⟩ := nontrivial_power hp hE hM hC hW hw
  have hcx : MulAut.conj x ∈ onCosets M := (inner_cosets _).mpr (mem_center_iff.mpr
    fun y => hcyc.isMulCommutative.is_comm.comm y _)
  have hnx : MulAut.conj x ∉ fixes M := fun h =>
    generator_acts hM.1.1 hE.2.2.1 hw ((inner_fixes _).mp h)
  have : (fixes M ⊓ onCosets M : Subgroup (MulAut P)).Normal := hD.2
  exact two_factors hp hE.2.1 (fixes M) (onCosets M) hV' ha hna hcx hnx
end Proved_big_contra
section Proved_noDrop_selfCentralizing
namespace SC31
namespace BG
open scoped commutatorElement
variable {p : ℕ} {P : Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp : p.Prime) :
    BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  refine ⟨Nat.log p (Nat.card P), ?_⟩
  rintro k ⟨H, _, hk⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp : p.Prime) :
    ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = qInv p P := by
  have hb : IsElemAb p (⊥ : Subgroup P) := by simp [IsElemAb]
  have hs : {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}.Nonempty :=
    ⟨0, ⊥, hb, by simp⟩
  obtain ⟨H, hH⟩ := Nat.sSup_mem hs (rankSet_bddAbove hp)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c})
    ⟨maxCost p H, H, hH, rfl⟩
variable {N L K M B R J : Subgroup P}
abbrev inn (H : Subgroup P) := H.map (MulAut.conj : P →* MulAut P)
structure Layers (p : ℕ) (N L K : Subgroup P) : Prop where
  soc : ∀ z, z ∈ L ↔ z ∈ N ∧ z ∈ centralizer (N : Set P) ∧ z ^ p = 1
  base : K = L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}
  ln : L.Normal
  kn : K.Normal
  lk : L ≤ K
  knle : K ≤ N
  generate : ∀ H : Subgroup P, H.Normal → L ≤ H → H ⊔ K = N → H = N
structure Shifts (p : ℕ) (N L K : Subgroup P) (D : Subgroup (MulAut P)) : Prop where
  elem : IsElemAb p D
  move : ∀ a ∈ D, ∀ g : P, a g * g⁻¹ ∈ L
  central : ∀ a ∈ D, ∀ n ∈ N, a n * n⁻¹ ∈ center P
  fixK : ∀ a ∈ D, ∀ k ∈ K, a k = k
lemma displacement_mul (a b : MulAut P) (x : P) (hf : a (b x * x⁻¹) = b x * x⁻¹) :
    (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) := by
  rw [map_mul, map_inv] at hf
  rw [MulAut.mul_apply, ← hf, mul_assoc, inv_mul_cancel_left]
def shiftGroup (N L K : Subgroup P) (lk : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ g : P, a g * g⁻¹ ∈ L) ∧
    (∀ n ∈ N, a n * n⁻¹ ∈ center P) ∧ ∀ k ∈ K, a k = k}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have he (x : P) := displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
    exact ⟨fun g => (he g).symm ▸ L.mul_mem (hb.1 g) (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).mul_mem (hb.2.1 n hn) (ha.2.1 n hn),
      fun k hk => by rw [MulAut.mul_apply, hb.2.2 k hk, ha.2.2 k hk]⟩
  inv_mem' := by
    intro a ha
    have he (x : P) : a⁻¹ x * x⁻¹ = (a x * x⁻¹)⁻¹ := by
      apply a.injective
      rw [map_mul, MulAut.apply_inv_self, map_inv, map_inv, ha.2.2 _ (lk (ha.1 x)),
        mul_inv_rev, inv_inv]
    refine ⟨fun g => (he g).symm ▸ L.inv_mem (ha.1 g),
      fun n hn => (he n).symm ▸ (center P).inv_mem (ha.2.1 n hn), ?_⟩
    intro k hk
    apply a.injective
    rw [MulAut.apply_inv_self, ha.2.2 k hk]
lemma shift_properties (hl : IsElemAb p L) (lk : L ≤ K) (N : Subgroup P) :
    Shifts p N L K (shiftGroup N L K lk) := by
  have he (a : MulAut P) (ha : a ∈ shiftGroup N L K lk)
      (b : MulAut P) (hb : b ∈ shiftGroup N L K lk) (x : P) :
      (a * b) x * x⁻¹ = b x * x⁻¹ * (a x * x⁻¹) :=
    displacement_mul a b x (ha.2.2 _ (lk (hb.1 x)))
  refine ⟨⟨?_, ?_⟩, fun _ ha => ha.1, fun _ ha => ha.2.1, fun _ ha => ha.2.2⟩
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [he a ha b hb, he b hb a ha, hl.1 _ (hb.1 x) _ (ha.1 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have hh (i : ℕ) : (a ^ i) x * x⁻¹ = (a x * x⁻¹) ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, he _ ((shiftGroup N L K lk).pow_mem ha i) _ ha, ih, ← pow_succ']
    exact mul_inv_eq_one.mp ((hh p).trans (hl.2 _ (ha.1 x)))
lemma shift_normal (hn : N.Characteristic) (hl : L.Characteristic) (hk : K.Characteristic)
    (lk : L ≤ K) : (shiftGroup N L K lk).Normal := by
  constructor
  intro a ha f
  have he (x : P) : (f * a * f⁻¹) x * x⁻¹ = f (a (f⁻¹ x) * (f⁻¹ x)⁻¹) := by
    rw [MulAut.mul_apply, MulAut.mul_apply, map_mul, map_inv, MulAut.apply_inv_self]
  constructor
  · intro x
    rw [he]
    exact characteristic_iff_le_comap.mp hl f (ha.1 _)
  constructor
  · intro x hx
    rw [he]
    exact characteristic_iff_le_comap.mp (show (center P).Characteristic from inferInstance) f
      (ha.2.1 _ (characteristic_iff_le_comap.mp hn f⁻¹ hx))
  · intro x hx
    have hfx : f⁻¹ x ∈ K := characteristic_iff_le_comap.mp hk f⁻¹ hx
    rw [MulAut.mul_apply, MulAut.mul_apply, ha.2.2 _ hfx, MulAut.apply_inv_self]
lemma socle_elem (b : Layers p N L K) : IsElemAb p L :=
  ⟨fun _ hx _ hy => ((b.soc _).mp hy).2.1 _ ((b.soc _).mp hx).1,
    fun _ hx => ((b.soc _).mp hx).2.2⟩
lemma socle_char (b : Layers p N L K) (hn : N.Characteristic) : L.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx
  obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
  exact (b.soc _).mpr ⟨characteristic_iff_le_comap.mp hn a hxN,
    characteristic_iff_le_comap.mp (show (centralizer (N : Set P)).Characteristic from
      inferInstance) a hxC, by rw [← map_pow, hxp, map_one]⟩
abbrev Cp (p : ℕ) := Multiplicative (ZMod p)
theorem primeQuotient {G H : Type} [Group G] [Group H] [Finite G] [Nontrivial G]
    [hp : Fact p.Prime] (hg : IsPGroup p G) (hh : Nat.card H = p) :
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
lemma invariant_section [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {G : Type} [Group G] [Finite G] (hg : IsPGroup p G) (ρ : G →* MulAut P)
    {H : Subgroup P} [H.Normal] (hlt : H < N)
    (hs : ∀ g : G, ∀ x ∈ H, ρ g x ∈ H) (hn : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) :
    ∃ J : Subgroup P, H ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧
      (∀ g : G, ∀ x ∈ N, ρ g x * x⁻¹ ∈ J) ∧ ∀ x ∈ N, x ^ p ∈ J := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  let T := H.subgroupOf N
  have ht : T ≠ ⊤ := fun h => hlt.not_ge fun x hx =>
    show (⟨x,hx⟩ : N) ∈ T from h.ge (mem_top _)
  have : Nontrivial (N ⧸ T) := not_subsingleton_iff_nontrivial.mp
    (fun e => ht (QuotientGroup.subgroup_eq_top_of_subsingleton T e))
  obtain ⟨u,hu⟩ := primeQuotient ((hP.to_subgroup N).to_quotient T) hc
  let D : Subgroup (N →* Cp p) :=
    { carrier := {f | T ≤ f.ker}
      one_mem' := fun _ _ => rfl
      mul_mem' := by
        intro f k hf hk x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.mul_apply,
          MonoidHom.mem_ker.mp (hf hx), MonoidHom.mem_ker.mp (hk hx), one_mul])
      inv_mem' := by
        intro f hf x hx
        exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.inv_apply,
          MonoidHom.mem_ker.mp (hf hx), inv_one]) }
  let f := u.comp (QuotientGroup.mk' T)
  have hf : f ∈ D := by
    intro x hx
    change u (QuotientGroup.mk' T x) = 1
    rw [show QuotientGroup.mk' T x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  have : Nontrivial D := by
    obtain ⟨z,hz⟩ := exists_ne (1 : Cp p)
    obtain ⟨x,hx⟩ := (hu.comp (QuotientGroup.mk'_surjective T)) z
    exact ⟨⟨f,hf⟩,1,fun h => hz (hx.symm.trans (DFunLike.congr_fun
      (show f = 1 from congrArg Subtype.val h) x))⟩
  have : Finite (N →* Cp p) := Finite.of_injective
    (fun k : N →* Cp p => (k : N → Cp p)) DFunLike.coe_injective
  have hd : IsPGroup p D := by
    intro k
    refine ⟨1, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    change (k.val ^ p ^ 1) x = 1
    rw [pow_one, MonoidHom.pow_apply]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
  obtain ⟨i, hi, hd'⟩ := hd.nontrivial_iff_card.mp inferInstance
  let act (g : G) : N →* N :=
    { toFun x := ⟨ρ g x, hn g x x.property⟩
      map_one' := Subtype.ext (map_one (ρ g))
      map_mul' x y := Subtype.ext (map_mul (ρ g) (x : P) (y : P)) }
  let _ : MulAction G D :=
    { smul g k := ⟨k.val.comp (act g⁻¹), fun x hx => k.property (hs g⁻¹ x hx)⟩
      one_smul k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (1 : G)⁻¹ x) = k.val x
        apply congrArg k.val
        apply Subtype.ext
        change ρ (1 : G)⁻¹ x = x
        rw [inv_one, map_one, MulAut.one_apply]
      mul_smul g j k := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        change k.val (act (g*j)⁻¹ x) = k.val (act j⁻¹ (act g⁻¹ x))
        apply congrArg k.val
        apply Subtype.ext
        change ρ (g*j)⁻¹ x = ρ j⁻¹ (ρ g⁻¹ x)
        rw [mul_inv_rev, map_mul, MulAut.mul_apply] }
  obtain ⟨k,hk,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (hd'.symm ▸ dvd_pow_self _ hi.ne') (a := 1) (fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl))
  have htop : k.val.range = ⊤ := by
    obtain ⟨x,hx⟩ : ∃ x, k.val x ≠ 1 := by
      by_contra! h
      exact hne (Subtype.ext (MonoidHom.ext fun x => (h x).symm))
    exact eq_top_iff.mpr fun y _ => zpowers_le.mpr (show k.val x ∈ k.val.range from
      ⟨x,rfl⟩) (mem_zpowers_of_prime_card hc hx)
  let J := k.val.ker.map N.subtype
  refine ⟨J, fun x hx => ⟨⟨x,hlt.le hx⟩, k.property hx, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · change (J.comap N.subtype).index = p
    rw [show J.comap N.subtype = k.val.ker from
      comap_map_eq_self_of_injective N.subtype_injective _, index_ker, htop, card_top, hc]
  · intro g x hx
    let y : N := ⟨x,hx⟩
    have hy : k.val (act (g⁻¹)⁻¹ y) = k.val y :=
      DFunLike.congr_fun (congrArg Subtype.val (hk g⁻¹)) y
    rw [inv_inv] at hy
    refine ⟨act g y * y⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_mul, map_inv, hy, mul_inv_cancel]
  · intro x hx
    refine ⟨(⟨x,hx⟩ : N) ^ p, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
lemma normal_generation [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) {H : Subgroup P} (hh : H.Normal) (hle : H ≤ N)
    (h : N ≤ H ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ closure {z | ∃ x ∈ N, x ^ p = z}) : H = N := by
  by_contra he
  obtain ⟨J,hj,hjn,hi,hc,hpow⟩ := invariant_section hp hP hP MulAut.conj
    (lt_of_le_of_ne hle he) (fun g x hx => hh.conj_mem x hx g) (fun g x hx => hn.conj_mem x hx g)
  have hnj : N ≤ J := by
    refine h.trans (sup_le (sup_le hj (commutator_le.mpr ?_)) ((closure_le _).mpr ?_))
    · exact fun g _ x hx => hc g x hx
    · rintro _ ⟨x,hx,rfl⟩
      exact hpow x hx
  exact hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr hnj))
lemma layers_exist [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : N.Normal) :
    ∃ L K, Layers p N L K ∧ (N.Characteristic → K.Characteristic) := by
  let C := centralizer (N : Set P)
  let L : Subgroup P :=
    { carrier := {z | z ∈ N ∧ z ∈ C ∧ z ^ p = 1}
      one_mem' := by simp
      mul_mem' := by
        rintro x y ⟨hx, cx, px⟩ ⟨hy, cy, py⟩
        refine ⟨N.mul_mem hx hy, C.mul_mem cx cy, ?_⟩
        rw [(show Commute x y from cy x hx).mul_pow, px, py, one_mul]
      inv_mem' := by
        rintro x ⟨hx, cx, px⟩
        exact ⟨N.inv_mem hx, C.inv_mem cx, by rw [inv_pow, px, inv_one]⟩ }
  let W := closure {z | ∃ x ∈ N, x ^ p = z}
  let K := L ⊔ ⁅(⊤ : Subgroup P), N⁆ ⊔ W
  have hl : L.Normal := by
    constructor
    intro x hx g
    refine ⟨hn.conj_mem _ hx.1 g, (show C.Normal from inferInstance).conj_mem _ hx.2.1 g, ?_⟩
    change (MulAut.conj g x) ^ p = 1
    rw [← map_pow, hx.2.2, map_one]
  have hw (a : MulAut P) (ha : ∀ x ∈ N, a x ∈ N) : W ≤ W.comap a.toMonoidHom := by
    apply (closure_le _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨a x, ha x hx, (map_pow a x p).symm⟩
  have hW : W.Normal := by
    constructor
    exact fun _ hx g => hw (MulAut.conj g) (fun x h => hn.conj_mem x h g) hx
  have hkn : K ≤ N := by
    refine sup_le (sup_le (fun _ hx => hx.1) (commutator_le_right _ _)) ((closure_le _).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact N.pow_mem hx p
  have b : Layers p N L K := by
    refine ⟨fun _ => Iff.rfl, rfl, hl, inferInstance, le_sup_left.trans le_sup_left, hkn, ?_⟩
    intro H hh hlh he
    apply normal_generation hp hP hn hh (le_sup_left.trans he.le)
    exact he.ge.trans (sup_le (le_sup_left.trans le_sup_left)
      (sup_le_sup_right (sup_le_sup_right hlh _) _))
  refine ⟨L, K, b, ?_⟩
  intro hc
  have := socle_char b hc
  have : W.Characteristic := characteristic_iff_le_comap.mpr
    (fun a => hw a (fun _ hx => characteristic_iff_le_comap.mp hc a hx))
  exact inferInstance
lemma size_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (ha : IsElemAb p M) :
    Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  rw [hk]
  exact pow_le_pow_right₀ hp.one_lt.le (show k ≤ eaRank p P from
    le_csSup (rankSet_bddAbove hp) ⟨M, ha, hk⟩)
lemma auto_max [Finite P] (hp : p.Prime) (hE : Edge p P)
    {D : Subgroup (MulAut P)} (hd : IsElemAb p D) (hm : IsMaximum p M)
    (h : Nat.card M ≤ Nat.card D) : IsMaximum p D := by
  refine ⟨hd, le_antisymm (size_le hp hE.2.1 hd) ?_⟩
  rwa [hE.2.2.2, ← hm.2]
lemma card_index (h : M ≤ N) : Nat.card M * M.relIndex N = Nat.card N := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ M N bot_le h
lemma card_inf_index (M K : Subgroup P) :
    Nat.card ↥(M ⊓ K) * K.relIndex M = Nat.card M := by
  rw [← inf_relIndex_left M K, card_index inf_le_left]
lemma card_join (hc : M ≤ centralizer (K : Set P)) :
    Nat.card ↥(M ⊔ K) = Nat.card K * K.relIndex M := by
  let := normal_subgroupOf_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  let := normal_subgroupOf_sup_of_le_normalizer (hc.trans (centralizer_le_normalizer _))
  have he : K.relIndex (M ⊔ K) = K.relIndex M :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient M K
      (hc.trans (centralizer_le_normalizer _))).toEquiv.symm
  rw [← he, card_index le_sup_right]
lemma ea_join (hm : IsElemAb p M) (hk : IsElemAb p K)
    (hc : M ≤ centralizer (K : Set P)) : IsElemAb p (M ⊔ K) := by
  have comm : M ⊔ K ≤ centralizer (↑(M ⊔ K) : Set P) := by
    have h1 : M ≤ centralizer (M : Set P) := fun _ hx _ hy => hm.1 _ hy _ hx
    have h2 : K ≤ centralizer (K : Set P) := fun _ hx _ hy => hk.1 _ hy _ hx
    exact sup_le (le_centralizer_iff.mpr (sup_le h1 (le_centralizer_iff.mp hc)))
      (le_centralizer_iff.mpr (sup_le hc h2))
  refine ⟨fun x hx y hy => comm hy x hx, ?_⟩
  intro x hx
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right M K
    (hc.trans (centralizer_le_normalizer _))] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [(show Commute y z from (hc hy z hz).symm).mul_pow, hm.2 y hy, hk.2 z hz, one_mul]
lemma adjoin_elem (hm : IsElemAb p M) {y : P} (hy : y ^ p = 1)
    (hc : y ∈ centralizer (M : Set P)) : IsElemAb p (zpowers y ⊔ M) := by
  refine ea_join ⟨?_, ?_⟩ hm (zpowers_le.mpr hc)
  · rintro x hx z hz
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hz
    exact ((Commute.refl y).zpow_left i |>.zpow_right j).eq
  · exact fun x hx => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_mem_zpowers hx).trans (orderOf_dvd_of_pow_eq_one hy))
lemma max_contains [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hm : IsMaximum p M)
    {y : P} (hy : y ^ p = 1) (hc : y ∈ centralizer (M : Set P)) : y ∈ M := by
  have he : M = zpowers y ⊔ M := eq_of_le_of_card_ge le_sup_right
    ((size_le hp hP (adjoin_elem hm.1 hy hc)).trans hm.2.ge)
  exact (he.ge : zpowers y ⊔ M ≤ M) (mem_sup_left (mem_zpowers y))
lemma layer_le [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (hm : IsMaximum p M) (hmn : M ≤ N) : L ≤ M := by
  intro z hz
  obtain ⟨_, hc, he⟩ := (b.soc z).mp hz
  exact max_contains hp hP hm he (centralizer_le hmn hc)
lemma pow_index [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (K M : Subgroup P) :
    p ^ Nat.log p (K.relIndex M) = K.relIndex M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hP.to_subgroup M).exists_card_eq
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ relIndex_dvd_card K M)
  rw [hi, Nat.log_pow hp.one_lt]
lemma prime_step [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (h : ¬ M ≤ K) :
    p ≤ K.relIndex M := by
  have he := pow_index hp hP K M
  have hi : 1 ≤ Nat.log p (K.relIndex M) := Nat.one_le_iff_ne_zero.mpr fun hz =>
    h (relIndex_eq_one.mp (by rw [hz, pow_zero] at he; exact he.symm))
  exact (show p = p ^ 1 from (pow_one _).symm).le.trans
    ((pow_le_pow_right₀ hp.one_lt.le hi).trans he.le)
lemma central_line [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center P ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Nat.card N := hcard.symm ▸ dvd_pow_self _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N from fun g => smul_one g)
  have hc : (z : P) ∈ center P := mem_center_iff.mpr fun g =>
    mul_inv_eq_iff_eq_mul.mp (show g * (z : P) * g⁻¹ = (z : P) from
      congrArg Subtype.val (hz (ConjAct.toConjAct g)))
  have hz' : (z : P) ≠ 1 := fun h => hz1 (Subtype.ext h.symm)
  exact ⟨_, N.pow_mem z.property _, (center P).pow_mem hc _,
    orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hP.dvd_orderOf hz')⟩
section Plane
variable {W V : Type} [Group W] [Group V]
def ScalarClass (β : W → W → ZMod p) : Prop :=
  (∀ x, β 1 x = 0 ∧ β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)
def Fibre (ρ : W →* MulAut V) (β γ : W → W → ZMod p) (t : V) :=
  {z : V × (W → V) // (∀ x, ρ x z.1 = z.1) ∧ z.2 1 = 1 ∧
    ∀ x y, z.2 x * ρ x (z.2 y) =
      z.1 ^ (β x y).val * t ^ (γ x y).val * z.2 (x * y)}
instance [Finite W] [Finite V] (ρ : W →* MulAut V)
    (β γ : W → W → ZMod p) (t : V) : Finite (Fibre ρ β γ t) := by
  unfold Fibre
  infer_instance
abbrev Col (p r : ℕ) := Fin r → ZMod p
abbrev Coeff (W : Type) (p r h : ℕ) := W → (Col p r →ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
  {ρ : W →* MulAut V} {β : W → W → ZMod p}
noncomputable def conv (D : Coeff W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def obstruction (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : Col p r →ₗ[ZMod p] Col p j :=
  ∑ b, ∑ a, β a b • (B b).comp (D a)
noncomputable def obsRank (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (obstruction β D B))
structure ComplexPair (D : Coeff W p r h) (B : Coeff W p h j) : Prop where
  augD : ∀ s : Col p r, ∑ a, D a s = 0
  augB : ∀ b : Col p h, ∑ a, B a b = 0
  zero : ∀ u, conv B (conv D u) = 0
structure Resolution (ρ : W →* MulAut V) (D : Coeff W p r h) (B : Coeff W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  constantsB : ∀ c, ∃ v, conv B v = fun _ => c
  exactB : ∀ v, conv B v = 0 → ∃ u, conv D u = v
  exactD : ∀ u, conv D u = 0 ↔ ∃ l, ι l = u
  inj : Function.Injective ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Orbit
variable [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
omit [Fintype W] in
lemma orbit_detection (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u))
    (S : Submodule (ZMod p) U) (stable : ∀ x u, u ∈ S → T x u ∈ S)
    (detect : ∀ u ∈ S, (∀ x, T x u = u) → u = 0) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  let _ : MulAction W S := {
    smul := fun x u => ⟨T x u, stable x _ u.property⟩
    one_smul := fun u => Subtype.ext (unit u)
    mul_smul := fun x y u => Subtype.ext (prod x y u) }
  have hd : p ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := S)).ne'
  obtain ⟨v, hv, hne⟩ := hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    S hd (a := 0) (fun x => Subtype.ext (map_zero (T x)))
  exact hne (Subtype.ext (detect v v.property (fun x => congrArg Subtype.val (hv x))).symm)
omit [Fintype W] in
lemma orbit_embedding (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Function.Injective E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => map_zero _
    add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [map_smul, hu x] }
  let r := Module.finrank (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (Module.finBasis (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := DFunLike.congr_fun hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := LinearMap.pi (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := congrArg π (prod t x u).symm
  refine ⟨r, E, LinearMap.ker_eq_bot.mp ?_, eq, ?_⟩
  · apply orbit_detection hW T unit prod
    · intro x u hu
      refine LinearMap.mem_ker.mpr (funext fun t => ?_)
      rw [eq, LinearMap.mem_ker.mp hu, Pi.zero_apply, Pi.zero_apply]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := congrFun (LinearMap.mem_ker.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact congrArg Subtype.val (b.injective (h'.trans (map_zero b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, funext fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]
noncomputable def translate (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma orbit_cokernel (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → translate p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (translate p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ LinearMap.range E := by
  let T (x : W) := S.mapQ S (translate p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r 1 u = u from funext fun t => by
      change u (t * 1) = u t; rw [mul_one])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact congrArg S.mkQ (show translate p r (x * y) u =
      translate p r x (translate p r y u) from funext fun t => congrArg u (mul_assoc t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := orbit_embedding hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [LinearMap.comp_apply, ← map_zero E, hi.eq_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩
lemma as_coeff (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (translate p r x u) t = E u (t * x)) :
    ∃ D : Coeff W p r h, ∀ u, conv D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (LinearMap.proj 1).comp E
  refine ⟨fun a => f.comp (LinearMap.single (ZMod p) (fun _ : W => Col p r) a),
    fun u => funext fun t => ?_⟩
  change (∑ a, f (Pi.single a ((translate p r t u) a))) = E u t
  rw [← map_sum, LinearMap.sum_single_apply]
  exact (he t u 1).trans (congrArg (E u) (one_mul _))
lemma additive_resolution (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ c, ∃ v, conv B v = fun _ => c) ∧ (∀ v, conv B v = 0 → ∃ u, conv D u = v) ∧
      (∀ u, conv D u = 0 ↔ ∃ l, I l = u) ∧ Function.Injective I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := orbit_embedding hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := orbit_cokernel hW (LinearMap.range I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, funext (heq x u)⟩)
  obtain ⟨j, G, hg, hge, hgc⟩ := orbit_cokernel hW (LinearMap.range F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨translate p r x u, funext (hfe x u)⟩)
  obtain ⟨D, hd⟩ := as_coeff F hfe
  obtain ⟨B, hb⟩ := as_coeff G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hi, heq⟩
  · intro s
    exact congrFun ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact congrFun ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro c
    obtain ⟨v,hv⟩ := hgc c
    exact ⟨v,(hb v).trans hv⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl
end Orbit
lemma regular_resolution [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Coeff W p r h) (B : Coeff W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) (fun v => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, he]; rfl)
  let T (x : W) := MonoidHom.toAdditive (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change Additive.ofMul (ρ 1 u.toMul) = u
    rw [map_one]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change Additive.ofMul (ρ (x * y) u.toMul) = _
    rw [map_mul]; rfl
  obtain ⟨r, h, j, D, B, I, pair, cb, eb, ed, hi, heq⟩ := additive_resolution hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (Additive.ofMul v), ⟨pair, cb, eb, ?_,
    hi.comp Additive.ofMul.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => congrFun (map_add I (Additive.ofMul u) (Additive.ofMul v)) t
  · exact fun x u t => heq x (Additive.ofMul u) t
variable {ι : V → W → Col p r}
lemma Resolution.vanish (R : Resolution ρ D B ι) (l : V) (t : W) : conv D (ι l) t = 0 :=
  congrFun ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.power [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
noncomputable def potential (β : W → W → ZMod p) (D : Coeff W p r h) (s : Col p r)
    (t : W) : Col p h := ∑ a, β a t • D a s
lemma potential_diff (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) (x t : W) :
    conv D (fun z => β z x • s) t = potential β D s (t * x) - potential β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [map_smul, ← add_smul, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [conv, potential, step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc.augD, smul_zero, zero_add]
noncomputable def twist (β : W → W → ZMod p) (D : Coeff W p r h)
    (u : W → Col p r) (t : W) : Col p h := ∑ a, β a t • D a (u (a * t))
noncomputable def defect (β : W → W → ZMod p) (D : Coeff W p r h)
    (B : Coeff W p h j) (u : W → Col p r) (t : W) : Col p j :=
  ∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))
lemma derivative (hc : ComplexPair D B) (hβ : ScalarClass β) (u : W → Col p r) :
    twist β B (conv D u) + conv B (twist β D u) = defect β D B u := by
  funext t
  have hz := congrFun (hc.zero (fun z => β (z * t⁻¹) t • u z)) t
  simp only [conv, map_sum, map_smul, ← mul_assoc, mul_inv_cancel_right, Pi.zero_apply] at hz
  change twist β B (conv D u) t + conv B (twist β D u) t = defect β D B u t
  unfold defect
  rw [← add_zero (∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))), ← hz]
  simp only [twist, conv, map_sum, map_smul, Finset.smul_sum, ← mul_assoc,
    ← Finset.sum_add_distrib, ← add_smul, hβ.2]
lemma defect_const (s : Col p r) :
    defect β D B (fun _ => s) = fun _ => obstruction β D B s := by
  ext t i
  simp only [defect, obstruction, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
lemma potential_const (hc : ComplexPair D B) (hβ : ScalarClass β) (s : Col p r) :
    conv B (potential β D s) = fun _ => obstruction β D B s := by
  have h := derivative hc hβ (fun _ => s)
  have hz : conv D (fun _ => s) = 0 := funext fun _ => hc.augD _
  have hz' : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, hz', zero_add, defect_const] at h
  exact h
noncomputable def clinear (D : Coeff W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := conv D
  map_add' u v := by funext t; simp only [conv, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext t
    simp only [conv, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
lemma defect_injective [Fact p.Prime] (hW : IsPGroup p W)
    (σ : LinearMap.range (obstruction β D B) →ₗ[ZMod p] Col p r)
    (hs : ∀ c, obstruction β D B (σ c) = c.val) :
    Function.Injective (fun u : W → LinearMap.range (obstruction β D B) =>
      defect β D B (fun x => σ (u x))) := by
  let U := LinearMap.range (obstruction β D B)
  let A : (W → U) →ₗ[ZMod p] (W → Col p j) := {
    toFun := fun u => defect β D B (fun x => σ (u x))
    map_add' := by
      intro u v
      funext t
      simp only [defect, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      funext t
      simp only [defect, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _ }
  let T (x : W) : (W → U) →ₗ[ZMod p] (W → U) := {
    toFun := fun u t => u (t * x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Function.Injective A
  apply LinearMap.ker_eq_bot.mp
  apply orbit_detection hW T (fun u => funext fun t => congrArg u (mul_one _))
    (fun x y u => funext fun t => congrArg u (mul_assoc t x y).symm)
  · intro x u hu
    apply LinearMap.mem_ker.mpr
    funext t
    have h := congrFun (LinearMap.mem_ker.mp hu) (t * x)
    change defect β D B (fun y => σ (u (y * x))) t = 0
    change defect β D B (fun y => σ (u y)) (t * x) = 0 at h
    simpa only [defect, mul_assoc] using h
  · intro u hu hfix
    have eq : u = fun _ => u 1 := by
      funext x
      have h : u (1 * x) = u 1 := congrFun (hfix x) 1
      rwa [one_mul] at h
    have ha := LinearMap.mem_ker.mp hu
    rw [eq] at ha ⊢
    change defect β D B (fun _ => σ (u 1)) = 0 at ha
    rw [defect_const, hs] at ha
    exact funext fun x => Subtype.ext (congrFun ha x)
lemma derivative_bound (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ComplexPair D B) (hβ : ScalarClass β) :
    obsRank β D B ≤ h ∧ (obsRank β D B = h →
      ∀ s, (fun _ : W => s) ∈ LinearMap.range (clinear B) →
        ∃ c, obstruction β D B c = s) ∧
      (obsRank β D B = h → ∀ b, conv B b = 0 →
        twist β B b ∈ LinearMap.range (clinear B) → b = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let U := LinearMap.range (obstruction β D B)
  let F := clinear B
  let f := (obstruction β D B).rangeRestrict
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective
    (obstruction β D B).range_rangeRestrict
  have hs (c) : obstruction β D B (σ c) = c.val :=
    congrArg Subtype.val (DFunLike.congr_fun hσ c)
  let lift (u : W → U) := fun x => σ (u x)
  let pair (u : W → U) : LinearMap.ker F × LinearMap.range F :=
    (⟨conv D (lift u), hc.zero _⟩, ⟨conv B (twist β D (lift u)), _, rfl⟩)
  have de (u : W → U) :
      twist β B (pair u).1.val + (pair u).2.val = defect β D B (lift u) :=
    derivative hc hβ _
  have inj : Function.Injective pair := by
    intro u v e
    apply defect_injective hW σ hs
    change defect β D B (lift u) = defect β D B (lift v)
    rw [← de, ← de, e]
  have card1 : Nat.card (W → U) = (p ^ obsRank β D B) ^ Nat.card W := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rfl
  have card2 : Nat.card (LinearMap.ker F × LinearMap.range F) =
      (p ^ h) ^ Nat.card W := by
    rw [Nat.card_prod, mul_comm]
    conv_lhs => rhs; rw [Module.natCard_eq_pow_finrank (K := ZMod p)]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), ← pow_add, F.finrank_range_add_finrank_ker,
      ← Module.natCard_eq_pow_finrank (K := ZMod p)]
    simp only [Col, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  constructor
  · have bound := Nat.card_le_card_of_injective pair inj
    rw [card1, card2, Nat.pow_le_pow_iff_left Nat.card_pos.ne',
      Nat.pow_le_pow_iff_right hp.one_lt] at bound
    exact bound
  constructor
  rotate_left
  · intro eq b hb hm
    have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
      ⟨inj, by rw [card1, card2, eq]⟩).2
    obtain ⟨u,hu⟩ := sur (⟨b,hb⟩,⟨_,(LinearMap.range F).neg_mem hm⟩)
    have h := de u
    rw [hu] at h
    change twist β B b + -twist β B b = defect β D B (lift u) at h
    rw [add_neg_cancel] at h
    have eu : u = 0 := by
      apply defect_injective hW σ hs
      change defect β D B (lift u) = _
      rw [← h]
      funext t
      simp [defect]
    have e := congrArg (fun z : LinearMap.ker F × LinearMap.range F => z.1.val) hu
    change conv D (lift u) = b at e
    rw [← e,eu]
    ext; simp [conv,lift]
  intro eq s hmem
  have sur := ((Nat.bijective_iff_injective_and_card pair).mpr
    ⟨inj, by rw [card1, card2, eq]⟩).2
  obtain ⟨u,hu⟩ := sur (0, ⟨_, hmem⟩)
  have h := de u
  rw [hu] at h
  change twist β B 0 + (fun _ => s) = defect β D B (lift u) at h
  have hz : twist β B 0 = 0 := by ext; simp [twist]
  rw [hz, zero_add] at h
  have eu : (fun _ : W => u 1) = u := by
    have fix (x : W) : (fun y => u (y * x)) = u := by
      apply defect_injective hW σ hs
      funext t
      change defect β D B (fun z => σ (u (z * x))) t = defect β D B (lift u) t
      rw [← h]
      simpa only [lift, defect, mul_assoc] using congrFun h.symm (t * x)
    funext x
    have e : u (1 * x) = u 1 := congrFun (fix x) 1
    simpa using e.symm
  rw [← eu] at h
  change (fun _ : W => s) = defect β D B (fun _ => σ (u 1)) at h
  rw [defect_const] at h
  exact ⟨_, congrFun h.symm 1⟩
variable {γ : W → W → ZMod p}
lemma affine_lift (R : Resolution ρ D B ι) (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (s d : Col p r) (hz : obstruction β D B s + obstruction γ D B d = 0)
    (b : Col p h) :
    ∃ u, ∀ t, conv D u t = potential β D s t + potential γ D d t + b := by
  have he : conv B (fun t => potential β D s t + potential γ D d t + b) = 0 := by
    funext t
    have e1 := congrFun (potential_const R.toComplexPair hβ s) t
    have e2 := congrFun (potential_const R.toComplexPair hγ d) t
    simp only [conv] at e1 e2
    simp only [conv, map_add, Finset.sum_add_distrib, R.augB, add_zero, e1, e2,
      hz, Pi.zero_apply]
  obtain ⟨u,hu⟩ := R.exactB _ he
  exact ⟨u, congrFun hu⟩
lemma solution_of_lift [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, conv D u t = potential β D s t + potential γ D d t + b) :
    ∃ z : Fibre ρ β γ v, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s + γ t x • d - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s + γ t x • d - (u (t * x) - u t)
  have hs : conv D (fun _ => s) = 0 := funext fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : conv D (f x) = 0 := by
    funext t
    change conv D (f x) t = 0
    calc
      _ = conv D (fun z => β z x • s) t + conv D (fun z => γ z x • d) t -
          (conv D u (t * x) - conv D u t) := by
        simp only [conv, f, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc]
      _ = 0 := by
        rw [potential_diff R.toComplexPair hβ, potential_diff R.toComplexPair hγ, hu, hu]
        abel
  choose g hg using fun x => (R.exactD _).mp (hker x)
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, congrFun hl, fun x => congrFun (hg x)⟩
  · intro x
    exact R.inj (funext fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [one_mul] at h
    simpa [hg, f, (hβ.1 t).2, (hγ.1 t).2] using (add_eq_left.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.mul, R.equivariant, R.power, R.power, hl, hd, hg, hg, hg]
    have e1 : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← add_smul, ← add_smul, hβ.2]
    have e2 : γ t x • d + γ (t * x) y • d = γ x y • d + γ t (x * y) • d := by
      rw [← add_smul, ← add_smul, hγ.2]
    dsimp only [f]
    rw [mul_assoc, eq_sub_iff_add_eq.mpr e1, eq_sub_iff_add_eq.mpr e2]
    abel
lemma lift_count [Finite V] [NeZero p] (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card (LinearMap.ker (obstruction β D B)) * (p ^ h * Nat.card V) ≤
      Nat.card (Fibre ρ β γ v) * p ^ r := by
  let S := LinearMap.ker (obstruction β D B)
  let X := S × Col p h × V
  have hzero (s : S) : obstruction β D B (a + s.val) + obstruction γ D B d = 0 := by
    rw [map_add, LinearMap.mem_ker.mp s.property, add_zero, ha]
  choose w hw using fun s : S => affine_lift R hβ hγ _ _ (hzero s)
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : conv D (u x) t =
      potential β D (a + x.1.val) t + potential γ D d t + x.2.1 := by
    have hz := R.vanish x.2.2 t
    simp only [conv] at hz
    simpa only [conv, u, map_add, Finset.sum_add_distrib, hz, add_zero] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X =>
    solution_of_lift R hβ hγ v d hd (a + x.1.val) x.2.1 (u x) (hu x)
  let F (x : X) : Fibre ρ β γ v × Col p r := (z x, u x 1)
  have inj : Function.Injective F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := Prod.mk.inj he
    have hss : s = s' := Subtype.ext (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact add_left_cancel hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, one_mul] at hh
      exact (sub_left_inj.mp (sub_right_inj.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [funext heq, hu] at hh
      exact (add_left_cancel hh).symm
    subst b'
    have hl : l = l' := R.inj (funext fun t => add_left_cancel (heq t))
    rw [hl]
  have hcard := Nat.card_le_card_of_injective F inj
  simpa only [X, S, Col, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hcard
lemma fibre_lower [Finite V] (hp : p.Prime) (R : Resolution ρ D B ι)
    (hβ : ScalarClass β) (hγ : ScalarClass γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : obstruction β D B a + obstruction γ D B d = 0) :
    Nat.card V * p ^ h ≤ Nat.card (Fibre ρ β γ v) * p ^ obsRank β D B := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := (obstruction β D B).finrank_range_add_finrank_ker
  rw [show Module.finrank (ZMod p) (Col p r) = r by simp [Col]] at hn
  change obsRank β D B + _ = r at hn
  let k := Module.finrank (ZMod p) (LinearMap.ker (obstruction β D B))
  have hle := lift_count R hβ hγ v d hd a ha
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    show p ^ r = p ^ obsRank β D B * p ^ k by rw [← pow_add, hn]] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos k)
  rw [mul_assoc (Nat.card (Fibre ρ β γ v)), mul_comm _ (p ^ k), mul_comm (Nat.card V)]
  exact hle
end Regular
lemma affine_count [Finite W] [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1)
    (ρ : W →* MulAut V) {β γ : W → W → ZMod p} (hβ : ScalarClass β) (hγ : ScalarClass γ)
    (h : Nat.card (Fibre ρ β γ 1) ≤ Nat.card V) (t : V) (ht : ∀ x, ρ x t = t) :
    Nat.card V ≤ Nat.card (Fibre ρ β γ t) := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, m, j, D, B, ι, R⟩ := regular_resolution hp hW hc he ρ
  obtain ⟨hupper,hlift,_⟩ := derivative_bound hp hW R.toComplexPair hβ
  have h1 (x) : ι 1 x = 0 := by
    have e := R.mul (1 : V) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := fibre_lower hp R hβ hγ 1 0 h1 0 (by simp)
  have eq : obsRank β D B = m := by
    apply le_antisymm hupper
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    exact Nat.le_of_mul_le_mul_left
      (hlow.trans (Nat.mul_le_mul_right _ h)) Nat.card_pos
  let d := ι t 1
  have hd (x) : ι t x = d := by
    have h := R.equivariant x t 1
    rw [ht, one_mul] at h
    exact h.symm
  obtain ⟨s,hs⟩ := hlift eq (obstruction γ D B d)
    ⟨potential γ D d, potential_const R.toComplexPair hγ d⟩
  have hh := fibre_lower hp R hβ hγ t d hd (-s) (by rw [map_neg, hs, neg_add_cancel])
  rw [eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hp.pos _)
lemma scalar_add [NeZero p] {s : V} (hs : s ^ p = 1) (i j : ZMod p) :
    s ^ (i + j).val = s ^ i.val * s ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) hs
structure Coordinates (J K : Subgroup P) (q : P →* W)
    (β : W → W → ZMod p) (coord : P → ZMod p) : Prop where
  zero : ∀ x ∈ J, coord x = 0
  unit : ∃ x ∈ K, coord x = 1
  factor : ∀ x y, coord (x * y) = coord x + coord y + β (q x) (q y)
lemma coordinates [Finite P] [N.Normal] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hjk : J ⊔ K = N) (hi : J.relIndex N = p) :
    ∃ β coord, Coordinates J K (QuotientGroup.mk' N) β coord ∧ ScalarClass (p := p) β := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := QuotientGroup.mk' J
  let A := N.map r
  have ha : Nat.card A = p := by
    have hr := relIndex_ker N r
    rw [show r.ker = J from QuotientGroup.ker_mk' _, hi] at hr
    exact hr.symm
  have an : A.Normal := Normal.map inferInstance r (QuotientGroup.mk'_surjective J)
  obtain ⟨z, hz, hzc, hzo⟩ := central_line hp (hP.to_quotient J) an
    (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ center (P ⧸ J) := by
    have hza : zpowers z = A := eq_of_le_of_card_ge (zpowers_le.mpr hz)
      (by rw [Nat.card_zpowers, hzo, ha])
    exact hza ▸ zpowers_le.mpr hzc
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let f := (r.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  let u := E.toMonoidHom.comp f
  have hinv (g : P) (x : N) : u (MulAut.conjNormal g x) = u x := by
    apply congrArg E
    apply Subtype.ext
    change r (g * x.val * g⁻¹) = r x.val
    have hx : r x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp (hle hx), mul_inv_cancel_right]
  let q := QuotientGroup.mk' N
  have hmem (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  choose s hs using sur
  let t : P ⧸ N → P := fun x => if x = 1 then 1 else s x
  have ht (x) : q (t x) = x := by
    unfold t
    split
    · rename_i h; rw [map_one, h]
    · exact hs x
  have ht1 : t 1 = 1 := if_pos rfl
  let n (x : P) : N := ⟨x * (t (q x))⁻¹, (hmem _).mp (by rw [map_mul, map_inv, ht, mul_inv_cancel])⟩
  let coord (x : P) := (u (n x)).toAdd
  let β (x y : P ⧸ N) := coord (t x * t y)
  have hcoord (x : N) : coord x = (u x).toAdd := by
    have h : n x = x := Subtype.ext (by
      change x.val * (t (q x.val))⁻¹ = x.val
      rw [(hmem _).mpr x.property, ht1, inv_one, mul_one])
    simp only [coord, h]
  have ht0 (x) : coord (t x) = 0 := by
    have h : n (t x) = 1 := Subtype.ext (by
      change t x * (t (q (t x)))⁻¹ = 1
      rw [ht, mul_inv_cancel])
    simp [coord, h]
  have fac (x y : P) : coord (x * y) = coord x + coord y + β (q x) (q y) := by
    have h : n (x * y) = n x * MulAut.conjNormal (t (q x)) (n y) * n (t (q x) * t (q y)) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, n, map_mul, ht]
      group
    simp only [β, coord, h, map_mul, hinv, toAdd_mul]
  have sc : ScalarClass β := by
    refine ⟨fun x => by simp [β, ht1, ht0], fun x y z => ?_⟩
    have hh := congrArg coord (mul_assoc (t x) (t y) (t z))
    simp only [fac, map_mul, ht, ht0, zero_add, add_zero] at hh
    exact hh
  have zero (x) (hx : x ∈ J) : coord x = 0 := by
    have hxN := hjk.le (mem_sup_left hx)
    rw [hcoord ⟨x, hxN⟩, toAdd_eq_zero]
    change E _ = 1
    rw [← map_one E, E.injective.eq_iff, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hx
  refine ⟨β, coord, ⟨zero, ?_, fac⟩, sc⟩
  obtain ⟨⟨_,x,hx,rfl⟩, hx'⟩ := E.surjective (Multiplicative.ofAdd 1)
  have h1 : coord x = 1 := (hcoord ⟨x,hx⟩).trans (congrArg Multiplicative.toAdd hx')
  obtain ⟨j,hj,k,hk,rfl⟩ := mem_sup_of_normal_left.mp (hjk.ge hx)
  rw [fac, zero _ hj, (hmem _).mpr (hjk.le (mem_sup_left hj)), (sc.1 _).1,
    zero_add, add_zero] at h1
  exact ⟨k,hk,h1⟩
lemma shift_of_cocycle [Finite P] [L.Normal] {H : Subgroup P} (lh : L ≤ H)
    (c : P → L) (hfix : ∀ x ∈ H, c x = 1)
    (hcent : ∀ x ∈ N, (c x).val ∈ center P)
    (hmul : ∀ x y, c (x * y) = c x * MulAut.conjNormal x (c y)) :
    ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c x).val * x := by
  let α : P →* P := {
    toFun := fun x => (c x).val * x
    map_one' := by simp [hfix _ H.one_mem]
    map_mul' := by
      intro x y
      rw [hmul, Subgroup.coe_mul, MulAut.conjNormal_apply]
      group }
  have fix (x) (hx : x ∈ H) : α x = x := by
    change (c x).val * x = x
    simp [hfix x hx]
  have inj : Function.Injective α := by
    intro x y e
    have he : x * y⁻¹ ∈ H := by
      change (c x).val * x = (c y).val * y at e
      exact lh (show x * y⁻¹ ∈ L from by
        have ht : x * y⁻¹ = (c x).val⁻¹ * (c y).val := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
          exact e
        rw [ht]
        exact L.mul_mem (L.inv_mem (c x).property) (c y).property)
    apply mul_inv_eq_one.mp
    rw [← fix _ he, map_mul, map_inv, e, mul_inv_cancel]
  let a : MulAut P := MulEquiv.ofBijective α
    ((Nat.bijective_iff_injective_and_card α).mpr ⟨inj, rfl⟩)
  have move (x) : a x * x⁻¹ = (c x).val := mul_inv_cancel_right _ _
  exact ⟨⟨a, fun x => (move x).symm ▸ (c x).property,
    fun x hx => (move x).symm ▸ hcent x hx, fix⟩, fun _ => rfl⟩
lemma fibre_bound [Finite P] [L.Normal] {H : Subgroup P} (hp : p.Prime)
    (he : IsElemAb p L) (lh : L ≤ H) (hj : H ≤ J) (hjk : J ⊔ K = N)
    (q : P →* W) (sur : Function.Surjective q) (hker : ∀ x ∈ N, q x = 1)
    (ρ : W →* MulAut L) (hρ : ∀ x, ρ (q x) = MulAut.conjNormal x)
    {β γ : W → W → ZMod p} {b g : P → ZMod p}
    (hb : Coordinates J K q β b) (hg : ∀ x y, g (x*y) = g x + g y + γ (q x) (q y))
    {T : Type} (t : T → L) (hi : Function.Injective t)
    (sep : Coordinates K J q γ g ∨ ∀ u, t u = 1)
    (ht : ∀ u x, ρ x (t u) = t u) (hz : ∀ u x, x ∈ H → t u ^ (g x).val = 1) :
    Nat.card (Σ u, Fibre ρ β γ (t u)) ≤ Nat.card (shiftGroup N L H lh) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun a d => Subtype.ext (he.1 _ a.property _ d.property) }
  have exp (a : L) : a ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ a.property)
  have cent (a : L) (ha : ∀ x, ρ x a = a) : a.val ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have e := ha (q x)
    rw [hρ] at e
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e)
  let D := Σ u, Fibre ρ β γ (t u)
  let c (w : D) (x : P) := w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val * w.2.val.2 (q x)
  have cn (w : D) (x) (hx : x ∈ N) :
      c w x = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val := by
    simp only [c, hker x hx, w.2.property.2.1, mul_one]
  have ex (w : D) : ∃ a : shiftGroup N L H lh, ∀ x, a.val x = (c w x).val * x := by
    apply shift_of_cocycle lh (c w)
    · intro x hx
      have h := hj hx
      rw [cn w x (hjk.le (mem_sup_left h)), hb.zero x h, ZMod.val_zero, pow_zero,
        one_mul, hz _ _ hx]
    · intro x hx
      rw [cn w x hx]
      apply cent
      intro y
      rw [map_mul, map_pow, map_pow, w.2.property.1, ht]
    · intro x y
      have hw := w.2.property.2.2 (q x) (q y)
      simp only [c, ← hρ, hb.factor, hg, scalar_add (exp _), map_mul, map_pow,
        w.2.property.1, ht]
      calc
        _ = w.2.val.1 ^ (b x).val * t w.1 ^ (g x).val *
            (w.2.val.1 ^ (b y).val * t w.1 ^ (g y).val) *
            (w.2.val.1 ^ (β (q x) (q y)).val * t w.1 ^ (γ (q x) (q y)).val *
            w.2.val.2 (q x * q y)) := by ac_rfl
        _ = _ := by rw [← hw, mul_mul_mul_comm]
  choose a ha using ex
  apply Nat.card_le_card_of_injective a
  intro w v e
  have ec (x) : c w x = c v x := by
    apply Subtype.ext
    apply mul_right_cancel (b := x)
    rw [← ha, ← ha, e]
  obtain ⟨y,hy,ey⟩ := hb.unit
  have hyN := hjk.le (mem_sup_right hy)
  have eu : w.1 = v.1 := by
    apply hi
    rcases sep with hs|hs
    · obtain ⟨x,hx,ex⟩ := hs.unit
      have hxN := hjk.le (mem_sup_left hx)
      simpa only [cn w x hxN, cn v x hxN, hb.zero x hx, ex, ZMod.val_zero, ZMod.val_one,
        pow_zero, pow_one, one_mul] using ec x
    · rw [hs,hs]
  have es : w.2.val.1 = v.2.val.1 := by
    simpa only [cn w y hyN, cn v y hyN, eu, ey, ZMod.val_one, pow_one, mul_left_inj]
      using ec y
  have ef : w.2.val.2 = v.2.val.2 := by
    funext z
    obtain ⟨r,rfl⟩ := sur z
    have h := ec r
    simp only [c, es, eu, mul_right_inj] at h
    exact h
  obtain ⟨u,w⟩ := w
  obtain ⟨u',v⟩ := v
  change u = u' at eu
  subst u'
  exact congrArg (Sigma.mk u) (Subtype.ext (Prod.ext es ef))
section Modules
variable {F : Type} [CommGroup F]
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
end Modules
lemma shift_saturation [Finite P] [N.Normal] [L.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (he : IsElemAb p L) (hlj : L ≤ J) (hjn : J ≤ N)
    (ρ : (P ⧸ N) →* MulAut L) (hρ : ∀ x, ρ (QuotientGroup.mk' N x) = MulAut.conjNormal x)
    {β : (P ⧸ N) → (P ⧸ N) → ZMod p} {b : P → ZMod p}
    (hb : Coordinates J N (QuotientGroup.mk' N) β b) (hβ : ScalarClass β)
    [Fintype (P ⧸ N)] {r h j : ℕ} {D : Coeff (P ⧸ N) p r h} {B : Coeff (P ⧸ N) p h j}
    {ι : L → (P ⧸ N) → Col p r} (res : Resolution ρ D B ι)
    (hu : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card (shiftGroup N L J hlj) = Nat.card L ∧ obsRank β D B = h := by
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have hbnd : Nat.card (Fibre ρ β β 1) ≤ Nat.card (shiftGroup N L J hlj) := by
    have h1 := fibre_bound hp he hlj le_rfl (sup_eq_right.mpr hjn) q
      (QuotientGroup.mk'_surjective N) hker ρ hρ hb hb.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1
  have h1 (x) : ι 1 x = 0 := by
    have e := res.mul (1 : L) 1 x
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  have hlow := (fibre_lower hp res hβ hβ 1 0 h1 0 (by simp)).trans
    (Nat.mul_le_mul_right _ hbnd)
  have ub := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).1
  have eq : obsRank β D B = h := le_antisymm ub ((Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_mul_le_mul_left (hlow.trans (Nat.mul_le_mul_right _ hu)) Nat.card_pos))
  rw [eq] at hlow
  exact ⟨le_antisymm hu (Nat.le_of_mul_le_mul_right hlow (pow_pos hp.pos _)),eq⟩
lemma contracted [Fintype W] {r h j : ℕ} {D : Coeff W p r h} {B : Coeff W p h j}
    {ρ : W →* MulAut V} {ι : V → W → Col p r} (res : Resolution ρ D B ι)
    (q : P →* W) (sur : Function.Surjective q)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hz : ∀ x, conv B (f x) = 0) (b : Col p h)
    (hk : ∀ x, q x = 1 → ∀ t, f x t = c x • b) :
    twist β B (fun _ => b) ∈ LinearMap.range (clinear B) := by
  have sur' := sur
  choose s hs using sur
  let v (t : W) := f (s t) 1 - c (s t) • b
  have hv (x : P) : v (q x) = f x 1 - c x • b := by
    let n := x * (s (q x))⁻¹
    have hn : q n = 1 := by simp [n,hs]
    have e : x = n * s (q x) := by simp [n]
    have e1 := hf n (s (q x)) 1
    have e2 := hc.factor n (s (q x))
    rw [← e,hk n hn,hn,mul_one] at e1
    rw [← e,hn,(hβ.1 _).1,add_zero] at e2
    unfold v
    rw [e1,e2,add_smul]
    abel
  have step (x : P) (a : W) :
      β a (q x) • b = f x a - c x • b - (v (a * q x) - v a) := by
    have e := hv (s a * x)
    rw [map_mul,hs,hf,hs,one_mul,hc.factor,hs,add_smul,add_smul] at e
    rw [e]
    unfold v
    abel
  obtain ⟨w,hw⟩ := res.constantsB (conv B v 1)
  refine ⟨w-v,?_⟩
  rw [map_sub]
  change conv B w - conv B v = _
  rw [hw]
  funext t
  obtain ⟨x,rfl⟩ := sur' t
  have e := congrFun (hz x) 1
  simp only [conv,mul_one,Pi.zero_apply] at e
  simp only [twist, ← map_smul,step,map_sub,Finset.sum_sub_distrib,e,res.augB,
    conv,mul_one,Pi.sub_apply]
  abel
lemma induced_cocycle [N.Normal] [J.Normal] (hp : p.Prime) (hn : IsElemAb p N)
    (hjn : J ≤ N) {r : ℕ} (q : P →* W) (sur : Function.Surjective q)
    (hk : ∀ x, q x = 1 ↔ x ∈ N) (ι : J → W → Col p r)
    (hm : ∀ x y t, ι (x*y) t = ι x t + ι y t)
    (he : ∀ x (a : J) t, ι (MulAut.conjNormal x a) t = ι a (t * q x)) :
    ∃ F : P → W → Col p r, (∀ x y t, F (x*y) t = F x t + F y (t*q x)) ∧
      ∀ a : J, F a = ι a := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hn.1 _ a.property _ b.property) }
  obtain ⟨π,hπ⟩ := retractEA hp (fun x : N => Subtype.ext
    (show (x : P) ^ p = 1 from hn.2 x x.property)) (J.subgroupOf N)
  let proj (a : N) : J := ⟨(π a).val.val,(π a).property⟩
  have hproj (a b : N) : proj (a*b) = proj a * proj b := by
    apply Subtype.ext
    change (π (a*b)).val.val = _
    rw [map_mul]; rfl
  choose s hs using sur
  let n (x : P) (t : W) : N := ⟨s t * x * (s (t*q x))⁻¹,
    (hk _).mp (by simp only [map_mul,map_inv,hs,mul_inv_cancel])⟩
  refine ⟨fun x t => ι (proj (n x t)) 1,?_,?_⟩
  · intro x y t
    have h : n (x*y) t = n x t * n y (t*q x) := by
      apply Subtype.ext
      simp only [n,map_mul,Subgroup.coe_mul,mul_assoc]
      group
    dsimp only
    rw [h,hproj,hm]
  intro a
  funext t
  have eq : proj (n a t) = MulAut.conjNormal (s t) a := by
    let j := MulAut.conjNormal (s t) a
    let u : J.subgroupOf N := ⟨⟨j.val,hjn j.property⟩,j.property⟩
    have hn : n a t = u.val := Subtype.ext (by
      change s t * a.val * (s (t*q a))⁻¹ = s t * a.val * (s t)⁻¹
      rw [(hk _).mpr (hjn a.property),mul_one])
    apply Subtype.ext
    change (π (n a t)).val.val = _
    rw [hn,hπ]
  dsimp only
  rw [eq,he,hs,one_mul]
lemma restricted_scalar [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [J.Normal] (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (q : P →* W) (sur : Function.Surjective q) (hk : ∀ x, q x = 1 ↔ x ∈ N)
    (hc : Coordinates J N q β c) (hβ : ScalarClass β)
    {h : ℕ} (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hj : ∀ x ∈ J, ∀ t, f x t = 0) (e : P) (hen : e ∈ N) (heu : c e = 1) :
    ∀ x, q x = 1 → ∀ t, f x t = c x • f e 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have qe := (hk e).mpr hen
  have con (t : W) : f e t = f e 1 := by
    obtain ⟨g,rfl⟩ := sur t
    have h := commutator_le.mp hz g (mem_top _) e hen
    have eq := hf ⁅g,e⁆ (e*g) 1
    rw [show ⁅g,e⁆ * (e*g) = g*e by rw [commutatorElement_def]; group,
      hj _ h, (hk _).mpr (hjn h), mul_one, zero_add, hf, hf, qe, one_mul, one_mul,
      add_comm (f e 1)] at eq
    exact add_left_cancel eq
  have hej : e ∉ J := fun h => one_ne_zero (heu.symm.trans (hc.zero e h))
  have join : zpowers e ⊔ J = N := by
    apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hen) hjn)
    rw [← card_index hjn,hi,← card_index (show J ≤ zpowers e ⊔ J from le_sup_right)]
    exact Nat.mul_le_mul_left _ (prime_step hp hP
      (fun h => hej (h (mem_sup_left (mem_zpowers e)))))
  intro x hx t
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (join.ge ((hk x).mp hx))
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hw
  have en (n : ℕ) : f (e^n) t = c (e^n) • f e 1 := by
    induction n with
    | zero => rw [pow_zero,hj _ J.one_mem,hc.zero _ J.one_mem,zero_smul]
    | succ n ih =>
      rw [pow_succ,hf,ih,con (t*q (e^n)),hc.factor,qe,(hβ.1 _).2,add_zero,heu,
        add_smul,one_smul]
  rw [hf,hj _ hy,add_zero,hc.factor,hc.zero _ hy,(hk _).mpr (hjn hy),
    (hβ.1 _).2,add_zero,add_zero,en]
set_option maxHeartbeats 1000000 in
lemma strict_shift [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hn' : IsElemAb p N) (he : IsElemAb p J)
    (hc : J ≤ centralizer (N : Set P)) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J) :
    Nat.card J < Nat.card (shiftGroup N J J le_rfl) := by
  classical
  by_contra! hu
  let : Fintype (P ⧸ N) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  have hk (x) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := J)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := J)) le
  obtain ⟨β,c,hc',hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
  obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
    (fun x y : J => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : J => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
  have eq := (shift_saturation hp hP he le_rfl hjn ρ (fun _ => rfl) hc' hβ res hu).2
  obtain ⟨F,hF,hJ⟩ := induced_cocycle hp hn' hjn q sur hk ι res.mul
    (fun x => res.equivariant (q x))
  let f (x : P) := conv D (F x)
  have hf (x y : P) (t) : f (x*y) t = f x t + f y (t*q x) := by
    simp only [f,conv,hF,map_add,Finset.sum_add_distrib,mul_assoc]
  have hzero (x : P) (hx : x ∈ J) (t) : f x t = 0 := by
    unfold f
    rw [hJ ⟨x,hx⟩]
    exact res.vanish _ _
  obtain ⟨e,hen,heu⟩ := hc'.unit
  have heq := restricted_scalar hp hP hjn hi hz q sur hk hc' hβ f hf hzero e hen heu
  have he1 : f e = fun _ => f e 1 := funext fun t => by
    simpa only [heu,one_smul] using heq e ((hk _).mpr hen) t
  have hmem := contracted res q sur hc' hβ f hf (fun x => res.zero (F x)) (f e 1) heq
  rw [← he1] at hmem
  have he0 := (derivative_bound hp (hP.to_quotient N) res.toComplexPair hβ).2.2
    eq (f e) (res.zero _) hmem
  obtain ⟨a,ha⟩ := (res.exactD (F e)).mp he0
  have ea : F a = F e := (hJ a).trans ha
  let z := e * (a : P)⁻¹
  have zn : z ∈ N := N.mul_mem hen (N.inv_mem (hjn a.property))
  have f1 (t) : F 1 t = 0 := by
    have h := hF 1 1 t
    rw [one_mul,map_one,mul_one] at h
    exact add_eq_left.mp h.symm
  have zf (t) : F z t = 0 := by
    have h := hF (a : P) (a : P)⁻¹ t
    rw [mul_inv_cancel,f1,(hk _).mpr (hjn a.property),mul_one,ea] at h
    unfold z
    rw [hF,(hk _).mpr hen,mul_one]
    exact h.symm
  have zc : z ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    have mem := commutator_le.mp hz g (mem_top _) z zn
    have zero : F ⁅g,z⁆ = F 1 := by
      funext t
      have h := hF ⁅g,z⁆ (z*g) t
      rw [show ⁅g,z⁆ * (z*g) = g*z by rw [commutatorElement_def]; group,
        (hk _).mpr (hjn mem),mul_one,hF g z,hF z g,(hk _).mpr zn,mul_one,zf,zf,
        add_zero,zero_add] at h
      rw [f1]
      exact add_eq_right.mp h.symm
    have hz' : (⟨⁅g,z⁆,mem⟩ : J) = 1 := res.inj
      ((hJ _).symm.trans (zero.trans (hJ 1)))
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hz')
  have ez := J.mul_mem (hs z zc (hn'.2 z zn)) a.property
  rw [show z * (a : P) = e by simp [z]] at ez
  exact one_ne_zero (heu.symm.trans (hc'.zero _ ez))
end Plane
lemma plane_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hk : K.Normal) (hl : L.Normal)
    (he : IsElemAb p L) (hc : L ≤ centralizer (N : Set P))
    (hs : ∀ z ∈ center P, z ^ p = 1 → z ∈ L)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hlj : L ≤ J) (hlk : L ≤ K)
    (h : Nat.card (shiftGroup N L J hlj) ≤ Nat.card L) :
    Nat.card L * sCard p P ≤ Nat.card (shiftGroup N L (J ⊓ K) (le_inf hlj hlk)) := by
  classical
  let q := QuotientGroup.mk' N
  have hker (x) (hx : x ∈ N) : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hc a.property x hx, mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
  have hρ (x) : ρ (q x) = MulAut.conjNormal x := rfl
  obtain ⟨β,b,hb,hβ⟩ := coordinates hp hP hjk hij
  obtain ⟨γ,g,hg,hγ⟩ := coordinates hp hP ((sup_comm K J).trans hjk) hik
  have atOne : Nat.card (Fibre ρ β γ 1) ≤ Nat.card L := by
    have h1 := fibre_bound hp he hlj le_rfl hjk q sur hker ρ hρ hb hg.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Subsingleton.elim _ _)
      (Or.inr (fun _ => rfl)) (fun _ _ => map_one _) (fun _ _ _ => one_pow _)
    simpa only [Nat.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
      one_smul] using h1.trans h
  let T := {z : P // z ∈ center P ∧ z ^ p = 1}
  let : Fintype T := Fintype.ofFinite _
  let t : T → L := fun u => ⟨u.val, hs u.val u.property.1 u.property.2⟩
  have ht (u : T) (x) : ρ x (t u) = t u := by
    obtain ⟨x,rfl⟩ := sur x
    rw [hρ]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, mem_center_iff.mp (show (t u).val ∈ center P from u.property.1),
      mul_inv_cancel_right]
  have hlow (u : T) := affine_count hp (hP.to_quotient N)
    (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
    (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property))
    ρ hβ hγ atOne (t u) (ht u)
  refine le_trans ?_ (fibre_bound hp he (le_inf hlj hlk) inf_le_left hjk q sur hker ρ hρ hb hg.factor
    t (fun _ _ e => Subtype.ext (congrArg (fun a : L => a.val) e)) (Or.inl hg) ht
    (fun u x hx => by rw [hg.zero x hx.2, ZMod.val_zero, pow_zero]))
  rw [Nat.card_sigma]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hlow u))
  change Nat.card L * Nat.card T ≤ ∑ _u : T, Nat.card L
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := T),
    mul_comm]
lemma separating_plane [Finite P] (hp : p.Prime)
    (hkn : K ≤ N) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ K) (hpw : ∀ n ∈ N, n ^ p ∈ K)
    {x : P} (hxn : x ∈ N) (hxk : x ∉ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ x ∉ J ∧ zpowers x ⊔ J = N := by
  let s : Set ℕ := {i | ∃ J : Subgroup P, Nat.card J = i ∧ K ≤ J ∧ J ≤ N ∧ x ∉ J}
  have hs : s.Nonempty := ⟨_, K, rfl, le_rfl, hkn, hxk⟩
  have hb : BddAbove s := by
    refine ⟨Nat.card N, ?_⟩
    rintro _ ⟨J, rfl, _, hj, _⟩
    exact card_le_of_le hj
  obtain ⟨J, he, hkj, hjn, hxj⟩ := Nat.sSup_mem hs hb
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
  have idx (y : P) (hy : y ∈ N) (hyj : y ∉ J) : J.relIndex (zpowers y ⊔ J) = p := by
    rw [relIndex_sup_right]
    have hpow : (QuotientGroup.mk' J y) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (hkj (hpw y hy))
    have hne' : QuotientGroup.mk' J y ≠ 1 := fun h => hyj ((QuotientGroup.eq_one_iff _).mp h)
    have hi := relIndex_ker (zpowers y) (QuotientGroup.mk' J)
    rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at hi
    have : Fact p.Prime := ⟨hp⟩
    exact hi.trans (orderOf_eq_prime hpow hne')
  have hall : zpowers x ⊔ J = N := by
    refine le_antisymm (sup_le (zpowers_le.mpr hxn) hjn) ?_
    intro y hy
    by_cases hyj : y ∈ J
    · exact mem_sup_right hyj
    have hx' : x ∈ zpowers y ⊔ J := by
      by_contra hn
      have hm := le_csSup hb (show Nat.card ↥(zpowers y ⊔ J) ∈ s from
        ⟨_, rfl, hkj.trans le_sup_right, sup_le (zpowers_le.mpr hy) hjn, hn⟩)
      exact hyj ((eq_of_le_of_card_ge le_sup_right (hm.trans he.ge)).ge
        (mem_sup_left (mem_zpowers y)))
    have hxy : zpowers x ⊔ J = zpowers y ⊔ J := by
      apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hx') le_sup_right)
      rw [← card_index (show J ≤ zpowers y ⊔ J from le_sup_right), idx y hy hyj,
        ← card_index (show J ≤ zpowers x ⊔ J from le_sup_right), idx x hxn hxj]
    exact hxy.ge (mem_sup_left (mem_zpowers y))
  exact ⟨J, hkj, hjn, by rw [← hall]; exact idx x hxn hxj, hxj, hall⟩
lemma layer_comm (b : Layers p N L K) : ⁅(⊤ : Subgroup P),N⁆ ≤ K := by
  rw [b.base]
  exact le_sup_right.trans le_sup_left
lemma layer_cent (b : Layers p N L K) : L ≤ centralizer (N : Set P) :=
  fun _ h => ((b.soc _).mp h).2.1
lemma single_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p) :
    Nat.card L ≤ Nat.card (shiftGroup N L J (b.lk.trans hkj)) := by
  classical
  have hl := b.ln
  have hj : J.Normal := commutator_top_left_le_iff.mp
    ((commutator_mono le_rfl hjn).trans ((layer_comm b).trans hkj))
  by_cases hu : Nat.card (shiftGroup N L J (b.lk.trans hkj)) ≤ Nat.card L
  · have le : N ≤ (MulAut.conjNormal (H := L)).ker := by
      intro x hx
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, layer_cent b a.property x hx, mul_inv_cancel_right]
      rfl
    let ρ := QuotientGroup.lift N (MulAut.conjNormal (H := L)) le
    let : Fintype (P ⧸ N) := Fintype.ofFinite _
    have he := socle_elem b
    obtain ⟨β,c,hc,hβ⟩ := coordinates hp hP (sup_eq_right.mpr hjn) hi
    obtain ⟨r,h,j,D,B,ι,res⟩ := regular_resolution hp (hP.to_quotient N)
      (fun x y : L => Subtype.ext (he.1 _ x.property _ y.property))
      (fun x : L => Subtype.ext (by rw [Subgroup.coe_pow]; exact he.2 _ x.property)) ρ
    exact (shift_saturation hp hP he (b.lk.trans hkj) hjn ρ (fun _ => rfl) hc hβ res hu).1.ge
  exact le_of_not_ge hu
lemma saturated_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hkj : K ≤ J) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (he : Nat.card (shiftGroup N L J (b.lk.trans hkj)) = Nat.card L) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  have hz := layer_comm b
  suffices ∀ R : Subgroup P, ∀ hkr : K ≤ R, R ≤ J →
      Nat.card L * sCard p P ^ (Nat.log p (R.relIndex N) - 1) ≤
        Nat.card (shiftGroup N L R (b.lk.trans hkr)) from this K le_rfl hkj
  intro R
  induction R using WellFoundedGT.induction with
  | ind R ih =>
    intro hkr hrj
    by_cases hjr : J ≤ R
    · have er := le_antisymm hrj hjr
      subst R
      have elog : Nat.log p p = 1 := by simpa using Nat.log_pow hp.one_lt 1
      rw [hi, elog, Nat.sub_self, pow_zero, mul_one]
      exact he.ge
    obtain ⟨x,hx,hxr⟩ := Set.not_subset.mp (show ¬ (J : Set P) ⊆ R from hjr)
    have hr : R.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl (hrj.trans hjn)).trans (hz.trans hkr))
    have pw (n : P) (hn : n ∈ N) : n ^ p ∈ R := by
      apply hkr
      rw [b.base]
      exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
    let T := zpowers x ⊔ R
    have hrt : R < T := lt_of_le_not_ge le_sup_right
      (fun h => hxr (h (mem_sup_left (mem_zpowers x))))
    have htj : T ≤ J := sup_le (zpowers_le.mpr hx) hrj
    have hti : R.relIndex T = p := by
      have hpow : (QuotientGroup.mk' R x) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (pw x (hjn hx))
      have hne : QuotientGroup.mk' R x ≠ 1 :=
        fun h => hxr ((QuotientGroup.eq_one_iff _).mp h)
      have h := relIndex_ker (zpowers x) (QuotientGroup.mk' R)
      rw [QuotientGroup.ker_mk', MonoidHom.map_zpowers, Nat.card_zpowers] at h
      have : Fact p.Prime := ⟨hp⟩
      unfold T
      rw [relIndex_sup_right]
      exact h.trans (orderOf_eq_prime hpow hne)
    have e := relIndex_mul_relIndex R T N hrt.le (htj.trans hjn)
    have e' := relIndex_mul_relIndex T J N htj hjn
    rw [hti] at e
    rw [hi] at e'
    have epos : 0 < T.relIndex J := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← pow_index hp hP]
      exact pow_pos hp.pos _
    have lt : 1 ≤ Nat.log p (T.relIndex N) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one,← e']; exact Nat.le_mul_of_pos_left _ epos)
    have el : Nat.log p (R.relIndex N) = 1 + Nat.log p (T.relIndex N) := by
      apply Nat.pow_right_injective hp.one_lt
      dsimp only
      rw [pow_index hp hP, pow_add, pow_one, pow_index hp hP,e]
    have rem := ih T hrt (hkr.trans hrt.le) htj
    rw [show Nat.log p (R.relIndex N) - 1 = Nat.log p (T.relIndex N) - 1 + 1 by omega,
      pow_succ, ← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ rem).trans ?_
    obtain ⟨B,hrb,hbn,hbi,hxb,hjoin⟩ := separating_plane hp (hrj.trans hjn)
      (hz.trans hkr) pw (hjn hx) hxr
    have hb : B.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hbn).trans ((hz.trans hkr).trans hrb))
    have hj : J.Normal := commutator_top_left_le_iff.mp
      ((commutator_mono le_rfl hjn).trans (hz.trans hkj))
    have hjb : J ⊔ B = N := le_antisymm (sup_le hjn hbn)
      (hjoin.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))
    have hs (s : P) (hs : s ∈ center P) (hs' : s ^ p = 1) : s ∈ L :=
      (b.soc _).mpr ⟨hmn (max_contains hp hP hm hs'
        (fun y _ => mem_center_iff.mp hs y)), fun y _ => mem_center_iff.mp hs y, hs'⟩
    have hplane := plane_obstruction hp hP hn hj hb b.ln (socle_elem b) (layer_cent b)
      hs hjb hi hbi (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)) he.le
    let E := shiftGroup N L (J ⊓ B) (le_inf (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)))
    let F := shiftGroup N L T (b.lk.trans (hkr.trans hrt.le))
    let A := shiftGroup N L R (b.lk.trans hkr)
    have subE : E ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y ⟨hrj hy,hrb hy⟩⟩
    have subF : F ≤ A := fun _ h => ⟨h.1,h.2.1,fun y hy => h.2.2 y (hrt.le hy)⟩
    have hinter : E ⊓ F ≤ shiftGroup N L J (b.lk.trans hkj) := by
      intro a ha
      refine ⟨ha.1.1, ha.1.2.1, fun y hy => ?_⟩
      obtain ⟨l,hl,k,hk,rfl⟩ := mem_sup_of_normal_right.mp (hjoin.ge (hjn hy))
      have hk' : k ∈ J := (J.mul_mem_cancel_left (zpowers_le.mpr hx hl)).mp hy
      rw [map_mul, ha.2.2.2 l (mem_sup_left hl), ha.1.2.2 k ⟨hk',hk⟩]
    have hind : sCard p P ≤ F.relIndex E := by
      have hbound := (card_le_of_le hinter).trans he.le
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := L))
      exact hplane.trans ((card_inf_index E F).ge.trans (Nat.mul_le_mul_right _ hbound))
    have commute : E ≤ centralizer (F : Set (MulAut P)) := fun _ he _ hf =>
      (shift_properties (socle_elem b) (b.lk.trans hkr) N).elem.1 _ (subF hf) _ (subE he)
    exact (Nat.mul_le_mul_left (Nat.card F) hind).trans
      ((card_join commute).ge.trans (card_le_of_le (sup_le subE subF)))
lemma lifted_obstruction [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : IsNormalMax p M) (hj : J.Normal) (hjm : J ≤ M) (hi : J.relIndex M = p)
    (hs : ∀ x ∈ center P, x ^ p = 1 → x ∈ J) :
    Nat.card M ≤ Nat.card (shiftGroup M J J le_rfl) := by
  have hlt : J < M := ⟨hjm, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩
  obtain ⟨T,hjt,htm,hti,ht,_⟩ := invariant_section hp hP hP MulAut.conj hlt
    (fun g x hx => hj.conj_mem x hx g) (fun g x hx => hm.2.conj_mem x hx g)
  have et : J = T := eq_of_le_of_card_ge hjt (Nat.le_of_mul_le_mul_right
    (show Nat.card T * p ≤ Nat.card J * p by
      rw [← hti,card_index htm,hti,← hi,card_index hjm]) hp.pos)
  subst T
  have hz : ⁅(⊤ : Subgroup P),M⁆ ≤ J :=
    commutator_le.mpr fun g _ x hx => ht g x hx
  have ha : IsElemAb p J := ⟨fun x hx y hy => hm.1.1.1 x (hjm hx) y (hjm hy),
    fun x hx => hm.1.1.2 x (hjm hx)⟩
  have hc : J ≤ centralizer (M : Set P) :=
    fun x hx y hy => hm.1.1.1 y hy x (hjm hx)
  have lb := strict_shift hp hP hm.2 hj hm.1.1 ha hc hjm hi hs hz
  let D := shiftGroup M J J le_rfl
  have hd : IsPGroup p D := fun x => ⟨1,by
    rw [pow_one]; exact Subtype.ext ((shift_properties ha le_rfl M).elem.2 _ x.property)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,ed⟩ := hd.exists_card_eq
  obtain ⟨j,ej⟩ := (hP.to_subgroup J).exists_card_eq
  change Nat.card J < Nat.card D at lb
  rw [ej,ed] at lb
  change Nat.card M ≤ Nat.card D
  rw [← card_index hjm, hi, ej, ed, ← pow_succ]
  exact pow_le_pow_right₀ hp.one_lt.le (Nat.succ_le_iff.mpr ((pow_lt_pow_iff_right₀ hp.one_lt).mp lb))
lemma choose_character [Finite P] (hp : p.Prime)
    (b : Layers p N L K) (hmn : M ≤ N) (hne : ¬ M ≤ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ M ⊔ J = N := by
  obtain ⟨x, hx, hxk⟩ := Set.not_subset.mp (show ¬ (M : Set P) ⊆ K from hne)
  have pw (n : P) (hn : n ∈ N) : n ^ p ∈ K := by
    rw [b.base]
    exact mem_sup_right (subset_closure ⟨n,hn,rfl⟩)
  obtain ⟨J,hkj,hjn,hi,_,hall⟩ :=
    separating_plane hp b.knle (layer_comm b) pw (hmn hx) hxk
  refine ⟨J, hkj, hjn, hi, ?_⟩
  exact le_antisymm (sup_le hmn hjn) (hall.ge.trans (sup_le_sup_right (zpowers_le.mpr hx) _))
lemma conj_kernel : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · exact fun h y => (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · exact fun h => MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm
lemma conj_comm {a : MulAut P} {y : P} (hz : a y * y⁻¹ ∈ center P) :
    MulAut.conj y * a = a * MulAut.conj y := by
  rw [← conj_kernel, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hz
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulAut.mul_apply]
  conv_lhs => rw [← hz]
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
lemma shifts_comm {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    inn N ≤ centralizer (D : Set (MulAut P)) := by
  rintro _ ⟨n, hn, rfl⟩ a ha
  exact (conj_comm (d.central a ha n hn)).symm
lemma s_gt_one [Finite P] (hp : p.Prime) (hE : Edge p P) : 1 < sCard p P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hE.2.2.1 ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have := hE.1.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center P)
  have hz' : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
  have ho := orderOf_pow_orderOf_div (orderOf_pos (z : P)).ne' (hE.1.dvd_orderOf hz')
  obtain ⟨he, hn⟩ := orderOf_eq_prime_iff.mp ho
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨_, (center P).pow_mem z.property _, he⟩, ⟨1, one_mem _, one_pow _⟩,
      fun h => hn (congrArg Subtype.val h)⟩⟩
lemma twoChars [Finite P] [hp : Fact p.Prime] (hg : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ χ : P →* Cp p × Cp p, Function.Surjective χ ∧ frattini P ≤ χ.ker := by
  have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hs =>
    hn ⟨⟨fun _ _ => hs.elim _ _⟩⟩
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  have : Fact (Nat.card (Cp p)).Prime := ⟨hc.symm ▸ hp.out⟩
  have coatom : IsCoatom (⊥ : Subgroup (Cp p)) :=
    ⟨bot_ne_top, fun K h => K.eq_bot_or_eq_top_of_prime_card.resolve_left h.ne'⟩
  obtain ⟨f,hf⟩ := primeQuotient hg hc
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  obtain ⟨x,rfl⟩ := hf a
  rcases eq_top_or_exists_le_coatom (zpowers x) with h|⟨U,hu,hx⟩
  · exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩).isMulCommutative).elim
  have := hg.isNilpotent
  have : U.Normal := NormalizerCondition.normal_of_coatom U
    Group.normalizerCondition_of_isNilpotent hu
  have : Nontrivial (P ⧸ U) := not_subsingleton_iff_nontrivial.mp
    (fun h => hu.1 (QuotientGroup.subgroup_eq_top_of_subsingleton U h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient U) hc
  let b := g.comp (QuotientGroup.mk' U)
  have hb : Function.Surjective b := hg'.comp (QuotientGroup.mk'_surjective U)
  have bx : b x = 1 := by
    rw [show b x = g (QuotientGroup.mk x) from rfl,
      (QuotientGroup.eq_one_iff _).mpr (hx (mem_zpowers x)),map_one]
  refine ⟨f.prod b,?_,fun y hy => MonoidHom.mem_ker.mpr (Prod.ext
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hf coatom) hy))
    (mem_bot.mp (frattini_le_coatom (isCoatom_comap_of_surjective hb coatom) hy)))⟩
  rintro ⟨u,v⟩
  obtain ⟨y,rfl⟩ := hb v
  obtain ⟨m,hm'⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp ha).2 (g' := u / f y))
  refine ⟨x ^ m * y,Prod.ext ?_ ?_⟩
  · change f (x ^ m * y) = u
    rw [map_mul,map_zpow,hm',div_mul_cancel]
  · change b (x ^ m * y) = b y
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]
lemma not_central [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) : ¬ M ≤ center P := by
  intro hmc
  have : Fact p.Prime := ⟨hp⟩
  have hbig : 1 < Nat.card M := by
    let f (z : {z : P // z ∈ center P ∧ z ^ p = 1}) : M :=
      ⟨z, max_contains hp hE.1 hm z.property.2 (fun y _ => mem_center_iff.mp z.property.1 y)⟩
    exact (s_gt_one hp hE).trans_le (Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (congrArg (fun m : M => m.val) h)))
  obtain ⟨χ,hχ,hφ⟩ := twoChars hE.1 hE.2.2.1
  have tr (x : P) (hx : x ∈ M) : χ x = 1 :=
    MonoidHom.mem_ker.mp (hφ (hS x (hmc hx) (hm.1.2 x hx)))
  have hc : Nat.card (Cp p) = p := Nat.card_zmod _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_eq hc.symm)
  have gen : ∀ x, x ∈ zpowers g := fun _ =>
    mem_zpowers_of_prime_card hc (orderOf_eq_prime_iff.mp hg).2
  have d (v : M) : orderOf v ∣ orderOf g := by
    rw [hg, orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (hm.1.2 _ v.property)
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun v w => Subtype.ext (hm.1.1 _ v.property _ w.property) }
  let u (v : M) := monoidHomOfForallMemZpowers gen (d v)
  let b (v : M × M) : P →* M :=
    (u v.1).comp ((MonoidHom.fst _ _).comp χ) * (u v.2).comp ((MonoidHom.snd _ _).comp χ)
  have fix (v : M × M) (x : P) (hx : x ∈ M) : b v x = 1 := by simp [b,tr x hx]
  let D := shiftGroup M M M le_rfl
  have shifts (v : M × M) : ∃ a : D, ∀ x : P, a.val x = (b v x : P) * x := by
    let a : MulAut P :=
      { toFun x := (b v x : P) * x
        invFun x := (b v x : P)⁻¹ * x
        left_inv x := by simp [fix v _ (b v x).property]
        right_inv x := by simp [fix v _ (b v x).property]
        map_mul' x y := by
          rw [map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (b v y : P),
            ← mem_center_iff.mp (hmc (b v y).property) x, mul_assoc] }
    have diff (x : P) : a x * x⁻¹ = b v x := mul_inv_cancel_right _ _
    refine ⟨⟨a,fun x => (diff x).symm ▸ (b v x).property, fun x _ =>
      (diff x).symm ▸ hmc (b v x).property, fun x hx => ?_⟩,fun x => rfl⟩
    exact mul_inv_eq_one.mp ((diff x).trans (congrArg Subtype.val (fix v x hx)))
  choose a ha using shifts
  have hi : Function.Injective a := by
    intro v w h
    have he (x : P) : b v x = b w x := Subtype.ext (mul_right_cancel
      ((ha v x).symm.trans (by rw [h,ha])))
    obtain ⟨x,hx⟩ := hχ (g,1)
    obtain ⟨y,hy⟩ := hχ (1,g)
    exact Prod.ext (by simpa [b,hx,u] using he x) (by simpa [b,hy,u] using he y)
  have hbd : Nat.card (M × M) ≤ Nat.card M := (Nat.card_le_card_of_injective a hi).trans
    ((size_le hp hE.2.1 (shift_properties hm.1 le_rfl M).elem).trans_eq
      (by rw [hE.2.2.2,hm.2]))
  rw [Nat.card_prod] at hbd
  exact (lt_mul_of_one_lt_right Nat.card_pos hbig).not_ge hbd
lemma invariant_hyperplane [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hm : IsMaximum p M) (hc : M.Characteristic) :
    ∃ J : Subgroup P, J.Characteristic ∧ J ≤ M ∧ J.relIndex M = p ∧
      ∀ x ∈ center P, x ^ p = 1 → x ∈ J := by
  have ht : M ⊓ center P < M := lt_of_le_of_ne inf_le_left
    (fun h => not_central hp hE hS hm (h.ge.trans inf_le_right))
  obtain ⟨J,hj,hjm,hi,hfix,_⟩ := invariant_section hp hE.1 hE.2.1 (MonoidHom.id _) ht
    (fun g _ hx => characteristic_iff_le_comap.mp (by infer_instance) g hx)
    (fun g _ hx => characteristic_iff_le_comap.mp hc g hx)
  refine ⟨J, characteristic_iff_le_comap.mpr ?_, hjm, hi, fun x hx he =>
    hj ⟨max_contains hp hE.1 hm he (fun y _ => mem_center_iff.mp hx y), hx⟩⟩
  intro g x hx
  have h : g x * x⁻¹ * x ∈ J := J.mul_mem (hfix g x (hjm hx)) hx
  rw [inv_mul_cancel_right] at h
  exact h
lemma inn_ea (hm : IsElemAb p M) : IsElemAb p (inn M) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hm.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hm.2 x hx, map_one]
lemma shift_product {D : Subgroup (MulAut P)} (d : Shifts p N L K D)
    (hm : IsMaximum p M) (hmn : M ≤ N) :
    IsElemAb p (inn M ⊔ D) ∧ Nat.card ↥(inn M ⊔ D) =
      Nat.card D * (D.comap MulAut.conj).relIndex M := by
  have hc := (map_mono hmn).trans (shifts_comm d)
  exact ⟨ea_join (inn_ea hm.1) d.elem hc, by rw [card_join hc, relIndex_comap]⟩
lemma idx_pos [Finite P] (K M : Subgroup P) : 0 < K.relIndex M :=
  Nat.pos_of_ne_zero (fun h => (Nat.card_pos (α := M)).ne' (by
    have he := card_inf_index M K
    rw [h, mul_zero] at he
    exact he.symm))
lemma shift_compare [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card D ≤ Nat.card ↥(M ⊓ D.comap MulAut.conj) := by
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  apply Nat.le_of_mul_le_mul_right _ (idx_pos (D.comap MulAut.conj) M)
  rw [card_inf_index, ← hcard, hm.2, ← hE.2.2.2]
  exact size_le hp hE.2.1 hea
lemma log_index_add [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hkj : K ≤ J) (hjn : J ≤ N) :
    Nat.log p (K.relIndex J) + Nat.log p (J.relIndex N) = Nat.log p (K.relIndex N) := by
  rw [← Nat.log_pow hp.one_lt (Nat.log p (K.relIndex J) + _), pow_add,
    pow_index hp hP, pow_index hp hP, relIndex_mul_relIndex _ _ _ hkj hjn]
lemma evaluation_bound [Finite P] (hr : ∀ y ∈ R, y ^ p = 1) (x : P)
    (hc : ∀ y ∈ R, ⁅y,x⁆ ∈ center P) :
    Nat.card R ≤ Nat.card ↥(R ⊓ centralizer ({x} : Set P)) * sCard p P := by
  let f : R →* P :=
    { toFun := fun y => ⁅(y : P), x⁆
      map_one' := commutatorElement_one_left _
      map_mul' := by
        intro y z
        change ⁅(y : P) * z,x⁆ = ⁅(y : P),x⁆ * ⁅(z : P),x⁆
        rw [commutatorElement_mul_left_eq_conj_mul, mem_center_iff.mp (hc z z.property) y,
          mul_inv_cancel_right, mem_center_iff.mp (hc y y.property)] }
  have hk : f.ker.map R.subtype = R ⊓ centralizer ({x} : Set P) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, mem_centralizer_singleton_iff.mpr
        (commutatorElement_eq_one_iff_mul_comm.mp (MonoidHom.mem_ker.mp hz))⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, MonoidHom.mem_ker.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_singleton_iff.mp hy')), rfl⟩
  have hs (z : f.range) : (z : P) ∈ center P ∧ (z : P) ^ p = 1 := by
    obtain ⟨z, y, rfl⟩ := z
    refine ⟨hc y y.property, ?_⟩
    change f y ^ p = 1
    rw [← map_pow, show y ^ p = 1 from Subtype.ext (hr y y.property), map_one]
  have hcard : Nat.card f.range ≤ sCard p P :=
    Nat.card_le_card_of_injective (fun z : f.range =>
      (⟨z, hs z⟩ : {z : P // z ∈ center P ∧ z ^ p = 1}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun z : {z : P // z ∈ center P ∧ z ^ p = 1} => z.val) h))
  rw [← hk, card_map_of_injective R.subtype_injective, ← f.ker.card_mul_index, index_ker]
  exact Nat.mul_le_mul_left _ hcard
lemma restrictions [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (i : ℕ) {T : Subgroup P} (ht : T ≤ N) (hi : Nat.log p (T.relIndex N) ≤ i)
    (hr : R ≤ N) (hpw : ∀ y ∈ R, y ^ p = 1) (hc : ∀ y ∈ R, ∀ x ∈ N, ⁅y,x⁆ ∈ center P)
    (hf : R ≤ centralizer (T : Set P)) :
    Nat.card R ≤ Nat.card L * sCard p P ^ i := by
  have hs : 1 ≤ sCard p P := Nat.card_pos_iff.mpr
    ⟨⟨⟨1, one_mem _, one_pow _⟩⟩, inferInstance⟩
  induction i generalizing R T with
  | zero =>
    have he : T = N := by
      apply le_antisymm ht
      apply relIndex_eq_one.mp
      rw [← pow_index hp hP, Nat.eq_zero_of_le_zero hi, pow_zero]
    subst T
    rw [pow_zero, mul_one]
    exact card_le_of_le (fun _ hy => (b.soc _).mpr ⟨hr hy, hf hy, hpw _ hy⟩)
  | succ i ih =>
    by_cases hnt : N ≤ T
    · have hrl : R ≤ L := fun _ hy => (b.soc _).mpr
        ⟨hr hy, centralizer_le hnt (hf hy), hpw _ hy⟩
      exact (card_le_of_le hrl).trans (Nat.le_mul_of_pos_right _ (pow_pos hs _))
    obtain ⟨x, hx, hxT⟩ := Set.not_subset.mp (show ¬ (N : Set P) ⊆ T from hnt)
    let U := T ⊔ zpowers x
    have htu : T ≤ U := le_sup_left
    have hun : U ≤ N := sup_le ht (zpowers_le.mpr hx)
    have hu : 1 ≤ Nat.log p (T.relIndex U) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one]
      exact prime_step hp hP (fun h => hxT (h (mem_sup_right (mem_zpowers x)))))
    have hu' := log_index_add hp hP htu hun
    let R' := R ⊓ centralizer ({x} : Set P)
    have hfix : R' ≤ centralizer (U : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (le_centralizer_iff.mp (inf_le_left.trans hf))
        (zpowers_le.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.2)
    have hrec := ih hun (by omega) (show R' ≤ N from inf_le_left.trans hr)
      (fun _ hy => hpw _ hy.1) (fun _ hy => hc _ hy.1) hfix
    rw [pow_succ, ← Nat.mul_assoc]
    exact (evaluation_bound hpw x (fun _ hy => hc _ hy _ hx)).trans (Nat.mul_le_mul_right _ hrec)
lemma restriction_bound [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Nat.card ↥(M ⊓ D.comap MulAut.conj) ≤
      Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - Nat.log p (K.relIndex M)) := by
  have := b.kn
  have ht := sup_le hmn b.knle
  have hi := log_index_add hp hP (show K ≤ M ⊔ K from le_sup_right) ht
  rw [relIndex_sup_right] at hi
  refine restrictions hp hP b _ ht (by omega) (inf_le_left.trans hmn)
    (fun y hy => hm.1.2 y hy.1) (fun y hy n hn => d.central (MulAut.conj y) hy.2 n hn) ?_
  apply le_centralizer_iff.mpr
  apply sup_le
  · exact fun x hx y hy => hm.1.1 y hy.1 x hx
  · intro k hk y hy
    exact mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from d.fixK _ hy.2 k hk)
lemma shift_count [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    Nat.card L * sCard p P ^ (Nat.log p (K.relIndex N) - 1) ≤
      Nat.card (shiftGroup N L K b.lk) := by
  obtain ⟨J, hkj, hjn, hi, hMJ⟩ := choose_character hp b hmn hne
  let D := shiftGroup N L J (b.lk.trans hkj)
  have d : Shifts p N L J D := shift_properties (socle_elem b) _ _
  have hr : M ⊓ D.comap MulAut.conj ≤ L := by
    intro x hx
    refine (b.soc x).mpr ⟨hmn hx.1, ?_, hm.1.2 x hx.1⟩
    have hc : N ≤ centralizer ({x} : Set P) := by
      rw [← hMJ]
      refine sup_le (fun _ hy => mem_centralizer_singleton_iff.mpr (hm.1.1 _ hy _ hx.1)) ?_
      intro z hz
      exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
        (show x * z * x⁻¹ = z from d.fixK _ hx.2 z hz)).symm
    exact fun _ hz => mem_centralizer_singleton_iff.mp (hc hz)
  exact saturated_obstruction hp hE.1 hn b hm hmn hkj hjn hi
    (le_antisymm ((shift_compare hp hE hm hmn d).trans (card_le_of_le hr))
      (single_obstruction hp hE.1 hn b hkj hjn hi))
structure Realizes (p : ℕ) (N L K M R : Subgroup P) : Prop where
  le : R ≤ M
  fix : R ≤ centralizer (K : Set P)
  move : ∀ y ∈ R, ∀ g : P, ⁅y,g⁆ ∈ L
  cent : ∀ y ∈ R, ∀ n ∈ N, ⁅y,n⁆ ∈ center P
  large : M ⊔ K ≠ N → Nat.card L * sCard p P ≤ Nat.card R
lemma realize [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : IsMaximum p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    K.relIndex M = p ∧ ∃ R, Realizes p N L K M R ∧
      IsMaximum p (inn M ⊔ shiftGroup N L K b.lk) := by
  have := b.kn
  let D := shiftGroup N L K b.lk
  have d : Shifts p N L K D := shift_properties (socle_elem b) _ _
  have hd := shift_count hp hE hn b hm hmn hne
  let R := M ⊓ D.comap MulAut.conj
  let i := (D.comap MulAut.conj).relIndex M
  let m := Nat.log p (K.relIndex N)
  let t := Nat.log p (K.relIndex M)
  have hs := s_gt_one hp hE
  obtain ⟨hea, hcard⟩ := shift_product d hm hmn
  have hr : Nat.card R * i = Nat.card M := card_inf_index _ _
  have hrD : Nat.card D ≤ Nat.card R := shift_compare hp hE hm hmn d
  have hupper : Nat.card R ≤ Nat.card L * sCard p P ^ (m - t) :=
    restriction_bound hp hE.1 b hm hmn d
  have hlow : Nat.card L * sCard p P ^ (m - 1) ≤ Nat.card R := hd.trans hrD
  have he : m - 1 ≤ m - t := by
    exact (pow_le_pow_iff_right₀ hs).mp
      (Nat.le_of_mul_le_mul_left (hlow.trans hupper) Nat.card_pos)
  have ht : 1 ≤ t := Nat.le_log_of_pow_le hp.one_lt (by
    rw [pow_one]; exact prime_step hp hE.1 hne)
  have htm : t ≤ m := Nat.log_mono_right (relIndex_le_of_le_right hmn (idx_pos K N).ne')
  have ht1 : t = 1 := by omega
  have ht' : K.relIndex M = p := by
    have h : p ^ t = K.relIndex M := pow_index hp hE.1 K M
    rwa [ht1, pow_one, eq_comm] at h
  have hrmax : Nat.card R ≤ Nat.card D := by
    rw [ht1] at hupper
    exact hupper.trans hd
  refine ⟨ht', R, ⟨inf_le_left, ?_, ?_, ?_, ?_⟩, auto_max hp hE hea hm ?_⟩
  · intro y hy k hk'
    exact (mul_inv_eq_iff_eq_mul.mp (show y * k * y⁻¹ = k from
      d.fixK (MulAut.conj y) hy.2 k hk')).symm
  · exact fun y hy g => d.move (MulAut.conj y) hy.2 g
  · exact fun y hy n hn' => d.central (MulAut.conj y) hy.2 n hn'
  · intro hne'
    have h2 : 2 ≤ m := by
      by_contra! h
      have he' : m = t := by omega
      apply hne'
      apply eq_of_le_of_card_ge (sup_le hmn b.knle)
      rw [← card_index b.knle, ← card_index (show K ≤ M ⊔ K from le_sup_right),
        relIndex_sup_right]
      exact Nat.mul_le_mul_left _ (show K.relIndex N = K.relIndex M from
        (pow_index hp hE.1 K N).symm.trans ((congrArg (p ^ ·) he').trans
          (pow_index hp hE.1 K M))).le
    exact (Nat.mul_le_mul_left _ (show sCard p P ≤ sCard p P ^ (m - 1) from
      (pow_one _).ge.trans (pow_le_pow_right₀ hs.le (by omega)))).trans hlow
  · rw [hcard, ← hr]
    exact Nat.mul_le_mul_right _ hrmax
end BG
open BG
open scoped commutatorElement
variable {p : ℕ} {P : Type} [Group P] {M J : Subgroup P}
theorem elemAb_map' {Q : Type} [Group Q] (e : P ≃* Q) {H : Subgroup P} (h : IsElemAb p H) :
    IsElemAb p (H.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]
theorem char_of_unique {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (α : MulAut P) (x : P) :
    α x ∈ M ↔ x ∈ M := by
  have hB : IsNormalMax p (M.map α.toMonoidHom) := by
    refine ⟨⟨elemAb_map' α hM.1.1, ?_⟩, hM.2.map _ α.surjective⟩
    rw [Subgroup.card_map_of_injective α.injective]
    exact hM.1.2
  have he := hu _ hB
  constructor
  · intro h
    rw [← he] at h
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp h
    have : y = x := α.injective (by simpa using hxy)
    exact this ▸ hy
  · intro h
    rw [← he]
    exact Subgroup.mem_map.mpr ⟨x, h, rfl⟩
theorem conj_range_normal : (MulAut.conj : P →* MulAut P).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ b
  refine ⟨b x, ?_⟩
  ext g
  simp [MulAut.mul_apply, MulAut.conj_apply]
theorem conj_ker : (MulAut.conj : P →* MulAut P).ker = center P := by
  ext x
  simp only [MonoidHom.mem_ker, mem_center_iff, MulEquiv.ext_iff, MulAut.conj_apply,
    MulAut.one_apply]
  constructor
  · intro h g
    have := h g
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  · intro h g
    rw [mul_inv_eq_iff_eq_mul]
    exact (h g).symm
theorem card_range_mul_ker {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv.symm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
theorem card_conj_range :
    Nat.card (MulAut.conj : P →* MulAut P).range * Nat.card (center P) = Nat.card P := by
  rw [← conj_ker]
  exact card_range_mul_ker _
theorem index_count (D : Subgroup (MulAut P)) [D.Normal] :
    ((MulAut.conj : P →* MulAut P).range ⊔ D).index * Nat.card P * Nat.card D =
      Nat.card (MulAut P) * Nat.card (D.comap (MulAut.conj : P →* MulAut P)) := by
  set ψ := (QuotientGroup.mk' D).comp (MulAut.conj : P →* MulAut P) with hψ
  have h1 : (MulAut.conj : P →* MulAut P).range ⊔ D = ψ.range.comap (QuotientGroup.mk' D) := by
    rw [hψ, MonoidHom.range_comp, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have h2 : ((MulAut.conj : P →* MulAut P).range ⊔ D).index = ψ.range.index := by
    rw [h1, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
  have h3 : D.comap (MulAut.conj : P →* MulAut P) = ψ.ker := by
    rw [hψ, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have h4 := card_range_mul_ker ψ
  have h5 := ψ.range.card_mul_index
  have h6 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  rw [h2, h3, ← h4, h6, ← h5]
  ring
lemma no_middle (hp : p.Prime) (hi : J.relIndex M = p)
    {T : Subgroup P} (hjt : J < T) (htm : T ≤ M) : T = M := by
  have he := (relIndex_mul_relIndex _ _ _ hjt.le htm).trans hi
  have hjt' := ((Nat.dvd_prime hp).mp (show J.relIndex T ∣ p from
    ⟨_, he.symm⟩)).resolve_left (fun h => hjt.not_ge (relIndex_eq_one.mp h))
  rw [hjt'] at he
  exact le_antisymm htm (relIndex_eq_one.mp
    (Nat.eq_of_mul_eq_mul_left hp.pos (he.trans (Nat.mul_one p).symm)))
lemma elementary_quotient [Finite P] (hp : p.Prime) {D N : Subgroup P}
    (hD : IsElemAb p D) (hN : N.Normal) (hDN : D ⊔ N = ⊤) :
    ⁅(⊤ : Subgroup P), ⊤⁆ ≤ N ∧ (∀ x : P, x ^ p ∈ N) ∧ frattini P ≤ N := by
  have hc : ⁅(⊤ : Subgroup P), ⊤⁆ ≤ N :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top
      ((sup_comm N D).trans hDN)
      ⟨⟨fun x y => Subtype.ext (hD.1 x x.property y y.property)⟩⟩
  have hw (x : P) : x ^ p ∈ N := by
    obtain ⟨d, hd, n, hn, rfl⟩ := mem_sup_of_normal_right.mp (hDN.ge (mem_top x))
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr hn, mul_one, ← QuotientGroup.mk_pow,
      hD.2 _ hd, QuotientGroup.eq_one_iff]
    exact N.one_mem
  refine ⟨hc, hw, ?_⟩
  intro x hx
  by_contra hxn
  obtain ⟨J, _, _, hi, hxj, _⟩ := separating_plane hp le_top hc (fun n _ => hw n)
    (mem_top x) hxn
  have hJ : IsCoatom J := ⟨fun he => hxj (he.ge (mem_top _)),
    fun _ hj => no_middle hp hi hj le_top⟩
  exact hxj (frattini_le_coatom hJ hx)
lemma rank2_bound [Finite P] (hp : p.Prime) (hE : Edge p P)
    (hS : SLeFrat p P) {D N : Subgroup P} (hD : IsMaximum p D) (hN : N.Normal)
    (hDN : D ⊔ N = ⊤) : Nat.card P ≤ p * Nat.card N := by
  obtain ⟨hc, hw, hf⟩ := elementary_quotient hp hD.1 hN hDN
  obtain ⟨L, K, b, _⟩ := layers_exist hp hE.1
    (show (⊤ : Subgroup P).Normal from inferInstance)
  have hkn : K ≤ N := by
    rw [b.base]
    refine sup_le (sup_le ?_ hc) ((closure_le _).mpr ?_)
    · intro z hz
      obtain ⟨_, hzc, hzp⟩ := (b.soc z).mp hz
      exact hf (hS z (mem_center_iff.mpr fun g => hzc g (mem_top _)) hzp)
    · rintro _ ⟨x, _, rfl⟩
      exact hw x
  have hi : N.index ≤ p := by
    rw [← N.relIndex_top_right, ← hDN, relIndex_sup_right]
    by_cases hdk : D ≤ K
    · rw [relIndex_eq_one.mpr (hdk.trans hkn)]
      exact hp.one_lt.le
    have he := (realize hp hE inferInstance b hD le_top hdk).1
    exact (relIndex_le_of_le_left hkn (he.symm ▸ hp.ne_zero)).trans he.le
  rw [← N.index_mul_card]
  exact Nat.mul_le_mul_right _ hi
lemma central_section [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hj : J.Normal) :
    ∃ N : Subgroup P, N.Normal ∧ ∀ y : P,
      y ∈ N ↔ (∀ g : P, ⁅g,y⁆ ∈ J) ∧ y ^ p ∈ J := by
  obtain ⟨S, _, b, _⟩ := layers_exist hp (hP.to_quotient J)
    (show (⊤ : Subgroup (P ⧸ J)).Normal from inferInstance)
  let q := QuotientGroup.mk' J
  have := b.ln
  refine ⟨S.comap q, inferInstance, ?_⟩
  intro y
  rw [mem_comap, b.soc]
  have hker (z : P) : z ∈ J ↔ q z = 1 := (QuotientGroup.eq_one_iff z).symm
  have comm (g : P) : ⁅g,y⁆ ∈ J ↔ q g * q y = q y * q g := by
    rw [hker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  rw [hker (y ^ p), map_pow]
  constructor
  · rintro ⟨_, hc, he⟩
    exact ⟨fun g => (comm g).mpr (hc _ (mem_top _)), he⟩
  · rintro ⟨hc, he⟩
    refine ⟨mem_top _, ?_, he⟩
    intro z _
    obtain ⟨g, rfl⟩ := (show Function.Surjective q from QuotientGroup.mk'_surjective J) z
    exact (comm g).mp (hc g)
lemma eq5 [Finite P] (hp : p.Prime) (hE : Edge p P) (hz : ZElem p P)
    (hr : p < Nat.card (center P)) (hM : IsMaximum p M)
    (hc : centralizer (M : Set P) = M) (hj : J.Normal) (hjm : J ≤ M)
    (hi : J.relIndex M = p) (hzj : center P ≤ J) (hmj : ⁅(⊤ : Subgroup P), M⁆ ≤ J)
    {x : P} (hx : MulAut.conj x ∈ shiftGroup M J J le_rfl) : x ∈ M := by
  by_contra hxm
  have ha : IsElemAb p J :=
    ⟨fun u hu v hv => hM.1.1 u (hjm hu) v (hjm hv), fun u hu => hM.1.2 u (hjm hu)⟩
  have hxp : x ^ p ∈ J := by
    apply hzj
    rw [← conj_ker, MonoidHom.mem_ker, map_pow]
    exact (shift_properties ha le_rfl M).elem.2 _ hx
  obtain ⟨T, ht, ht'⟩ := central_section hp hE.1 hj
  let N := T ⊓ centralizer (J : Set P)
  have hmn : M ≤ N := by
    intro m hm
    refine ⟨(ht' m).mpr ⟨fun g => commutator_le.mp hmj g (mem_top _) m hm, ?_⟩,
      fun j hj' => hM.1.1 j (hjm hj') m hm⟩
    rw [hM.1.2 m hm]
    exact J.one_mem
  have hxn : x ∈ N := by
    refine ⟨(ht' x).mpr ⟨?_, hxp⟩, ?_⟩
    · intro g
      rw [← commutatorElement_inv]
      exact J.inv_mem (hx.1 g)
    · intro j hj'
      exact (mul_inv_eq_iff_eq_mul.mp (show x * j * x⁻¹ = j from hx.2.2 j hj')).symm
  have hn : N.Normal := inferInstance
  obtain ⟨L, K, b, _⟩ := layers_exist hp hE.1 hn
  have hjl : J ≤ L := by
    intro j hj'
    exact (b.soc j).mpr ⟨hmn (hjm hj'), fun n hn' => (hn'.2 j hj').symm, ha.2 j hj'⟩
  have hl : L = J := by
    by_contra h
    have hlm := no_middle hp hi (lt_of_le_of_ne hjl (Ne.symm h)) (layer_le hp hE.1 b hM hmn)
    apply hxm
    rw [← hc]
    intro m hm
    exact (((b.soc m).mp (hlm.ge hm)).2.1 x hxn).symm
  have hkj : K ≤ J := by
    rw [b.base]
    refine sup_le (sup_le hl.le (commutator_le.mpr ?_)) ((closure_le _).mpr ?_)
    · exact fun g _ n hn' => ((ht' n).mp hn'.1).1 g
    · rintro _ ⟨n, hn', rfl⟩
      exact ((ht' n).mp hn'.1).2
  have hmk : ¬ M ≤ K := fun h => hp.ne_one
    (hi.symm.trans (relIndex_eq_one.mpr (h.trans hkj)))
  obtain ⟨_, R, r, _⟩ := realize hp hE hn b hM hmn hmk
  have hne : M ⊔ K ≠ N := fun h => hxm ((sup_le le_rfl (hkj.trans hjm)) (h.ge hxn))
  have hbd := (r.large hne).trans (card_le_of_le r.le)
  have hs : sCard p P = Nat.card (center P) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => ⟨fun h => h.1, fun h => ⟨h, hz z h⟩⟩)
  rw [hl, hs, ← card_index hjm, hi] at hbd
  exact hr.not_ge (Nat.le_of_mul_le_mul_left hbd Nat.card_pos)
lemma shift_max [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hz : ZElem p P) (hr : p < Nat.card (center P)) (hM : IsNormalMax p M)
    (hch : M.Characteristic) (hc : centralizer (M : Set P) = M) :
    ∃ D : Subgroup (MulAut P), IsMaximum p D ∧ D.Normal ∧
      D.comap (MulAut.conj : P →* MulAut P) = M := by
  obtain ⟨J, hj, hjm, hi, hs⟩ := invariant_hyperplane hp hE hS hM.1 hch
  have hjn : J.Normal := inferInstance
  have hlt : J < M := ⟨hjm, fun h => hp.ne_one (hi.symm.trans (relIndex_eq_one.mpr h))⟩
  obtain ⟨T, hjt, htm, hti, hact, _⟩ := invariant_section hp hE.1 hE.1 MulAut.conj hlt
    (fun g x hx => hjn.conj_mem x hx g) (fun g x hx => hM.2.conj_mem x hx g)
  have et : J = T := eq_of_le_of_card_ge hjt (Nat.le_of_mul_le_mul_right
    (show Nat.card T * p ≤ Nat.card J * p by
      rw [← hti, card_index htm, hti, ← hi, card_index hjm]) hp.pos)
  subst T
  have hmj : ⁅(⊤ : Subgroup P), M⁆ ≤ J :=
    commutator_le.mpr fun g _ m hm => hact g m hm
  have ha : IsElemAb p J :=
    ⟨fun u hu v hv => hM.1.1.1 u (hjm hu) v (hjm hv), fun u hu => hM.1.1.2 u (hjm hu)⟩
  have hsize := lifted_obstruction hp hE.1 hM hjn hjm hi hs
  refine ⟨shiftGroup M J J le_rfl, auto_max hp hE (shift_properties ha le_rfl M).elem
    hM.1 hsize, shift_normal hch hj hj le_rfl, le_antisymm ?_ ?_⟩
  · exact fun x hx => eq5 hp hE hz hr hM.1 hc hjn hjm hi (fun z h => hs z h (hz z h)) hmj hx
  · intro x hx
    have fix (y : P) (hy : y ∈ M) : MulAut.conj x y = y :=
      mul_inv_eq_iff_eq_mul.mpr (hM.1.1.1 x hx y hy)
    refine ⟨?_, ?_, fun j hj' => fix j (hjm hj')⟩
    · intro g
      change ⁅x, g⁆ ∈ J
      rw [← commutatorElement_inv]
      exact J.inv_mem (commutator_le.mp hmj g (mem_top _) x hx)
    · intro y hy
      rw [fix y hy, mul_inv_cancel]
      exact one_mem _
end SC31
open SC31
variable {p : ℕ} {P : Type} [Group P]
theorem noDrop_selfCentralizing [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P)
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : centralizer (M : Set P) = M) :
    Nat.card P < Nat.card (MulAut P) := by
  have hch : M.Characteristic := characteristic_iff_le_comap.mpr
    (fun a x hx => (char_of_unique hM hu a x).mpr hx)
  obtain ⟨D, hD, hDn, hker⟩ := shift_max hp hE hS hz hr hM hch hc
  have hcnt := index_count (P := P) D
  rw [hker, hD.2, hE.2.2.2, ← hM.1.2] at hcnt
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have hcnt' : ((MulAut.conj : P →* MulAut P).range ⊔ D).index * Nat.card P =
      Nat.card (MulAut P) := Nat.eq_of_mul_eq_mul_right hMpos hcnt
  by_contra! hlt
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hi0 : ((MulAut.conj : P →* MulAut P).range ⊔ D).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have hi1 : ((MulAut.conj : P →* MulAut P).range ⊔ D).index = 1 := by
    by_contra h
    have h2 : 2 ≤ ((MulAut.conj : P →* MulAut P).range ⊔ D).index := by omega
    nlinarith
  have htop : D ⊔ (MulAut.conj : P →* MulAut P).range = ⊤ := by
    rw [sup_comm]
    exact Subgroup.index_eq_one.mp hi1
  have hb := rank2_bound hp hEA hSA hD conj_range_normal htop
  have hI := card_conj_range (P := P)
  have hIpos : 0 < Nat.card (MulAut.conj : P →* MulAut P).range := Nat.card_pos
  rw [hi1, one_mul] at hcnt'
  nlinarith
end Proved_noDrop_selfCentralizing
section Proved_noDrop_bigCentralizer
variable {p : ℕ} {P : Type} [Group P]
namespace Line31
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
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z
variable {M : Subgroup P}
variable {L J : Subgroup P}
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
end Line31
namespace BigOrder31
abbrev inner (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range
theorem conjKernel (G : Type) [Group G] :
    (MulAut.conj : G →* MulAut G).ker = center G := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h y
    exact (mul_inv_eq_iff_eq_mul.mp
      (show x * y * x⁻¹ = y from DFunLike.congr_fun h y)).symm
  · intro h
    exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm
theorem innerNormal (G : Type) [Group G] : (inner G).Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ a
  refine ⟨a x, ?_⟩
  apply MulEquiv.ext
  intro y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]
theorem rangeCount {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact (card_eq_card_quotient_mul_card_subgroup f.ker).symm
theorem innerCount (G : Type) [Group G] :
    Nat.card (inner G) * Nat.card (center G) = Nat.card G := by
  rw [← conjKernel]
  exact rangeCount _
theorem imageCount {G H : Type} [Group G] [Group H] (f : G →* H) {M : Subgroup G}
    (hle : f.ker ≤ M) : Nat.card (M.map f) * Nat.card f.ker = Nat.card M := by
  have h := rangeCount (f.comp M.subtype)
  have hr : (f.comp M.subtype).range = M.map f := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have hk : (f.comp M.subtype).ker = f.ker.subgroupOf M := rfl
  rw [hr, hk, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at h
  exact h
theorem productCount [Finite P] {D : Subgroup (MulAut P)} (hn : D.Normal)
    {M : Subgroup P} (hd : Nat.card D = Nat.card M) {t : ℕ}
    (hk : Nat.card (D.comap MulAut.conj) = t * Nat.card M) :
    Nat.card (MulAut P) * t = (inner P ⊔ D).index * Nat.card P := by
  have h : (D.comap MulAut.conj).index * (inner P ⊔ D).index = D.index := by
    rw [index_comap, ← relIndex_sup_right (inner P) D]
    exact relIndex_mul_index le_sup_right
  calc
    _ = (D.comap MulAut.conj).index * (inner P ⊔ D).index * Nat.card M * t := by
      rw [h, ← hd, index_mul_card]
    _ = (inner P ⊔ D).index * ((D.comap MulAut.conj).index * (t * Nat.card M)) := by ring
    _ = _ := by rw [← hk, index_mul_card]
theorem characteristicMax [Finite P] {M : Subgroup P} (hm : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) : M.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro a
  apply hu
  refine ⟨⟨?_, (card_map_of_injective a.injective).trans hm.1.2⟩,
    hm.2.map _ a.surjective⟩
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_mul, ← map_mul, hm.1.1.1 _ hx _ hy]
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow, hm.1.1.2 _ hx, map_one]
theorem elemBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsElemAb p M) : Nat.card M ≤ p ^ eaRank p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : BddAbove {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} := by
    refine ⟨Nat.log p (Nat.card P), ?_⟩
    rintro k ⟨H, _, hk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (hk ▸ H.card_le_card_group)
  obtain ⟨k, hk⟩ := (hg.to_subgroup M).exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (le_csSup hb ⟨M,hm,hk⟩)
theorem elemJoin {M L : Subgroup P} (hm : IsElemAb p M) (hl : IsElemAb p L)
    (hc : ∀ x ∈ M, ∀ y ∈ L, Commute x y) :
    IsElemAb p (M ⊔ L) := by
  have h : ∀ x y, Commute (M.subtype x) (L.subtype y) :=
    fun x y => hc _ x.property _ y.property
  have hr := MonoidHom.noncommCoprod_range M.subtype L.subtype h
  rw [range_subtype,range_subtype] at hr
  rw [← hr]
  constructor
  · rintro _ ⟨⟨m,l⟩,rfl⟩ _ ⟨⟨n,k⟩,rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (Subtype.ext (hm.1 _ m.property _ n.property))
      (Subtype.ext (hl.1 _ l.property _ k.property))
  · rintro _ ⟨⟨m,l⟩,rfl⟩
    rw [← map_pow]
    have e : (m,l) ^ p = (1 : M × L) := Prod.ext (Subtype.ext (hm.2 _ m.property))
      (Subtype.ext (hl.2 _ l.property))
    rw [e,map_one]
theorem centerInMax [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsMaximum p M) : center P ≤ M := by
  have h : IsElemAb p (center P) :=
    ⟨fun x _ y hy => mem_center_iff.mp hy x, hz⟩
  have he := elemJoin hm.1 h (fun x _ y hy => mem_center_iff.mp hy x)
  have hs : M = M ⊔ center P := eq_of_le_of_card_ge le_sup_left
    ((elemBound hp hg he).trans hm.2.ge)
  exact le_sup_right.trans hs.ge
def shifts (K L : Subgroup P) (hle : L ≤ K) : Subgroup (MulAut P) where
  carrier := {a | (∀ x ∈ K, a x = x) ∧ ∀ y : P, a y * y⁻¹ ∈ L}
  one_mem' := ⟨fun _ _ => rfl, fun y => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by rw [MulAut.mul_apply, hb.1 x hx, ha.1 x hx], ?_⟩
    intro y
    have h := ha.1 _ (hle (hb.2 y))
    rw [map_mul, map_inv] at h
    rw [MulAut.mul_apply, ← inv_mul_cancel_left (a y) y⁻¹, ← mul_assoc, h]
    exact L.mul_mem (hb.2 y) (ha.2 y)
  inv_mem' := by
    intro a ha
    refine ⟨fun x hx => by
      exact (congrArg (fun y => a⁻¹ y) (ha.1 x hx)).symm.trans (MulAut.inv_apply_self _ a x), ?_⟩
    intro y
    simpa using L.inv_mem (ha.2 (a⁻¹ y))
abbrev full (M : Subgroup P) := shifts M M le_rfl
abbrev upstairs (M : Subgroup P) := (full M).comap MulAut.conj
theorem shiftAct {K L : Subgroup P} {hle : L ≤ K} {a b : MulAut P}
    (ha : a ∈ shifts K L hle) (hb : b ∈ shifts K L hle) (y : P) :
    (a * b) y * y⁻¹ = (b y * y⁻¹) * (a y * y⁻¹) := by
  have h := ha.1 _ (hle (hb.2 y))
  rw [map_mul, map_inv] at h
  rw [MulAut.mul_apply, ← h]
  group
theorem shiftsElem {K L : Subgroup P} (hle : L ≤ K) (hl : IsElemAb p L) :
    IsElemAb p (shifts K L hle) := by
  constructor
  · intro a ha b hb
    apply MulEquiv.ext
    intro x
    apply mul_right_cancel (b := x⁻¹)
    rw [shiftAct ha hb, shiftAct hb ha, hl.1 _ (hb.2 x) _ (ha.2 x)]
  · intro a ha
    apply MulEquiv.ext
    intro x
    have act (n : ℕ) : (a ^ n) x * x⁻¹ = (a x * x⁻¹) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', shiftAct ha ((shifts K L hle).pow_mem ha n), ih, pow_succ]
    exact mul_inv_eq_one.mp ((act p).trans (hl.2 _ (ha.2 x)))
theorem fullNormal {M : Subgroup P} (hc : M.Characteristic) : (full M).Normal := by
  have h : ∀ a : MulAut P, ∀ x ∈ M, a x ∈ M :=
    fun a _ hx => characteristic_iff_le_comap.mp hc a hx
  constructor
  intro b hb a
  constructor
  · intro x hx
    rw [MulAut.mul_apply, MulAut.mul_apply, hb.1 _ (h a⁻¹ x hx), MulAut.apply_inv_self]
  · intro x
    simpa only [map_mul, map_inv, MulAut.apply_inv_self, MulAut.mul_apply] using
      h a _ (hb.2 (a⁻¹ x))
theorem innerMax {M : Subgroup P} (hm : IsNormalMax p M) : M ≤ upstairs M := by
  intro m h
  refine ⟨fun x hx => mul_inv_eq_iff_eq_mul.mpr (hm.1.1.1 m h x hx), ?_⟩
  intro y
  rw [MulAut.conj_apply, mul_assoc m y, mul_assoc m]
  exact M.mul_mem h (hm.2.conj_mem _ (M.inv_mem h) y)
theorem upstairsLe (M : Subgroup P) : upstairs M ≤ centralizer (M : Set P) := by
  intro x hx
  exact mem_centralizer_iff.mpr fun y hy =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from hx.1 y hy)).symm
theorem normalMeets [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (N : Subgroup P)
    [N.Normal] (hn : N ≠ ⊥) : ∃ z ∈ N, z ∈ center P ∧ z ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn',he⟩ := (hg.to_subgroup N).nontrivial_iff_card.mp
    (N.nontrivial_iff_ne_bot.mpr hn)
  let _ := MulDistribMulAction.compHom N (MulAut.conjNormal : P →* MulAut N)
  obtain ⟨z,hz,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point N
    (by rw [he]; exact dvd_pow_self _ hn'.ne')
    (a := 1) (MulAction.mem_fixedPoints.mpr fun _ => smul_one _)
  refine ⟨z,z.property,mem_center_iff.mpr fun x => ?_, fun h => hne (Subtype.ext h.symm)⟩
  exact mul_inv_eq_iff_eq_mul.mp (show x * (z : P) * x⁻¹ = z from
    congrArg Subtype.val (MulAction.mem_fixedPoints.mp hz x))
theorem bigKernel [Finite P] (hp : p.Prime) (hg : IsPGroup p P) {M : Subgroup P}
    (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    M < upstairs M := by
  have : M.Normal := hm.2
  let q := QuotientGroup.mk' M
  let C := centralizer (M : Set P)
  have : (C.map q).Normal := (normal_centralizer (H := M)).map q
    (QuotientGroup.mk'_surjective M)
  have hn : C.map q ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, show q.ker = M from QuotientGroup.ker_mk' M]
    exact hc.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩,hz,hne⟩ := normalMeets hp (hg.to_quotient M) _ hn
  refine lt_of_le_of_ne (innerMax hm) fun he => hne ((QuotientGroup.eq_one_iff x).mpr ?_)
  rw [he]
  refine ⟨fun y hy => mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp hx y hy).symm, ?_⟩
  intro y
  apply (QuotientGroup.eq_one_iff _).mp
  change q (MulAut.conj x y * y⁻¹) = 1
  rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
    ← mem_center_iff.mp hz (q y), mul_inv_cancel_right, mul_inv_cancel]
theorem fullEq {M : Subgroup P} (hn : M.Normal) :
    full M = Line31.fixes M ⊓ Line31.onCosets M := by
  ext a
  constructor
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
      hn.conj_mem _ (h.2 x) x⁻¹
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
      hn.conj_mem _ (h.2 x) x
theorem fullLower [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    Nat.card M ≤ Nat.card (full M) := by
  have : M.Normal := hm.2
  obtain ⟨U, hu, hz, ht⟩ := Line31.big_line hp hg hc
  rw [fullEq hm.2]
  exact (Line31.central_extension hp hg hm.1.1 hm.2 le_rfl U hu hz ht).1
theorem centralSectionBound [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M N : Subgroup P} (hm : IsNormalMax p M) (heq : Nat.card (full M) = Nat.card M)
    (hle : M ≤ N)
    (hc : N ≤ centralizer (M : Set P)) (hpow : ∀ x ∈ N, x ^ p ∈ M) :
    Nat.card N ≤ p * Nat.card M := by
  have : M.Normal := hm.2
  rcases hle.eq_or_lt with e|hlt
  · rw [← e]
    exact Nat.le_mul_of_pos_left _ hp.pos
  obtain ⟨U, hu, hz, ht⟩ := Line31.big_line hp hg (hlt.trans_le hc)
  rw [fullEq hm.2] at heq
  have hn := (Line31.central_extension hp hg hm.1.1 hm.2 le_rfl U hu hz ht).2 heq
  have hsub : N ≤ U.comap (QuotientGroup.mk' M) := by
    intro x hx
    by_contra h
    obtain ⟨m,hm',he⟩ := hn x h (hpow x hx) 1 M.one_mem (Commute.one_right x)
    have hxm := Line31.max_contains hp hg hm.1 he
      ((centralizer (M : Set P)).mul_mem (hc hx) (hc (hle hm')))
    exact h (QuotientGroup.le_comap_mk' M U ((M.mul_mem_cancel_right hm').mp hxm))
  exact (Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
    (Subgroup.inclusion_injective hsub)).trans_eq
      (by rw [Line31.comap_card,hu])
theorem bigData [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsNormalMax p M) (hchar : M.Characteristic)
    (hc : M < centralizer (M : Set P)) :
    IsNormalMax p (full M) ∧ Nat.card (upstairs M) = p * Nat.card M ∧
      Nat.card (MulAut P) * p = (inner P ⊔ full M).index * Nat.card P := by
  have : Fact p.Prime := ⟨hp⟩
  have hdel : IsElemAb p (full M) := shiftsElem le_rfl hm.1.1
  have hcard : Nat.card (full M) = Nat.card M := le_antisymm
    (by rw [hm.1.2, ← he.2.2.2]; exact elemBound hp he.2.1 hdel) (fullLower hp he.1 hm hc)
  have hn := fullNormal hchar
  have hlt := bigKernel hp he.1 hm hc
  have hupper : Nat.card (upstairs M) ≤ p * Nat.card M := by
    apply centralSectionBound hp he.1 hm hcard hlt.le (upstairsLe M)
    intro x hx
    apply centerInMax hp he.1 hz hm.1
    rw [← conjKernel, MonoidHom.mem_ker, map_pow]
    exact hdel.2 _ hx
  have heq : Nat.card (upstairs M) = p * Nat.card M := by
    obtain ⟨i,hi⟩ := (he.1.to_subgroup M).exists_card_eq
    obtain ⟨j,hj⟩ := (he.1.to_subgroup (upstairs M)).exists_card_eq
    have hij : i < j := by
      by_contra! h
      exact hlt.ne (eq_of_le_of_card_ge hlt.le (by
        rw [hi,hj]; exact Nat.pow_le_pow_right hp.pos h))
    apply le_antisymm hupper
    rw [hi,hj,← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hij
  exact ⟨⟨⟨hdel, by rw [hcard,hm.1.2,he.2.2.2]⟩,hn⟩, heq, productCount hn hcard heq⟩
theorem quotientNoncyclic {M : Subgroup P} [M.Normal] (hz : center P ≤ M)
    (hc : M < centralizer (M : Set P)) : ¬ IsCyclic (P ⧸ M) := by
  intro h
  let q := QuotientGroup.mk' M
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ M)
  obtain ⟨y,rfl⟩ := (QuotientGroup.mk'_surjective M) w
  have express (g : P) : ∃ n : ℤ, (y ^ n)⁻¹ * g ∈ M := by
    obtain ⟨n,hn⟩ := hw (q g)
    exact ⟨n, QuotientGroup.eq.mp ((map_zpow q y n).trans hn)⟩
  obtain ⟨x,hx,hne⟩ := SetLike.exists_of_lt hc
  obtain ⟨n,hn⟩ := express x
  have hy : y ^ n ∈ centralizer (M : Set P) := by
    simpa using (centralizer (M : Set P)).mul_mem hx
      ((centralizer (M : Set P)).inv_mem (hc.le hn))
  have hz' : y ^ n ∈ center P := by
    apply mem_center_iff.mpr
    intro g
    obtain ⟨k,hk⟩ := express g
    have h1 : Commute (y ^ k) (y ^ n) := (Commute.refl y).zpow_zpow k n
    have h2 : Commute ((y ^ k)⁻¹ * g) (y ^ n) := mem_centralizer_iff.mp hy _ hk
    simpa using (h1.mul_left h2).eq
  exact hne (by simpa using M.mul_mem (hz hz') hn)
theorem primeCoatom [Finite P] (hp : p.Prime) {H : Subgroup P}
    (hi : H.index = p) : IsCoatom H := by
  refine ⟨fun h => hp.ne_one (hi.symm.trans (index_eq_one.mpr h)), ?_⟩
  intro K h
  rcases (Nat.dvd_prime hp).mp ((index_dvd_of_le h.le).trans (dvd_of_eq hi)) with h1|h2
  · exact index_eq_one.mp h1
  have e : Nat.card H = Nat.card K := by
    apply Nat.mul_left_cancel hp.pos
    calc
      _ = Nat.card P := by rw [← hi, index_mul_card]
      _ = _ := by rw [← h2, index_mul_card]
  exact (h.ne (eq_of_le_of_card_ge h.le e.ge)).elim
section Translations
variable {M : Subgroup P} [M.Normal]
def translateSub {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P)
    (f : (P ⧸ M) →* R) : MulAut P :=
  let t := R.subtype.comp (f.comp (QuotientGroup.mk' M))
  have tk (x : P) : t (t x) = 1 := by
    have ht : QuotientGroup.mk' M (t x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hz (f (QuotientGroup.mk' M x)).property)
    change R.subtype (f (QuotientGroup.mk' M (t x))) = 1
    rw [ht, map_one, map_one]
  { toFun := fun x => x * t x
    invFun := fun x => x / t x
    left_inv := by intro x; simp [tk]
    right_inv := by intro x; simp [tk]
    map_mul' := by
      intro x y
      have hx : t x ∈ center P := hr (f (QuotientGroup.mk' M x)).property
      rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp hx y, mul_assoc] }
theorem translateSub_inj {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Function.Injective (translateSub hz hr) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M w
  exact Subtype.ext (mul_left_cancel (a := x) (DFunLike.congr_fun e x))
abbrev translate (hz : center P ≤ M) := translateSub hz le_rfl
theorem translate_inj (hz : center P ≤ M) : Function.Injective (translate hz) :=
  translateSub_inj hz le_rfl
theorem translationCount [Finite P] {R : Subgroup P} (hz : R ≤ M) (hr : R ≤ center P) :
    Nat.card ((P ⧸ M) →* R) ≤ Nat.card (shifts M R hz) := by
  have hmem (f : (P ⧸ M) →* R) : translateSub hz hr f ∈ shifts M R hz := by
    constructor
    · intro x h
      change x * (f (QuotientGroup.mk' M x) : P) = x
      rw [show QuotientGroup.mk' M x = 1 from (QuotientGroup.eq_one_iff x).mpr h, map_one]
      exact mul_one _
    · intro x
      change x * (f (QuotientGroup.mk' M x) : P) * x⁻¹ ∈ R
      rw [mem_center_iff.mp (hr (f _).property),mul_inv_cancel_right]
      exact (f _).property
  exact Nat.card_le_card_of_injective (fun f => ⟨translateSub hz hr f,hmem f⟩)
    fun _ _ e => translateSub_inj hz hr (congrArg Subtype.val e)
theorem translate_base (hz : center P ≤ M) (f : (P ⧸ M) →* center P) :
    inner P ⊔ full M ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
  let q := QuotientGroup.mk' M
  have test (a : MulAut P) (ha : ∀ x : P, (f (q (a x)) : P) = a (f (q x))) :
      a ∈ centralizer ({translate hz f} : Set (MulAut P)) := by
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (q (a x)) : P) = a (x * (f (q x) : P))
    rw [map_mul, ha]
  apply sup_le
  · rintro _ ⟨g,rfl⟩
    apply test
    intro x
    have hf : f (q (MulAut.conj g x)) = f (q x) := by
      have e : f (q g) * f (q x) = f (q x) * f (q g) :=
        Subtype.ext (mem_center_iff.mp (f (q x)).property _)
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_mul, map_mul,
        map_inv, e, mul_inv_cancel_right]
    rw [hf, MulAut.conj_apply, mem_center_iff.mp (f (q x)).property g, mul_inv_cancel_right]
  · intro a ha
    apply test
    intro x
    have he : q (a x) = q x := QuotientGroup.eq_iff_div_mem.mpr
      (by rw [div_eq_mul_inv]; exact ha.2 x)
    rw [he, ha.1 _ (hz (f (q x)).property)]
theorem translate_central (hz : center P ≤ M) (f : (P ⧸ M) →* center P)
    (a : MulAut P) (hgen : (inner P ⊔ full M) ⊔ zpowers a = ⊤)
    (ha : ∀ x : P, (f (QuotientGroup.mk' M (a x)) : P) = a (f (QuotientGroup.mk' M x))) :
    translate hz f ∈ center (MulAut P) := by
  have h : (⊤ : Subgroup (MulAut P)) ≤ centralizer ({translate hz f} : Set (MulAut P)) := by
    rw [← hgen]
    refine sup_le (translate_base hz f) (zpowers_le.mpr (mem_centralizer_iff.mpr ?_))
    rintro _ rfl
    apply MulEquiv.ext
    intro x
    change a x * (f (QuotientGroup.mk' M (a x)) : P) =
      a (x * (f (QuotientGroup.mk' M x) : P))
    rw [map_mul,ha]
  exact mem_center_iff.mpr fun b =>
    (mem_centralizer_iff.mp (h (mem_top b)) _ rfl).symm
end Translations
section Jordan
variable {X Y : Type} [Group X] [Group Y]
local instance finiteHom [Finite X] [Finite Y] : Finite (X →* Y) :=
  Finite.of_injective (fun f : X →* Y => (f : X → Y)) DFunLike.coe_injective
theorem primeQuotientMax [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    {H : Subgroup X} (hc : IsCoatom H) : H.Normal ∧ H.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent X := hg.isNilpotent
  have hn := normalizer_eq_top_iff.mp
    (hc.2 _ (Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hc.1)))
  refine ⟨hn, ?_⟩
  have : Nontrivial (X ⧸ H) := not_subsingleton_iff_nontrivial.mp fun h =>
    hc.1 (QuotientGroup.subgroup_eq_top_of_subsingleton H h)
  obtain ⟨k,hk,he⟩ := (hg.to_quotient H).nontrivial_iff_card.mp this
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := X ⧸ H) p
    (by rw [he]; exact dvd_pow_self _ hk.ne')
  let q := QuotientGroup.mk' H
  have hq := QuotientGroup.mk'_surjective H
  have hkq : q.ker = H := QuotientGroup.ker_mk' H
  have hgt : H < (zpowers x).comap q := by
    refine lt_of_le_of_ne (hkq.ge.trans (ker_le_comap q _)) fun h => ?_
    obtain ⟨y,hy⟩ := hq x
    have hy' : y ∈ H := h.ge (show q y ∈ zpowers x by rw [show q y = x from hy]; exact mem_zpowers _)
    have he' : x = 1 := hy.symm.trans ((QuotientGroup.eq_one_iff _).mpr hy')
    exact (orderOf_eq_prime_iff.mp hx).2 he'
  have htop : zpowers x = ⊤ := comap_injective hq ((hc.2 _ hgt).trans (comap_top q).symm)
  rw [index_eq_card,← card_top,← htop,Nat.card_zpowers,hx]
theorem basisElementary [Finite X] (hp : p.Prime) (hg : IsPGroup p X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hall (z : X) (hz : ∀ (H : Subgroup X), IsCoatom H → z ∈ H) : z ∈ frattini X := by
    change z ∈ ⨅ H ∈ {H : Subgroup X | IsCoatom H}, H
    simp only [Subgroup.mem_iInf,Set.mem_ofPred_eq]
    exact hz
  constructor
  · intro a _ b _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) b
    rw [← map_mul,← map_mul]
    apply QuotientGroup.eq.mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    have : IsCyclic (X ⧸ H) := isCyclic_of_prime_card (H.index_eq_card.symm.trans hi)
    apply QuotientGroup.eq.mp
    let r := QuotientGroup.mk' H
    change r (x*y) = r (y*x)
    rw [map_mul,map_mul]
    obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ H)
    obtain ⟨i,hi⟩ := hg (r x)
    obtain ⟨j,hj⟩ := hg (r y)
    rw [← hi,← hj]
    exact (Commute.refl g).zpow_zpow i j
  · intro a _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) a
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hall
    intro H h
    obtain ⟨hn,hi⟩ := primeQuotientMax hp hg h
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (x ^ p) = 1
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans
      (dvd_of_eq (H.index_eq_card.symm.trans hi)))
theorem basisQuotient [Finite X] (hp : p.Prime) (hg : IsPGroup p X)
    (hn : ¬ IsCyclic X) :
    IsElemAb p (⊤ : Subgroup (X ⧸ frattini X)) ∧ p < Nat.card (X ⧸ frattini X) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨basisElementary hp hg, ?_⟩
  by_contra! h
  have hcy : IsCyclic (X ⧸ frattini X) := by
    rcases subsingleton_or_nontrivial (X ⧸ frattini X) with h0|h0
    · exact isCyclic_of_subsingleton
    obtain ⟨n,hn,he⟩ := (hg.to_quotient (frattini X)).nontrivial_iff_card.mp h0
    exact isCyclic_of_prime_card (le_antisymm h (by rw [he]; exact Nat.le_self_pow hn.ne' p))
  obtain ⟨w,hw⟩ := IsCyclic.exists_zpow_surjective (G := X ⧸ frattini X)
  let q := QuotientGroup.mk' (frattini X)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini X) w
  apply hn
  refine _root_.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,frattini_nongenerating ?_⟩
  apply (Subgroup.eq_top_iff' _).mpr
  intro y
  obtain ⟨n,hn⟩ := hw (q y)
  have hm : (x ^ n)⁻¹ * y ∈ frattini X := QuotientGroup.eq.mp ((map_zpow q x n).trans hn)
  simpa using mul_mem_sup (show x ^ n ∈ zpowers x from mem_zpowers_iff.mpr ⟨n,rfl⟩) hm
section Linearize
theorem torsionAdd (hx : IsElemAb p (⊤ : Subgroup X)) (x : Additive X) : p • x = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul,hx.2 _ (Subgroup.mem_top _)]
  rfl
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
theorem quotientHomInj (N : Subgroup X) [N.Normal] :
    Function.Injective (fun f : (X ⧸ N) →* Y => f.comp (QuotientGroup.mk' N)) := by
  intro f g e
  apply MonoidHom.ext
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N w
  exact DFunLike.congr_fun e x
theorem centerElementary (hz : ZElem p P) : IsElemAb p (⊤ : Subgroup (center P)) :=
  ⟨fun x _ y _ => Subtype.ext (mem_center_iff.mp y.property x),
    fun x _ => Subtype.ext (hz _ x.property)⟩
theorem allShifts [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : ZElem p P)
    {M : Subgroup P} [M.Normal] (hzM : center P ≤ M) (hc : M < centralizer (M : Set P))
    (ht : inner P ⊔ full M = ⊤) : Nat.card (center P) ^ 2 ≤ Nat.card (center (MulAut P)) := by
  obtain ⟨hx,hd⟩ := basisQuotient hp (hg.to_quotient M) (quotientNoncyclic hzM hc)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := ((hg.to_quotient M).to_quotient (frattini (P ⧸ M))).exists_card_eq
  have h := manyHom hp hx (centerElementary hz) (k := 2) (by
    rw [hi] at hd ⊢
    have hi' : 1 < i := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hd)
    exact Nat.pow_le_pow_right hp.pos hi')
  let lift : ((P ⧸ M) →* center P) → center (MulAut P) := fun f =>
    ⟨translate hzM f, translate_central hzM f 1 (by simp [ht]) (fun _ => rfl)⟩
  exact h.trans ((Nat.card_le_card_of_injective _ (quotientHomInj (Y := center P)
    (frattini (P ⧸ M)))).trans (Nat.card_le_card_of_injective lift fun _ _ e =>
      translate_inj hzM (congrArg Subtype.val e)))
end Jordan
section Budget
theorem primeCentralCount [Finite P] (hp : p.Prime) (hz : ZElem p P)
    {J : Subgroup P} [J.Normal] (hi : J.index = p) (hzj : center P ≤ J) :
    Nat.card (center P) ≤ Nat.card (shifts J (center P) hzj) := by
  have : Fact p.Prime := ⟨hp⟩
  have hj : Nat.card (P ⧸ J) = p := J.index_eq_card.symm.trans hi
  have : IsCyclic (P ⧸ J) := isCyclic_of_prime_card hj
  have hx : IsElemAb p (⊤ : Subgroup (P ⧸ J)) := by
    refine ⟨fun x _ y _ => ?_,fun x _ => ?_⟩
    · obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := P ⧸ J)
      obtain ⟨m,rfl⟩ := hg x
      obtain ⟨n,rfl⟩ := hg y
      exact (Commute.refl g).zpow_zpow m n
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (dvd_of_eq hj))
  have h := manyHom hp hx (centerElementary hz) (k := 1) (by rw [pow_one,hj])
  rw [pow_one] at h
  exact h.trans (translationCount hzj le_rfl)
theorem disjointProduct [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {B C : Subgroup P} (hb : IsElemAb p B) (hc : IsElemAb p C)
    (hcomm : ∀ x ∈ B, ∀ y ∈ C, Commute x y) (hd : Disjoint B C) :
    Nat.card B * Nat.card C ≤ p ^ eaRank p P := by
  let f : B × C → (B ⊔ C : Subgroup P) :=
    fun z => ⟨z.1 * z.2, mul_mem_sup z.1.property z.2.property⟩
  have hi : Function.Injective f := fun _ _ e =>
    mul_injective_of_disjoint hd (congrArg Subtype.val e)
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective f hi).trans (elemBound hp hg (elemJoin hb hc hcomm))
end Budget
theorem separateLinear {X : Type} [CommGroup X] [Finite X] [Fact p.Prime]
    [Module (ZMod p) (Additive X)] {x : X} (hx : x ≠ 1) :
    ∃ f : X →* Multiplicative (ZMod p), f x ≠ 1 := by
  have : Module.Finite (ZMod p) (Additive X) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive X)
  by_contra! h
  apply hx
  apply Additive.ofMul.injective
  apply b.ext_elem
  intro i
  change b.coord i (Additive.ofMul x) = b.coord i 0
  rw [map_zero]
  exact congrArg Multiplicative.toAdd (h (AddMonoidHom.toMultiplicativeRight
    (b.coord i).toAddMonoidHom))
theorem elementaryKernel [Finite P] (hp : p.Prime) {J : Subgroup P} [J.Normal]
    (hq : IsElemAb p (⊤ : Subgroup (P ⧸ J))) : frattini P ≤ J := by
  have : Fact p.Prime := ⟨hp⟩
  let gx := commOfElementary hq
  let mx : Module (ZMod p) (Additive (P ⧸ J)) := AddCommGroup.zmodModule (torsionAdd hq)
  intro x hx
  by_contra hn
  let q := QuotientGroup.mk' J
  obtain ⟨f,hf⟩ := separateLinear (p := p) (x := q x) fun e => hn ((QuotientGroup.eq_one_iff _).mp e)
  let g := f.comp q
  have hne : g.ker ≠ ⊤ := fun h => hf (MonoidHom.mem_ker.mp
    (show x ∈ g.ker by rw [h]; exact mem_top _))
  have hd : g.ker.index ∣ p := by
    rw [index_ker]
    exact g.range.card_subgroup_dvd_card.trans (dvd_of_eq
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)))
  have hi := ((Nat.dvd_prime hp).mp hd).resolve_left fun e => hne (index_eq_one.mp e)
  exact hf (MonoidHom.mem_ker.mp (frattini_le_coatom (primeCoatom hp hi) hx))
theorem elementarySupplement {M J : Subgroup P} (hj : J.Normal) (hm : IsElemAb p M)
    (ht : J ⊔ M = ⊤) : IsElemAb p (⊤ : Subgroup (P ⧸ J)) := by
  let q := QuotientGroup.mk' J
  have reps (w : P ⧸ J) : ∃ m ∈ M, q m = w := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J w
    obtain ⟨y,hy,m,hmem,rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ J ⊔ M by rw [ht]; exact mem_top _)
    exact ⟨m,hmem,by rw [map_mul,(show QuotientGroup.mk' J y = 1 from
      (QuotientGroup.eq_one_iff _).mpr hy), one_mul]⟩
  constructor
  · intro a _ b _
    obtain ⟨x,hx,rfl⟩ := reps a
    obtain ⟨y,hy,rfl⟩ := reps b
    rw [← map_mul,← map_mul,hm.1 x hx y hy]
  · intro a _
    obtain ⟨x,hx,rfl⟩ := reps a
    rw [← map_pow,hm.2 _ hx,map_one]
theorem innerImageCount (M : Subgroup P) :
    Nat.card (M.map MulAut.conj) * Nat.card (M ⊓ center P : Subgroup P) = Nat.card M := by
  let f := MulAut.conj.comp M.subtype
  have hr : f.range = M.map MulAut.conj := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have hk : f.ker = (M ⊓ center P).subgroupOf M := by
    ext x
    rw [mem_subgroupOf,mem_inf,← conjKernel]
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  have e := rangeCount f
  rw [hr,hk,Nat.card_congr (subgroupOfEquivOfLe (inf_le_left (a := M) (b := center P))).toEquiv] at e
  exact e
theorem maximumSupplement [Finite P] (hp : p.Prime) (he : Edge p P)
    (hs : SLeFrat p P) {M J : Subgroup P} (hm : IsNormalMax p M) (hj : J.Normal)
    (ht : J ⊔ M = ⊤) : J.index ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : M.Normal := hm.2
  by_contra! hi
  have hn : M ≠ ⊥ := by
    intro h
    rw [h,sup_bot_eq] at ht
    exact hi.not_ge ((index_eq_one.mpr ht).le.trans hp.one_lt.le)
  obtain ⟨z,hz,hzc,hne⟩ := normalMeets hp he.1 M hn
  let R := M ⊓ center P
  have : Nontrivial R := ⟨⟨⟨z,hz,hzc⟩,1,fun e => hne (congrArg Subtype.val e)⟩⟩
  have hr := Finite.one_lt_card (α := R)
  have hq := elementarySupplement hj hm.1.1 ht
  have hrj : R ≤ J := fun x h =>
    elementaryKernel hp hq (hs x h.2 (hm.1.1.2 x h.1))
  have her : IsElemAb p R := ⟨fun x hx y hy => hm.1.1.1 _ hx.1 _ hy.1,
    fun x hx => hm.1.1.2 _ hx.1⟩
  have her' : IsElemAb p (⊤ : Subgroup R) :=
    ⟨fun x _ y _ => Subtype.ext (her.1 _ x.property _ y.property),
      fun x _ => Subtype.ext (her.2 _ x.property)⟩
  have hi' : p ^ 2 ≤ Nat.card (P ⧸ J) := by
    obtain ⟨n,hn⟩ := he.1.index J
    rw [← index_eq_card,hn]
    rw [hn] at hi
    exact Nat.pow_le_pow_right hp.pos
      (show 1 < n from (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hi))
  let B := M.map MulAut.conj
  let C := shifts J R hrj
  have hb : IsElemAb p B := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [← map_mul,← map_mul,hm.1.1.1 x hx y hy]
    · rintro _ ⟨x,hx,rfl⟩
      rw [← map_pow,hm.1.1.2 _ hx,map_one]
  have hc : Nat.card R ^ 2 ≤ Nat.card C :=
    (manyHom hp hq her' hi').trans (translationCount hrj inf_le_right)
  have comm : ∀ a ∈ B, ∀ b ∈ C, Commute a b := by
    rintro _ ⟨x,hx,rfl⟩ b hb
    apply MulEquiv.ext
    intro y
    rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,MulAut.conj_apply,
      map_mul,map_mul,map_inv]
    have hz := mem_center_iff.mp (hb.2 x).2 (x * b y * x⁻¹)
    calc
      _ = (b x * x⁻¹) * (x * b y * x⁻¹) * (b x * x⁻¹)⁻¹ := by
        rw [← hz, mul_inv_cancel_right]
      _ = _ := by group
  have disj : Disjoint B C := by
    apply disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    apply MulEquiv.ext
    intro y
    obtain ⟨j,hj',m,hm',rfl⟩ := mem_sup_of_normal_left.mp
      (show y ∈ J ⊔ M by rw [ht]; exact mem_top _)
    rw [map_mul,h.1 _ hj',MulAut.conj_apply,hm.1.1.1 _ hx _ hm',mul_inv_cancel_right,
      MulAut.one_apply]
  have h := (Nat.mul_le_mul_left (Nat.card B) hc).trans
    (disjointProduct hp he.2.1 hb (shiftsElem hrj her) comm disj)
  rw [he.2.2.2,← hm.1.2,← innerImageCount M] at h
  have hle : Nat.card R ^ 2 ≤ Nat.card R := Nat.le_of_mul_le_mul_left h
    (Nat.card_pos (α := B))
  exact (Nat.pow_lt_pow_right hr (show 1 < 2 by decide)).not_ge (by simpa using hle)
section Extension
theorem shiftBudget [Finite P] (hp : p.Prime) (he : Edge p P) (hs : SLeFrat p P)
    (hz : ZElem p P) {D J F : Subgroup P} (hd : IsNormalMax p D) (hj : J.Normal)
    (hne : J ≠ ⊤) (ht : J ⊔ D = ⊤) (hf : F ≤ D) (hfj : F ≤ J) :
    Nat.card (center P) * Nat.card (shifts D F hf) ≤ Nat.card D := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : J.index = p := by
    have hu := maximumSupplement hp he hs hd hj ht
    obtain ⟨n,hn⟩ := he.1.index J
    have hn' : n ≠ 0 := fun h => hne (index_eq_one.mp (by rw [hn,h,pow_zero]))
    exact le_antisymm hu (hn.symm ▸ Nat.le_self_pow hn' p)
  have hzj : center P ≤ J := fun z h =>
    frattini_le_coatom (primeCoatom hp hi) (hs z h (hz z h))
  have hzd := centerInMax hp he.1 hz hd.1
  let B := shifts J (center P) hzj
  let C := shifts D F hf
  have hb : IsElemAb p B :=
    shiftsElem hzj ⟨fun x _ y hy => mem_center_iff.mp hy x,hz⟩
  have hc : IsElemAb p C := shiftsElem hf
    ⟨fun x hx y hy => hd.1.1.1 _ (hf hx) _ (hf hy),fun x hx => hd.1.1.2 _ (hf hx)⟩
  have hcomm : ∀ a ∈ B, ∀ b ∈ C, Commute a b := by
    intro a ha b hb
    apply MulEquiv.ext
    intro x
    have h1 := ha.1 _ (hfj (hb.2 x))
    have h2 := hb.1 _ (hzd (ha.2 x))
    rw [map_mul,map_inv] at h1 h2
    rw [MulAut.mul_apply,MulAut.mul_apply]
    have ha' : a (b x) = b x * x⁻¹ * a x := mul_inv_eq_iff_eq_mul.mp h1
    have hb' : b (a x) = a x * x⁻¹ * b x := mul_inv_eq_iff_eq_mul.mp h2
    rw [ha',hb']
    calc
      _ = b x * (a x * x⁻¹) := by
        have hx := mem_center_iff.mp (ha.2 x) x⁻¹
        have eq : x⁻¹ * a x = a x * x⁻¹ := by
          apply mul_right_cancel (b := x⁻¹)
          rw [mul_assoc, hx]
        rw [mul_assoc,eq]
      _ = _ := mem_center_iff.mp (ha.2 x) _
  have hdis : Disjoint B C := by
    apply disjoint_def.mpr
    intro a ha hb
    apply MulEquiv.ext
    intro x
    obtain ⟨y,hy,z,hz',rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ J ⊔ D by rw [ht]; exact mem_top _)
    rw [map_mul,ha.1 y hy,hb.1 z hz',MulAut.one_apply]
  rw [hd.1.2,← he.2.2.2]
  exact (Nat.mul_le_mul_right _ (primeCentralCount hp hz hi hzj)).trans
    (disjointProduct hp he.2.1 hb hc hcomm hdis)
end Extension
section Cochains
variable {V : Type} [Group V]
abbrev two (q : P →* V) (L : Subgroup P) :=
  {c : V → V → L // ∀ x y z : P,
    (c (q x) (q y) : P) * c (q (x*y)) (q z) =
      (x * (c (q y) (q z) : P) * x⁻¹) * c (q x) (q (y*z))}
abbrev one (q : P →* V) (L : Subgroup P) :=
  {c : V → L // ∀ x y : P,
    (c (q (x*y)) : P) = (c (q x) : P) * (x * (c (q y) : P) * x⁻¹)}
namespace Balance
open Line31.Cyc
variable {W F Z : Type} [Group W] [CommGroup F]
  {π : W →* V} {ρ : W →* MulAut F} {u : W}
lemma columns (hπ : Function.Surjective π) (hu : π u = 1) (hz : u ∈ center W)
    (hr : ρ u = 1) (b : V → V → F)
    (hb : ∀ x y z : W, b (π x) (π y) * b (π (x*y)) (π z) =
      ρ x (b (π y) (π z)) * b (π x) (π (y*z))) :
    ∃ k : V → cochains ρ u,
      (∀ j t, (k j).val t = b (π t) j / ρ t (b 1 1)) ∧
      (∀ j, (k j).val u = 1) ∧
      ∀ g h : W, k (π (g*h)) = k (π g) * action hz hr g (k (π h)) := by
  have h1 (j : V) : b 1 j = b 1 1 := by
    obtain ⟨x,rfl⟩ := hπ j
    have he := hb 1 1 x
    simp only [map_one, one_mul, MulAut.one_apply] at he
    exact (mul_right_cancel he).symm
  let k (j : V) : cochains ρ u :=
    ⟨fun t => b (π t) j / ρ t (b 1 1), by
      constructor
      · simp [h1]
      intro t
      simp [hu, hr, h1]⟩
  refine ⟨k, fun _ _ => rfl, fun j => ?_, ?_⟩
  · change b (π u) j / ρ u (b 1 1) = 1
    rw [hu, hr, MulAut.one_apply, h1, div_self']
  intro g h
  apply Subtype.ext
  funext t
  change b (π t) (π (g*h)) / ρ t (b 1 1) =
    b (π t) (π g) / ρ t (b 1 1) *
      (b (π (t*g)) (π h) / ρ (t*g) (b 1 1) /
        ρ t (b (π g) (π h) / ρ g (b 1 1)))
  rw [map_div, map_mul ρ, MulAut.mul_apply, div_div_div_cancel_right, div_mul_div_comm,
    hb, mul_comm (ρ t (b (π g) (π h))), mul_div_mul_right_eq_div]
lemma primitive (hπ : Function.Surjective π) (hz : u ∈ center W) (hr : ρ u = 1)
    (k : V → cochains ρ u)
    (hk : ∀ g h : W, k (π (g*h)) = k (π g) * action hz hr g (k (π h)))
    {D : Type} [CommGroup D] (i : cochains ρ u →* ((W ⧸ π.ker) → D))
    (hi : Function.Bijective i)
    (hi' : ∀ f g t, i (action hz hr g f) t = i f (t * QuotientGroup.mk' π.ker g))
    (d : D) :
    ∃ f : cochains ρ u, i f 1 = d ∧ ∀ g, action hz hr g f = f * k (π g) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let q := QuotientGroup.mk' π.ker
  have h1 : k (π 1) = 1 := by
    have he := hk 1 1
    rw [one_mul, map_one (action hz hr), MulAut.one_apply] at he
    exact (mul_left_cancel ((mul_one _).trans he)).symm
  obtain ⟨f,hf⟩ := hi.2 (fun t => d * i (k (e t)) 1)
  refine ⟨f, ?_, fun g => hi.1 ?_⟩
  · rw [hf]
    change d * i (k (e 1)) 1 = d
    rw [map_one e, ← map_one π, h1, map_one, Pi.one_apply, mul_one]
  funext t
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective π.ker t
  rw [hi', map_mul i, Pi.mul_apply, hf, ← map_mul (QuotientGroup.mk' π.ker)]
  change d * i (k (π (x*g))) 1 = d * i (k (π x)) 1 * i (k (π g)) (q x)
  rw [hk, map_mul i, Pi.mul_apply, hi', one_mul, mul_assoc]
lemma upper [Finite W] [Finite V] [Finite F] (hp : p.Prime) (hw : IsPGroup p W)
    (he : ∀ z : F, z ^ p = 1) (hπ : Function.Surjective π) (hu : Nat.card π.ker = p)
    (hz : π.ker ≤ center W) (hr : ∀ g ∈ π.ker, ρ g = 1) (a : π.ker) (ha : a ≠ 1)
    (hfix : Nat.card (fixed (action (hz a.property) (hr _ a.property))) ≤ Nat.card F)
    (b : Z → V → V → F) (hinj : Function.Injective b)
    (hb : ∀ z (x y t : W), b z (π x) (π y) * b z (π (x*y)) (π t) =
      ρ x (b z (π y) (π t)) * b z (π x) (π (y*t))) :
    Nat.card Z * Nat.card F ≤ Nat.card F ^ Nat.card V * Nat.card (fixed ρ) := by
  let θ := action (hz a.property) (hr _ a.property)
  obtain ⟨hlo,hs⟩ := bound hp hw he hu hz hr a ha
  obtain ⟨i,hi,hi'⟩ := hs hfix
  have hcard : Nat.card (fixed θ) = Nat.card F := le_antisymm hfix hlo
  have hc : Nat.card (cochains ρ a.val) = Nat.card F ^ Nat.card V := by
    rw [Nat.card_congr (Equiv.ofBijective i hi), Nat.card_fun,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv, hcard]
  choose k hk hk1 hk2 using fun z => columns hπ (MonoidHom.mem_ker.mp a.property)
    (hz a.property) (hr _ a.property) (b z) (hb z)
  choose f hf hf' using fun (z : Z) (d : fixed θ) =>
    primitive hπ (hz a.property) (hr _ a.property) (k z) (hk2 z) i hi hi' d
  have hval (z : Z) (d : fixed θ) : (f z d).val a.val ∈ fixed ρ := by
    intro g
    rw [← action_eval (hz a.property) (hr _ a.property) g, hf', coe_mul,
      Pi.mul_apply, hk1, mul_one]
  choose lift hl _ using fun m : F =>
    lift_fixed hp hu hz hr a ha 1 (by intro w _ h; simpa using h) m (he m) (by simp)
  let j : (Z × fixed θ) × F → (cochains ρ a.val × fixed ρ) × F :=
    fun ⟨⟨z,d⟩,m⟩ => ((f z d * lift m, ⟨(f z d).val a.val, hval z d⟩), b z 1 1)
  have hj : Function.Injective j := by
    rintro ⟨⟨z,d⟩,m⟩ ⟨⟨w,e⟩,n⟩ h
    have hmul : f z d * lift m = f w e * lift n :=
      congrArg (fun v => v.1.1) h
    have hev : (f z d).val a.val = (f w e).val a.val :=
      congrArg (fun v => v.1.2.val) h
    have hc0 : b z 1 1 = b w 1 1 := congrArg Prod.snd h
    have hmn : m = n := by
      have hv := congrArg (ev ρ a.val) hmul
      rw [map_mul, map_mul] at hv
      change (f z d).val a.val * (lift m).val a.val =
        (f w e).val a.val * (lift n).val a.val at hv
      rw [hl, hl, hev] at hv
      exact mul_left_cancel hv
    subst n
    have hfe := mul_right_cancel hmul
    have hde : d = e := (hf z d).symm.trans ((congrArg (fun l => i l 1) hfe).trans (hf w e))
    have hzw : z = w := by
      apply hinj
      funext r s
      obtain ⟨x,rfl⟩ := hπ r
      obtain ⟨g,rfl⟩ := hπ s
      have hke : k z (π g) = k w (π g) := by
        apply mul_left_cancel (a := f z d)
        rw [← hf', hfe, hf']
      have hh := congrArg (fun l : cochains ρ a.val => l.val x) hke
      rw [hk, hk, hc0] at hh
      exact div_left_injective hh
    rw [hzw, hde]
  have h := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, hcard, hc] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos
end Balance
theorem balancedTwo [Finite P] [Finite V] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : IsNormalMax p M)
    (heq : Nat.card (full M) = Nat.card M)
    (q : P →* V) (hq : Function.Surjective q) (hle : M ≤ q.ker)
    (hc : q.ker ≤ centralizer (M : Set P)) (hi : Nat.card q.ker = p * Nat.card M)
    (hcent : ∀ x ∈ q.ker, ∀ y : P, x * y * x⁻¹ * y⁻¹ ∈ M) :
    Nat.card (two q M) * Nat.card M ≤ Nat.card M ^ Nat.card V * Nat.card (center P) := by
  have : M.Normal := hm.2
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun x y => Subtype.ext (hm.1.1.1 _ x.property _ y.property) }
  let r := QuotientGroup.mk' M
  let π := QuotientGroup.lift M q hle
  have hπ : Function.Surjective π := fun v => by
    obtain ⟨x,hx⟩ := hq v
    exact ⟨r x,hx⟩
  have hu : Nat.card π.ker = p := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := M))
    rw [← Line31.comap_card]
    exact hi
  have hz : π.ker ≤ center (P ⧸ M) := by
    intro g h
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M g
    apply mem_center_iff.mpr
    intro t
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M t
    have eq : r (x*y*x⁻¹*y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hcent x h y)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at eq
    exact eq.symm
  have ht (g : P) (h : g ∈ q.ker) : (MulAut.conjNormal g : MulAut M) = 1 :=
    MulEquiv.ext fun m => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (hc h _ m.property).symm)
  let ρ : (P ⧸ M) →* MulAut M := QuotientGroup.lift M MulAut.conjNormal
    (fun g h => ht g (hle h))
  have hr (g : P ⧸ M) (h : g ∈ π.ker) : ρ g = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M g
    exact ht x h
  have : Nontrivial π.ker := Finite.one_lt_card_iff_nontrivial.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨a,ha⟩ := exists_ne (1 : π.ker)
  let θ := Line31.Cyc.action (hz a.property) (hr _ a.property)
  have hfix : Nat.card (Line31.Cyc.fixed θ) ≤ Nat.card M := by
    rw [fullEq hm.2] at heq
    refine le_trans ?_ heq.le
    refine Line31.cocycle_count hm.2 le_rfl (fun f : Line31.Cyc.fixed θ => f.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun f => f.val.property.1) ?_
    intro f x y
    have hf : f.val.val (r x * r y) / ρ (r x) (f.val.val (r y)) = f.val.val (r x) :=
      congrFun (congrArg (Line31.Cyc.cochains ρ a.val).subtype (f.property (r y))) (r x)
    rw [map_mul]
    exact congrArg M.subtype (div_eq_iff_eq_mul.mp hf)
  have hb (z : two q M) (x y t : P ⧸ M) :
      z.val (π x) (π y) * z.val (π (x*y)) (π t) =
        ρ x (z.val (π y) (π t)) * z.val (π x) (π (y*t)) := by
    obtain ⟨i,rfl⟩ := QuotientGroup.mk'_surjective M x
    obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective M t
    rw [← map_mul, ← map_mul]
    exact Subtype.ext (z.property i j l)
  have hf : Nat.card (Line31.Cyc.fixed ρ) ≤ Nat.card (center P) := by
    let incl : Line31.Cyc.fixed ρ → center P := fun m =>
      ⟨m.val.val, mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp
        (show x * m.val.val * x⁻¹ = m.val.val from congrArg M.subtype (m.property (r x)))⟩
    exact Nat.card_le_card_of_injective incl fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (center P).subtype e))
  exact (Balance.upper hp (hg.to_quotient M) (fun z => Subtype.ext (hm.1.1.2 _ z.property))
    hπ hu hz hr a ha hfix (fun z : two q M => z.val) (fun _ _ e => Subtype.ext e) hb).trans
      (Nat.mul_le_mul_left _ hf)
abbrev trivialCocycles (V B : Type) [Group V] [AddCommGroup B] :=
  {u : V → V → B // ∀ x y z : V, u x y + u (x*y) z = u y z + u x (y*z)}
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
theorem shiftInjection [Finite P] {D F : Subgroup P} [D.Normal] (hf : F ≤ D) :
    Nat.card (one (QuotientGroup.mk' D) F) ≤ Nat.card (shifts D F hf) := by
  let q := QuotientGroup.mk' D
  have ht (f : one q F) (x : P) : q (f.val (q x)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hf (f.val _).property)
  let sh (f : one q F) : MulAut P :=
    { toFun := fun x => (f.val (q x) : P) * x
      invFun := fun x => (f.val (q x) : P)⁻¹ * x
      left_inv := by intro x; simp only [map_mul,ht,one_mul,inv_mul_cancel_left]
      right_inv := by intro x; simp only [map_mul,map_inv,ht,inv_one,one_mul,mul_inv_cancel_left]
      map_mul' := by
        intro x y
        rw [f.property]
        group }
  have hmem (f : one q F) : sh f ∈ shifts D F hf := by
    constructor
    · intro x hx
      have h1 : (f.val (q 1) : P) = 1 := by
        have h : (f.val (q 1) : P) = (f.val (q 1) : P) * (f.val (q 1) : P) := by
          simpa only [one_mul,inv_one,mul_one] using f.property 1 1
        exact mul_left_cancel ((mul_one _).trans h) |>.symm
      change (f.val (q x) : P) * x = x
      rw [show q x = q 1 by rw [map_one]; exact (QuotientGroup.eq_one_iff _).mpr hx,h1,one_mul]
    · intro x
      change (f.val (q x) : P) * x * x⁻¹ ∈ F
      rw [mul_inv_cancel_right]
      exact (f.val _).property
  apply Nat.card_le_card_of_injective (fun f => ⟨sh f,hmem f⟩)
  intro f g e
  apply Subtype.ext
  funext w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D w
  have h : sh f = sh g := congrArg Subtype.val e
  exact Subtype.ext (mul_right_cancel (b := x) (DFunLike.congr_fun h x))
theorem cancelCochains {s m f t u v w : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hms : f * s = m) (hu : u * m ≤ m ^ t * s) (hv : s ^ t ≤ v)
    (hw : f ^ t * v ≤ u * w) : f ≤ w := by
  have h1 : m ^ t ≤ u * w := by
    calc
      _ = f ^ t * s ^ t := by rw [← hms,mul_pow]
      _ ≤ _ := (Nat.mul_le_mul_left _ hv).trans hw
  have h2 : m ^ t * m ≤ m ^ t * (s * w) := by
    calc
      _ ≤ u * w * m := Nat.mul_le_mul_right _ h1
      _ = u * m * w := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu
  have h3 := Nat.le_of_mul_le_mul_left h2 (pow_pos hm t)
  rw [← hms,mul_comm s] at h3
  exact Nat.le_of_mul_le_mul_right h3 hs
theorem ontoQuotient {A : Type} [Group A] (f : P →* A) {D : Subgroup A}
    [D.Normal] (ht : f.range ⊔ D = ⊤) :
    Function.Surjective ((QuotientGroup.mk' D).comp f) := by
  intro w
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D w
  obtain ⟨_,⟨x,rfl⟩,d,hd,rfl⟩ := mem_sup_of_normal_right.mp
    (show a ∈ f.range ⊔ D by rw [ht]; exact mem_top _)
  exact ⟨x, QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hd)⟩
theorem cocycleLower [Finite P] (hp : p.Prime) (he : Edge p P)
    (hz : ZElem p P) {M : Subgroup P} (hm : IsNormalMax p M)
    (hd : IsNormalMax p (full M)) (hi : Nat.card (upstairs M) = p * Nat.card M)
    (ht : inner P ⊔ full M = ⊤) (hf : M.map MulAut.conj ≤ full M) :
    Nat.card (M.map MulAut.conj) ≤ Nat.card (shifts (full M) (M.map MulAut.conj) hf) := by
  have : (full M).Normal := hd.2
  let r := QuotientGroup.mk' (full M)
  let q := r.comp (MulAut.conj : P →* MulAut P)
  have hq : Function.Surjective q := ontoQuotient MulAut.conj ht
  have hk : q.ker = upstairs M := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hc : q.ker ≤ centralizer (M : Set P) := hk.le.trans (upstairsLe M)
  have hle : center P ≤ M := centerInMax hp he.1 hz hm.1
  have hker : (MulAut.conj : P →* MulAut P).ker ≤ M := (conjKernel P).le.trans hle
  have hcount := imageCount MulAut.conj hker
  rw [conjKernel] at hcount
  have heq : Nat.card (full M) = Nat.card M := by rw [hd.1.2,he.2.2.2,hm.1.2]
  have hu := balancedTwo hp he.1 hm heq q hq ((innerMax hm).trans hk.ge) hc (hk ▸ hi)
    (fun x hx => (show x ∈ upstairs M from hk.le hx).2)
  have ha : r.ker ≤ centralizer (M.map MulAut.conj : Set (MulAut P)) := by
    rw [show r.ker = full M from QuotientGroup.ker_mk' _]
    exact fun x hx => mem_centralizer_iff.mpr fun y hy => hd.1.1.1 _ (hf hy) _ hx
  have hw := cochainProjection MulAut.conj r hq hm.2 hm.1.1.1 hker hc ha
  rw [conjKernel] at hw
  exact (cancelCochains Nat.card_pos Nat.card_pos hcount hu
    (trivialTwo hz q) hw).trans (shiftInjection hf)
end Cochains
theorem dropIndex [Finite P] (hp : p.Prime) (hg : IsPGroup p (MulAut P))
    {D : Subgroup (MulAut P)} (hr : p < Nat.card (center P))
    (h : Nat.card (MulAut P) * p = (inner P ⊔ D).index * Nat.card P)
    (hdrop : Nat.card (MulAut P) < Nat.card P) :
    inner P ⊔ D = ⊤ ∧ inner P ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hi : (inner P ⊔ D).index < p := Nat.lt_of_mul_lt_mul_right (a := Nat.card P) (by
    rw [← h,mul_comm p]; exact Nat.mul_lt_mul_of_pos_right hdrop hp.pos)
  obtain ⟨n,hn⟩ := hg.index (inner P ⊔ D)
  have h0 : n = 0 := by
    by_contra hne
    exact hi.not_ge (by rw [hn]; exact Nat.le_self_pow hne p)
  rw [h0,pow_zero] at hn
  refine ⟨index_eq_one.mp hn,fun he => ?_⟩
  rw [hn,one_mul] at h
  have e := innerCount P
  rw [he,card_top] at e
  exact hr.ne (Nat.mul_left_cancel (Nat.card_pos (α := MulAut P)) (h.trans e.symm))
end BigOrder31
open BigOrder31
theorem noDrop_bigCentralizer [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (_hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P)) :
    Nat.card P ≤ Nat.card (MulAut P) := by
  have : M.Normal := hM.2
  obtain ⟨hd,hi,hprod⟩ := bigData hp hE hz hM (characteristicMax hM hu) hc
  by_contra! hdrop
  obtain ⟨ht,hproper⟩ := dropIndex hp hE.2.1 hr hprod hdrop
  have hzM := centerInMax hp hE.1 hz hM.1
  have hf : M.map MulAut.conj ≤ full M := map_le_iff_le_comap.mpr (innerMax hM)
  have h1 := allShifts hp hE.1 hz hzM hc ht
  have h2 := cocycleLower hp hE hz hM hd hi ht hf
  have h3 := shiftBudget hp hEA hSA hzA hd (innerNormal P) hproper ht hf
    (map_le_range MulAut.conj M)
  have h4 := imageCount MulAut.conj ((conjKernel P).le.trans hzM)
  rw [conjKernel,mul_comm] at h4
  have h5 := (Nat.mul_le_mul h1 h2).trans h3
  rw [hd.1.2,hE.2.2.2,← hM.1.2,← h4] at h5
  have h6 := Nat.le_of_mul_le_mul_right h5 (Nat.card_pos (α := M.map MulAut.conj))
  have hz1 := hp.one_lt.trans hr
  exact (Nat.pow_lt_pow_right hz1 (show 1 < 2 by decide)).not_ge (by simpa using h6)
end Proved_noDrop_bigCentralizer
section Proved_jordan_center
namespace Jordan
variable {p : ℕ} {P : Type} [Group P]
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
def NormOnto (p : ℕ) (M : Subgroup P) (x : P) : Prop :=
  ∀ z ∈ M, Commute x z → ∃ m ∈ M, (x * m) ^ p = z
variable {M B : Subgroup P}
variable {L J : Subgroup P}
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
lemma inner_fixes (x : P) : MulAut.conj x ∈ fixes M ↔ x ∈ centralizer (M : Set P) := by
  change (∀ m ∈ M, MulAut.conj x m = m) ↔ _
  simp only [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mem_centralizer_iff, SetLike.mem_coe,
    eq_comm (a := x * _)]
lemma inner_cosets [M.Normal] (x : P) :
    MulAut.conj x ∈ onCosets M ↔ QuotientGroup.mk' M x ∈ center (P ⧸ M) := by
  let q := QuotientGroup.mk' M
  have aux (y : P) : y⁻¹ * MulAut.conj x y ∈ M ↔ q y * q x = q x * q y := by
    rw [← QuotientGroup.eq_one_iff]
    change q (y⁻¹ * MulAut.conj x y) = 1 ↔ _
    rw [map_mul, map_inv, inv_mul_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
      eq_comm, mul_inv_eq_iff_eq_mul, eq_comm]
  constructor
  · intro h
    apply mem_center_iff.mpr
    intro w
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M w
    exact (aux y).mp (h y)
  · exact fun h y => (aux y).mpr (mem_center_iff.mp h (q y))
lemma central_of_conj_one {x : P} (hx : MulAut.conj x = 1) : x ∈ center P :=
  mem_center_iff.mpr fun y => (mul_inv_eq_iff_eq_mul.mp
    (show x * y * x⁻¹ = y from DFunLike.congr_fun hx y)).symm
def FixHom (M : Subgroup P) (β : MulAut P) : Set (P →* P) :=
  {f | (∀ g, f g ∈ center P) ∧ (∀ m ∈ M, f m = 1) ∧ ∀ g, β (f g) = f (β g)}
def shearAut (f : P →* P) (h : ∀ x, f x ∈ center P) (hk : ∀ x, f (f x) = 1) : MulAut P where
  toFun x := x * f x
  invFun x := x / f x
  left_inv := by intro x; simp [hk]
  right_inv := by intro x; simp [hk]
  map_mul' := by
    intro x y
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y, mem_center_iff.mp (h x) y, mul_assoc]
theorem elemAb_map' {Q : Type} [Group Q] (e : P ≃* Q) {H : Subgroup P} (h : IsElemAb p H) :
    IsElemAb p (H.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]
theorem char_of_unique {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (α : MulAut P) (x : P) :
    α x ∈ M ↔ x ∈ M := by
  have hB : IsNormalMax p (M.map α.toMonoidHom) := by
    refine ⟨⟨elemAb_map' α hM.1.1, ?_⟩, hM.2.map _ α.surjective⟩
    rw [Subgroup.card_map_of_injective α.injective]
    exact hM.1.2
  have he := hu _ hB
  constructor
  · intro h
    rw [← he] at h
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp h
    have : y = x := α.injective (by simpa using hxy)
    exact this ▸ hy
  · intro h
    rw [← he]
    exact Subgroup.mem_map.mpr ⟨x, h, rfl⟩
theorem shifts_normal {M : Subgroup P} (hch : ∀ (α : MulAut P) (x : P), α x ∈ M ↔ x ∈ M) :
    (shifts M).Normal := by
  constructor
  rintro a ⟨ha1, ha2⟩ b
  refine ⟨fun m hm => ?_, fun g => ?_⟩
  · have hm' : b⁻¹ m ∈ M := (hch b (b⁻¹ m)).mp (by simpa using hm)
    show b (a (b⁻¹ m)) = m
    rw [ha1 _ hm', MulAut.apply_inv_self]
  · have h2 := (hch b _).mpr (ha2 (b⁻¹ g))
    simpa [MulAut.mul_apply, map_mul, map_inv] using h2
theorem card_range_mul_ker {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv.symm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
theorem index_count (D : Subgroup (MulAut P)) [D.Normal] :
    ((MulAut.conj : P →* MulAut P).range ⊔ D).index * Nat.card P * Nat.card D =
      Nat.card (MulAut P) * Nat.card (D.comap (MulAut.conj : P →* MulAut P)) := by
  set ψ := (QuotientGroup.mk' D).comp (MulAut.conj : P →* MulAut P) with hψ
  have h1 : (MulAut.conj : P →* MulAut P).range ⊔ D = ψ.range.comap (QuotientGroup.mk' D) := by
    rw [hψ, MonoidHom.range_comp, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have h2 : ((MulAut.conj : P →* MulAut P).range ⊔ D).index = ψ.range.index := by
    rw [h1, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
  have h3 : D.comap (MulAut.conj : P →* MulAut P) = ψ.ker := by
    rw [hψ, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have h4 := card_range_mul_ker ψ
  have h5 := ψ.range.card_mul_index
  have h6 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  rw [h2, h3, ← h4, h6, ← h5]
  ring
theorem equiv_of_mem_sup {M : Subgroup P} (hZM : center P ≤ M) (f : P →* P)
    (hf1 : ∀ g, f g ∈ center P) (hf2 : ∀ m ∈ M, f m = 1) {γ : MulAut P}
    (hγ : γ ∈ (MulAut.conj : P →* MulAut P).range ⊔ shifts M) (g : P) : γ (f g) = f (γ g) := by
  let St : Subgroup (MulAut P) :=
    { carrier := {γ | ∀ g, γ (f g) = f (γ g)}
      mul_mem' := by
        intro a b ha hb g
        simp only [Set.mem_setOf_eq, MulAut.mul_apply] at *
        rw [hb g, ha (b g)]
      one_mem' := by intro g; rfl
      inv_mem' := by
        intro a ha g
        simp only [Set.mem_setOf_eq] at *
        have := ha (a⁻¹ g)
        rw [MulAut.apply_inv_self] at this
        rw [← this, MulAut.inv_apply_self] }
  have h1 : (MulAut.conj : P →* MulAut P).range ≤ St := by
    rintro _ ⟨x, rfl⟩ g
    show x * f g * x⁻¹ = f (x * g * x⁻¹)
    have hc1 := mem_center_iff.mp (hf1 g) x
    have hc2 := mem_center_iff.mp (hf1 g) (f x)
    rw [map_mul, map_mul, map_inv, hc1, mul_inv_cancel_right, hc2, mul_inv_cancel_right]
  have h2 : shifts M ≤ St := by
    rintro d ⟨hd1, hd2⟩ g
    have e1 : d (f g) = f g := hd1 _ (hZM (hf1 g))
    have e2 : f (d g) = f g := by
      have : d g = g * (g⁻¹ * d g) := by group
      rw [this, map_mul, hf2 _ (hd2 g), mul_one]
    show d (f g) = f (d g)
    rw [e1, e2]
  have := (sup_le h1 h2) hγ
  exact this g
lemma J_card [Finite P] (hp : p.Prime) (hE : Edge p P) (hz : ZElem p P)
    {M : Subgroup P} (hM : IsNormalMax p M) (hc : M < centralizer (M : Set P)) :
    Nat.card ((shifts M).comap (MulAut.conj : P →* MulAut P)) = p * Nat.card M := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hU, ht⟩ := big_line hp hE.1 hc
  have hk : (shifts M).comap (MulAut.conj : P →* MulAut P) = U.comap (QuotientGroup.mk' M) := by
    ext x
    constructor
    · intro hx
      have ha : MulAut.conj x ∈ shifts M := hx
      have hxc := (inner_fixes x).mp ha.1
      have hxp : x ^ p ∈ center P := central_of_conj_one (by
        rw [map_pow]; exact (shift_elem hM.1.1).2 _ ha)
      have hxm := max_contains hp hE.1 hM.1 (hz _ hxp)
        (mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hxp y)
      by_contra hout
      have hn := (central_extension hp hE.1 hM.1.1 hM.2 le_rfl U hu hU ht).2
        (shift_card hp hE hM hc) x hout hxm
      obtain ⟨m,hm,he⟩ := hn 1 M.one_mem (Commute.one_right x)
      have hxm' := max_contains hp hE.1 hM.1 he (mul_mem hxc (hc.le hm))
      exact hout (QuotientGroup.le_comap_mk' M U ((M.mul_mem_cancel_right hm).mp hxm'))
    · intro hx
      exact ⟨(inner_fixes x).mpr (ht hx), (inner_cosets x).mpr (hU hx)⟩
  rw [hk, comap_card, hu]
theorem index_p_gen {X : Type} [Group X] [Finite X] (hp : p.Prime) (hX : IsPGroup p X)
    (E : Subgroup X) (hE : E.index = p) :
    ∃ β : X, β ^ p ∈ E ∧ ∀ α : X, ∃ k : ℕ, (β ^ k)⁻¹ * α ∈ E := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hX
  have hdvd : p ∣ Nat.card X := by rw [← hE]; exact E.index_dvd_card
  have hmin : (Nat.card X).minFac = p := by
    have h1 : Nat.card X ≠ 1 := by
      intro h
      rw [h] at hdvd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
    have hmp := Nat.minFac_prime h1
    have : (Nat.card X).minFac ∣ p := by
      have h2 : (Nat.card X).minFac ∣ p ^ n := by rw [← hn]; exact Nat.minFac_dvd _
      exact hmp.dvd_of_dvd_pow h2
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp this
  haveI hEn : E.Normal := Subgroup.normal_of_index_eq_minFac_card (hE.trans hmin.symm)
  have hcardQ : Nat.card (X ⧸ E) = p := hE
  haveI : IsCyclic (X ⧸ E) := isCyclic_of_prime_card hcardQ
  obtain ⟨q, hq⟩ := IsCyclic.exists_monoid_generator (α := X ⧸ E)
  obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨β, ?_, fun α => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcardQ, pow_card_eq_one']
  · obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hq (α : X ⧸ E))
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow, hk]
theorem W_noncyclic [Finite P] (hp : p.Prime) (hP : IsPGroup p P) {M : Subgroup P} (hMn : M.Normal)
    (hZM : center P ≤ M) (hc : M < centralizer (M : Set P)) : ¬ IsCyclic (P ⧸ M) := by
  intro hcyc
  obtain ⟨c, hcC, hcM⟩ := SetLike.exists_of_lt hc
  obtain ⟨q, hq⟩ := IsCyclic.exists_monoid_generator (α := P ⧸ M)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hdec : ∀ x : P, ∃ j : ℕ, (g ^ j)⁻¹ * x ∈ M := fun x => by
    obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp (hq (x : P ⧸ M))
    exact ⟨j, by rw [← QuotientGroup.eq, QuotientGroup.mk_pow, hj]⟩
  obtain ⟨j, hj⟩ := hdec c
  have hgC : g ^ j ∈ centralizer (M : Set P) := by
    have := mul_mem hcC (hc.le (inv_mem hj))
    convert this using 1
    group
  have hgM : g ^ j ∉ M := fun h => hcM (by
    have := mul_mem h hj
    convert this using 1
    group)
  apply hgM
  apply hZM
  rw [mem_center_iff]
  intro x
  obtain ⟨i, hi⟩ := hdec x
  have h1 : Commute (g ^ i) (g ^ j) := Commute.pow_pow_self g i j
  have h2 : ((g ^ i)⁻¹ * x) * g ^ j = g ^ j * ((g ^ i)⁻¹ * x) := mem_centralizer_iff.mp hgC _ hi
  calc x * g ^ j = g ^ i * (((g ^ i)⁻¹ * x) * g ^ j) := by group
    _ = g ^ i * (g ^ j * ((g ^ i)⁻¹ * x)) := by rw [h2]
    _ = (g ^ i * g ^ j) * ((g ^ i)⁻¹ * x) := by group
    _ = (g ^ j * g ^ i) * ((g ^ i)⁻¹ * x) := by rw [h1.eq]
    _ = g ^ j * x := by group
lemma plane {E : Type} [CommGroup E] [Finite E] [Fact p.Prime]
    (he : ∀ z : E, z ^ p = 1) (hne : ¬ IsCyclic E)
    (T : MulAut E) {n : ℕ} (ht : T ^ (p ^ n) = 1) :
    ∃ u v : E, u ≠ 1 ∧ T u = u ∧ v ∉ zpowers u ∧ (T v = v ∨ T v = v * u) := by
  by_cases hid : ∀ x, T x = x
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp fun h =>
      hne isCyclic_of_subsingleton
    obtain ⟨u, hu⟩ := exists_ne (1 : E)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ zpowers u := by
      by_contra! hall
      exact hne ⟨u, hall⟩
    exact ⟨u, v, hu, hid u, hv, Or.inl (hid v)⟩
  push Not at hid
  obtain ⟨a, ha⟩ := hid
  let d := T.toMonoidHom / MonoidHom.id E
  have hd (x : E) : d x = T x / x := rfl
  have hne' : d.range ≠ ⊥ := by
    intro h
    have hx : d a ∈ d.range := ⟨a,rfl⟩
    rw [h, mem_bot, hd, div_eq_one] at hx
    exact ha hx
  let f : d.range → d.range := fun x => ⟨T x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨T y, by rw [← hy, hd, hd, map_div]⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (T.injective (congrArg Subtype.val h))
  let σ := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  have hσ : σ ^ (p ^ n) = 1 := by
    have aux (k : ℕ) (x : d.range) : ((σ ^ k) x).val = (T ^ k) x.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ' T, Equiv.Perm.mul_apply, MulAut.mul_apply]
        exact congrArg T ih
    exact Equiv.ext fun x => Subtype.ext ((aux _ x).trans (by rw [ht]; rfl))
  let _ := Fintype.ofFinite d.range
  have hE : IsPGroup p E := fun x => ⟨1, by rw [pow_one, he]⟩
  have hcard := (hE.to_subgroup d.range).card_eq_or_dvd.resolve_left
    (fun h => hne' (eq_bot_of_card_eq _ h))
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨u,hu,hu1⟩ := Equiv.Perm.exists_fixed_point_of_prime' hcard hσ
    (a := 1) (Subtype.ext (map_one T))
  have hfix : T u.val = u.val := congrArg Subtype.val hu
  obtain ⟨v,hv⟩ := u.property
  rw [hd, div_eq_iff_eq_mul, mul_comm] at hv
  refine ⟨u.val, v, fun h => hu1 (Subtype.ext h), hfix, ?_, Or.inr hv⟩
  intro h
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp h
  have hv' : T v = v := by rw [← hi, map_zpow, hfix]
  exact hu1 (Subtype.ext (mul_left_cancel (hv.symm.trans (hv'.trans (mul_one _).symm))))
abbrev Line (p : ℕ) := Multiplicative (ZMod p)
def vanishing (M : Subgroup P) (E : Type) [CommGroup E] : Subgroup (P →* E) where
  carrier := {f | ∀ m ∈ M, f m = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by intro f g hf hg x hx; rw [MonoidHom.mul_apply, hf x hx, hg x hx, one_mul]
  inv_mem' := by intro f hf x hx; rw [MonoidHom.inv_apply, hf x hx, inv_one]
theorem mr_coatom_hom [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P) {M : Subgroup P}
    (hM : IsCoatom M) {Z : Type} [Group Z] (hZ : Nat.card Z = p) :
    ∃ f : P →* Z, ∀ x, f x = 1 ↔ x ∈ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hN : M.Normal := (Group.normalizerCondition_of_isNilpotent).normal_of_coatom M hM
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  have hnt : Nontrivial (P ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h)
  obtain ⟨n, hn, hc⟩ := hQ.nontrivial_iff_card.mp hnt
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p
    (by rw [hc]; exact dvd_pow_self p hn.ne')
  let H := (zpowers g).comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun he => ?_)
    · change (QuotientGroup.mk' M x) ∈ zpowers g
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
      have hxH : x ∈ H := by
        change (QuotientGroup.mk' M x) ∈ zpowers g
        rw [QuotientGroup.mk'_apply, hx]
        exact mem_zpowers g
      rw [← he] at hxH
      have h1 : g = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxH
      rw [h1, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
  have hHtop : H = ⊤ := hM.2 H hMH
  have hall : ∀ q : P ⧸ M, q ∈ zpowers g := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : x ∈ H := hHtop ▸ mem_top x
    exact hx
  have hcard : Nat.card (P ⧸ M) = p := (orderOf_eq_card_of_forall_mem_zpowers hall).symm.trans hg
  let e := mulEquivOfPrimeCardEq hcard hZ
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), fun x => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x
theorem mr_center_map (α : MulAut P) {z : P} (hz : z ∈ center P) : α z ∈ center P := by
  rw [mem_center_iff] at hz ⊢
  intro g
  have : g = α (α.symm g) := (MulEquiv.apply_symm_apply α g).symm
  rw [this, ← map_mul, ← map_mul, hz]
lemma character_onto [Fact p.Prime] {G : Type} [Group G] {f : G →* Line p}
    (h : f ≠ 1) : Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 1 := by
    by_contra! hh
    exact h (MonoidHom.ext hh)
  intro y
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (show Nat.card (Line p) = p from Nat.card_zmod _) hx (g' := y))
  exact ⟨x ^ m, by rw [map_zpow, hm]⟩
lemma dual_noncyclic [Finite P] [Fact p.Prime] (hP : IsPGroup p P)
    (M : Subgroup P) [M.Normal] (hn : ¬ IsCyclic (P ⧸ M)) :
    ¬ IsCyclic (vanishing M (Line p)) := by
  intro hcy
  obtain ⟨f, hf⟩ := IsCyclic.exists_generator (α := vanishing M (Line p))
  have hc : Nat.card (Line p) = p := Nat.card_zmod _
  have hx : ∃ x : P, ∀ y : P, f.val y ∈ zpowers (f.val x) := by
    by_cases h : ∀ x, f.val x = 1
    · exact ⟨1, fun y => (h y).symm ▸ one_mem _⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    exact ⟨x, fun _ => mem_zpowers_of_prime_card hc hx⟩
  obtain ⟨x,hx⟩ := hx
  let q := QuotientGroup.mk' M
  have hn' : zpowers (q x) ≠ ⊤ := fun h =>
    hn ⟨q x, fun y => (h ▸ mem_top y : y ∈ zpowers (q x))⟩
  obtain ⟨K,hK,hxK⟩ := (eq_top_or_exists_le_coatom (zpowers (q x))).resolve_left hn'
  obtain ⟨g,hg⟩ := mr_coatom_hom (hP.to_quotient M) hK hc
  let v : vanishing M (Line p) := ⟨g.comp q, fun m hm => by
    change g (QuotientGroup.mk m) = 1
    rw [(QuotientGroup.eq_one_iff m).mpr hm, map_one]⟩
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (hf v)
  have hv (y : P) : f.val y ^ i = g (q y) :=
    congrArg (fun h : vanishing M (Line p) => h.val y) hi
  have hx1 := (hv x).trans ((hg _).mpr (hxK (mem_zpowers _)))
  apply hK.1
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M w
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (hx y)
  apply (hg _).mp
  change g (q y) = 1
  rw [← hv, ← hj, ← zpow_mul, mul_comm, zpow_mul, hx1, one_zpow]
local instance centerComm (P : Type) [Group P] : CommGroup (center P) :=
  { (inferInstance : Group (center P)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x.val) }
def onCenter (β : MulAut P) : MulAut (center P) where
  toFun x := ⟨β x, mr_center_map β x.property⟩
  invFun x := ⟨β.symm x, mr_center_map β.symm x.property⟩
  left_inv x := Subtype.ext (β.symm_apply_apply x)
  right_inv x := Subtype.ext (β.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul β x.val y.val)
def onDual (M : Subgroup P) (β : MulAut P) (hb : ∀ x, β x ∈ M ↔ x ∈ M) (p : ℕ) :
    MulAut (vanishing M (Line p)) where
  toFun f := ⟨f.val.comp β.toMonoidHom, fun x hx => f.property _ ((hb x).mpr hx)⟩
  invFun f := ⟨f.val.comp β.symm.toMonoidHom,
    fun x hx => f.property _ ((hb _).mp (by simpa using hx))⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (β.apply_symm_apply x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (β.symm_apply_apply x))
  map_mul' _ _ := rfl
def maps (M : Subgroup P) (β : MulAut P) : Subgroup (P →* center P) where
  carrier := {f | (∀ m ∈ M, f m = 1) ∧ ∀ x, onCenter β (f x) = f (β x)}
  one_mem' := ⟨fun _ _ => rfl, fun _ => map_one _⟩
  mul_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun x hx => by rw [MonoidHom.mul_apply,hf _ hx,hg _ hx,one_mul],
      fun x => by rw [MonoidHom.mul_apply,map_mul,hf',hg',MonoidHom.mul_apply]⟩
  inv_mem' := by
    rintro f ⟨hf,hf'⟩
    exact ⟨fun x hx => by rw [MonoidHom.inv_apply,hf _ hx,inv_one],
      fun x => by rw [MonoidHom.inv_apply,map_inv,hf',MonoidHom.inv_apply]⟩
section Tensors
variable [Fact p.Prime]
def scalar (hz : ZElem p P) (z : center P) : Line p →* center P where
  toFun i := z ^ i.toAdd.val
  map_one' := by change z ^ (0 : ZMod p).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' i j := by
    change z ^ (i.toAdd + j.toAdd).val = z ^ i.toAdd.val * z ^ j.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) (Subtype.ext (hz z z.property))
lemma scalar_unit (hz : ZElem p P) (z : center P) :
    scalar hz z (Multiplicative.ofAdd 1) = z := by
  change z ^ (1 : ZMod p).val = z
  rw [ZMod.val_one, pow_one]
lemma scalar_inj (hz : ZElem p P) {z : center P} (hn : z ≠ 1) :
    Function.Injective (scalar hz z) := by
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  by_contra h
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card
    (show Nat.card (Line p) = p from Nat.card_zmod _) h (g' := Multiplicative.ofAdd 1))
  apply hn
  calc
    z = scalar hz z (Multiplicative.ofAdd 1) := (scalar_unit hz z).symm
    _ = 1 := by rw [← hi, map_zpow, hy, one_zpow]
lemma scalar_act (hz : ZElem p P) (β : MulAut P) (z : center P) (i : Line p) :
    onCenter β (scalar hz z i) = scalar hz (onCenter β z) i :=
  map_pow _ _ _
lemma scalar_mul (hz : ZElem p P) (z w : center P) (i : Line p) :
    scalar hz (z*w) i = scalar hz z i * scalar hz w i :=
  mul_pow z w i.toAdd.val
lemma maps_large [Finite P] (hz : ZElem p P) {M : Subgroup P} {β : MulAut P}
    {a : P →* center P} (ha : a ∈ maps M β) (ha1 : a ≠ 1)
    {b : P →* center P} (hb : b ∈ maps M β) (hb' : b ∉ zpowers a) :
    p < Nat.card (maps M β) := by
  have : Finite (P →* center P) :=
    Finite.of_injective (fun f : P →* center P => (f : P → center P)) DFunLike.coe_injective
  have hap : a ^ p = 1 := MonoidHom.ext fun x => by
    rw [MonoidHom.pow_apply]
    exact Subtype.ext (hz _ (a x).property)
  by_contra! h
  have he := eq_of_le_of_card_ge (zpowers_le.mpr ha)
    (by rw [Nat.card_zpowers, orderOf_eq_prime hap ha1]; exact h)
  exact hb' (he.ge hb)
lemma tensor_bound [Finite P] (hz : ZElem p P) {M : Subgroup P} (β : MulAut P)
    (hβM : ∀ x, β x ∈ M ↔ x ∈ M)
    (f g : vanishing M (Line p)) (hf : f ≠ 1) (hf' : onDual M β hβM p f = f)
    (hg : g ∉ zpowers f)
    (hg' : onDual M β hβM p g = g ∨ onDual M β hβM p g = g * f)
    (z w : center P) (hz1 : z ≠ 1) (hz' : onCenter β z = z)
    (hw : w ∉ zpowers z) (hw' : onCenter β w = w ∨ onCenter β w = w * z) :
    p < Nat.card (maps M β) := by
  have hfx (x : P) : f.val (β x) = f.val x :=
    congrArg (fun l : vanishing M (Line p) => l.val x) hf'
  obtain ⟨x,hx⟩ := character_onto (show f.val ≠ 1 from fun h => hf (Subtype.ext h))
    (Multiplicative.ofAdd 1)
  let a := (scalar hz z).comp f.val
  have ha : a ∈ maps M β := by
    refine ⟨fun m hm => ?_, fun y => ?_⟩
    · rw [MonoidHom.comp_apply, f.property _ hm, map_one]
    · rw [MonoidHom.comp_apply, scalar_act, hz', MonoidHom.comp_apply, hfx]
  have hax : a x = z := by rw [MonoidHom.comp_apply,hx,scalar_unit]
  have ha1 : a ≠ 1 := fun h => hz1 (hax.symm.trans (DFunLike.congr_fun h x))
  have notpow (b : P →* center P) (he : ∃ t ∈ zpowers z, b x = w * t) :
      b ∉ zpowers a := by
    obtain ⟨t,ht,he⟩ := he
    intro hb
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hb
    rw [← hi, MonoidHom.zpow_apply, hax] at he
    exact hw (((zpowers z).mul_mem_cancel_right ht).mp
      (he ▸ (zpowers z).zpow_mem (mem_zpowers _) i))
  rcases hg' with h | h
  · let b := (scalar hz z).comp g.val
    have hb : b ∈ maps M β := by
      refine ⟨fun m hm => ?_, fun y => ?_⟩
      · rw [MonoidHom.comp_apply, g.property _ hm, map_one]
      · have hgy : g.val (β y) = g.val y :=
          congrArg (fun l : vanishing M (Line p) => l.val y) h
        rw [MonoidHom.comp_apply, scalar_act, hz', MonoidHom.comp_apply, hgy]
    apply maps_large hz ha ha1 hb
    intro hb'
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hb'
    apply hg
    refine mem_zpowers_iff.mpr ⟨i, Subtype.ext (MonoidHom.ext fun y => ?_)⟩
    change (f.val ^ i) y = g.val y
    apply scalar_inj hz hz1
    rw [MonoidHom.zpow_apply, map_zpow]
    exact (MonoidHom.zpow_apply a i y).symm.trans (DFunLike.congr_fun hi y)
  rcases hw' with k | k
  · let b := (scalar hz w).comp f.val
    have hb : b ∈ maps M β := by
      refine ⟨fun m hm => ?_, fun y => ?_⟩
      · rw [MonoidHom.comp_apply, f.property _ hm, map_one]
      · rw [MonoidHom.comp_apply, scalar_act, k, MonoidHom.comp_apply, hfx]
    exact maps_large hz ha ha1 hb (notpow b ⟨1, one_mem _, by
      rw [MonoidHom.comp_apply,hx,scalar_unit,mul_one]⟩)
  let b := (scalar hz w).comp f.val * (scalar hz z).comp g.val
  have hb : b ∈ maps M β := by
    refine ⟨fun m hm => ?_, fun y => ?_⟩
    · simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, f.property _ hm,
        g.property _ hm, map_one, one_mul]
    · have hgy : g.val (β y) = g.val y * f.val y :=
        congrArg (fun l : vanishing M (Line p) => l.val y) h
      simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, scalar_act,
        k, hz', scalar_mul, hfx, hgy]
      ac_rfl
  apply maps_large hz ha ha1 hb
  refine notpow b ⟨scalar hz z (g.val x), (zpowers z).pow_mem (mem_zpowers _) (g.val x).toAdd.val, ?_⟩
  simp only [b, MonoidHom.mul_apply, MonoidHom.comp_apply, hx, scalar_unit]
end Tensors
theorem jordan_count [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hz : ZElem p P) (hr : p < Nat.card (center P)) {M : Subgroup P} (hMn : M.Normal)
    (hW : ¬ IsCyclic (P ⧸ M)) (β : MulAut P) (hβM : ∀ x, β x ∈ M ↔ x ∈ M) :
    p < Nat.card (FixHom M β) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (P →* Line p) :=
    Finite.of_injective (fun f : P →* Line p => (f : P → Line p)) DFunLike.coe_injective
  have : Finite (P →* P) :=
    Finite.of_injective (fun f : P →* P => (f : P → P)) DFunLike.coe_injective
  obtain ⟨n,hn⟩ := hA β
  have hd : (onDual M β hβM p) ^ (p ^ n) = 1 := by
    have act (k : ℕ) (l : vanishing M (Line p)) (y : P) :
        ((onDual M β hβM p ^ k) l).val y = l.val ((β ^ k) y) := by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ β, MulAut.mul_apply, MulAut.mul_apply]
        exact ih (β y)
    exact MulEquiv.ext fun l => Subtype.ext (MonoidHom.ext fun y =>
      (act _ l y).trans (by rw [hn]; rfl))
  have hc : (onCenter β) ^ (p ^ n) = 1 := by
    have act (k : ℕ) (z : center P) : ((onCenter β ^ k) z).val = (β ^ k) z.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ' β, MulAut.mul_apply, MulAut.mul_apply]
        exact congrArg β ih
    exact MulEquiv.ext fun z => Subtype.ext ((act _ z).trans (by rw [hn]; rfl))
  have ed (l : vanishing M (Line p)) : l ^ p = 1 := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    change (l.val ^ p) y = 1
    rw [MonoidHom.pow_apply]
    have hc' : Nat.card (Line p) = p := Nat.card_zmod _
    simpa only [hc'] using (show l.val y ^ Nat.card (Line p) = 1 from pow_card_eq_one')
  have ez (z : center P) : z ^ p = 1 := Subtype.ext (hz z z.property)
  have hnz : ¬ IsCyclic (center P) := by
    intro h
    obtain ⟨z,hz'⟩ := IsCyclic.exists_generator (α := center P)
    exact hr.not_ge ((orderOf_eq_card_of_forall_mem_zpowers hz') ▸
      Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (ez z)))
  obtain ⟨f,g,hf,hf',hg,hg'⟩ := plane ed (dual_noncyclic hP M hW) _ hd
  obtain ⟨z,w,hz1,hz',hw,hw'⟩ := plane ez hnz _ hc
  have h := tensor_bound hz β hβM f g hf hf' hg hg' z w hz1 hz' hw hw'
  let i : maps M β → FixHom M β := fun a => ⟨(center P).subtype.comp a.val,
    fun x => (a.val x).property, fun m hm => congrArg Subtype.val (a.property.1 m hm),
    fun x => congrArg Subtype.val (a.property.2 x)⟩
  exact lt_of_lt_of_le h (Nat.card_le_card_of_injective i fun _ _ he =>
    Subtype.ext (MonoidHom.ext fun x => Subtype.ext
      (congrArg (fun u : FixHom M β => u.val x) he)))
end Jordan
variable {p : ℕ} {P : Type} [Group P]
open Jordan in
theorem jordan_center [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P))
    (hcard : Nat.card (MulAut P) = Nat.card P) : p < Nat.card (center (MulAut P)) := by
  have hch := char_of_unique hM hu
  haveI hDn : (shifts M).Normal := shifts_normal hch
  have hDcard := shift_card hp hE hM hc
  have hJ := J_card hp hE hz hM hc
  have hZM : center P ≤ M := fun x hx => max_contains hp hE.1 hM.1 (hz x hx)
    (mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp hx y)
  have hcnt := index_count (P := P) (shifts M)
  rw [hJ, hDcard] at hcnt
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hcnt' : ((MulAut.conj : P →* MulAut P).range ⊔ shifts M).index * Nat.card P =
      Nat.card (MulAut P) * p := by
    apply Nat.eq_of_mul_eq_mul_right hMpos
    rw [hcnt]
    ring
  rw [hcard, mul_comm (Nat.card P)] at hcnt'
  have hidx : ((MulAut.conj : P →* MulAut P).range ⊔ shifts M).index = p :=
    Nat.eq_of_mul_eq_mul_right hPpos hcnt'
  obtain ⟨β, -, hβ⟩ := index_p_gen hp hE.2.1 _ hidx
  have hpow : ∀ f : P →* P, (∀ g, β (f g) = f (β g)) → ∀ k : ℕ, ∀ g, (β ^ k) (f g) = f ((β ^ k) g) := by
    intro f hf k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [pow_succ, MulAut.mul_apply, MulAut.mul_apply, hf, ih]
  have hall : ∀ f ∈ FixHom M β, ∀ α : MulAut P, ∀ g, α (f g) = f (α g) := by
    rintro f ⟨hf1, hf2, hf3⟩ α g
    obtain ⟨k, hk⟩ := hβ α
    obtain ⟨γ, hγE, rfl⟩ : ∃ γ ∈ (MulAut.conj : P →* MulAut P).range ⊔ shifts M, α = β ^ k * γ :=
      ⟨_, hk, by group⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, equiv_of_mem_sup hZM f hf1 hf2 hγE, hpow f hf3 k]
  have hW := W_noncyclic hp hE.1 hM.2 hZM hc
  have hjc := jordan_count hp hE.1 hE.2.1 hz hr hM.2 hW β (hch β)
  have hkk : ∀ f ∈ FixHom M β, ∀ x, f (f x) = 1 := fun f hf x => hf.2.1 _ (hZM (hf.1 x))
  let Φ : FixHom M β → center (MulAut P) := fun f =>
    ⟨shearAut f.1 f.2.1 (hkk f.1 f.2), mem_center_iff.mpr fun α => by
      ext g
      show α (g * f.1 g) = α g * f.1 (α g)
      rw [map_mul, hall f.1 f.2 α g]⟩
  have hinj : Function.Injective Φ := by
    intro f₁ f₂ h
    have h' := congrArg (fun z : center (MulAut P) => (z : MulAut P)) h
    apply Subtype.ext
    ext x
    have := DFunLike.congr_fun h' x
    exact mul_left_cancel (this : x * f₁.1 x = x * f₂.1 x)
  have hle := Nat.card_le_card_of_injective Φ hinj
  exact lt_of_lt_of_le hjc hle
end Proved_jordan_center
section Leaves
variable {p : ℕ} {P : Type} [Group P]
theorem cyclic_aut_card {X : Type} [Group X] [Finite X] [IsCyclic X] :
    Nat.card (MulAut X) ≤ Nat.card X ∧ (1 < Nat.card X → Nat.card (MulAut X) < Nat.card X) := by
  rw [IsCyclic.card_mulAut]
  exact ⟨Nat.totient_le _, Nat.totient_lt _⟩
end Leaves
section Local
variable {p : ℕ} {P : Type} [Group P]
theorem elemAb_map {Q : Type} [Group Q] (e : P ≃* Q) {H : Subgroup P} (h : IsElemAb p H) :
    IsElemAb p (H.map e.toMonoidHom) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]
theorem eaRank_sub {Q : Type} [Group Q] (e : P ≃* Q) :
    {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k} ⊆
      {k : ℕ | ∃ H : Subgroup Q, IsElemAb p H ∧ Nat.card H = p ^ k} := by
  rintro k ⟨H, hH, hc⟩
  exact ⟨H.map e.toMonoidHom, elemAb_map e hH, by
    rw [Subgroup.card_map_of_injective e.injective]; exact hc⟩
theorem eaRank_congr {Q : Type} [Group Q] (e : P ≃* Q) : eaRank p P = eaRank p Q := by
  unfold eaRank
  rw [Set.Subset.antisymm (eaRank_sub e) (eaRank_sub e.symm)]
theorem maxCost_map {Q : Type} [Group Q] (e : P ≃* Q) (M : Subgroup P) :
    maxCost p (M.map e.toMonoidHom) = maxCost p M := by
  unfold maxCost
  rw [Subgroup.coe_map, ← Subgroup.map_normalClosure _ _ e.surjective, ← Subgroup.map_commutator,
    Subgroup.card_map_of_injective e.injective]
theorem qInv_sub {Q : Type} [Group Q] (e : P ≃* Q) :
    {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c} ⊆
      {c : ℕ | ∃ M : Subgroup Q, IsMaximum p M ∧ maxCost p M = c} := by
  rintro c ⟨M, hM, hc⟩
  refine ⟨M.map e.toMonoidHom, ⟨elemAb_map e hM.1, ?_⟩, by rw [maxCost_map]; exact hc⟩
  rw [Subgroup.card_map_of_injective e.injective, hM.2, eaRank_congr e]
theorem qInv_congr {Q : Type} [Group Q] (e : P ≃* Q) : qInv p P = qInv p Q := by
  unfold qInv
  rw [Set.Subset.antisymm (qInv_sub e) (qInv_sub e.symm)]
theorem zExp_congr {Q : Type} [Group Q] (e : P ≃* Q) : zExp P = zExp Q :=
  Monoid.exponent_eq_of_mulEquiv (Subgroup.centerCongr e)
theorem le_centralizer {M : Subgroup P} (hM : IsMaximum p M) : M ≤ centralizer (M : Set P) :=
  fun x hx => mem_centralizer_iff.mpr fun h hh => hM.1.1 h hh x hx
theorem center_nonelem_big {M : Subgroup P} (hM : IsMaximum p M) (hz : ¬ ZElem p P) :
    M < centralizer (M : Set P) := by
  obtain ⟨z, hzc, hzp⟩ : ∃ z ∈ center P, z ^ p ≠ 1 := by
    by_contra h
    push Not at h
    exact hz h
  refine lt_of_le_of_ne (le_centralizer hM) fun heq => hzp (hM.1.2 z ?_)
  rw [heq]
  exact mem_centralizer_iff.mpr fun h _ => mem_center_iff.mp hzc h
theorem sCard_eq (hz : ZElem p P) : sCard p P = Nat.card (center P) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun z => ⟨fun h => h.1, fun h => ⟨h, hz z h⟩⟩)
theorem sle_frat [Finite P] (hp : p.Prime) (hE : Edge p P) : SLeFrat p P := by
  intro z hz hzp
  by_contra hzf
  obtain ⟨H, ⟨e⟩⟩ := split_central hp hE.1 hz hzp hzf
  have hz1 : z ≠ 1 := fun h => hzf (h ▸ one_mem _)
  haveI : Nontrivial (zpowers z) :=
    ⟨⟨⟨z, mem_zpowers z⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩⟩
  have hcomm : ∀ x y : zpowers z, x * y = y * x := by
    intro x y
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp x.2
    obtain ⟨l, hl⟩ := mem_zpowers_iff.mp y.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hk, ← hl]
    exact zpow_mul_comm z k l
  have := rank_strict_of_abelian_factor hp hE.1 hE.2.1 hE.2.2.1 e hcomm
  have := hE.2.2.2
  omega
theorem comm_of_aut_cyclic {X : Type} [Group X] (h : IsCyclic (MulAut X)) : IsMulCommutative X := by
  apply MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (MulAut.conj : X →* MulAut X)
  intro x hx
  exact mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y)).symm
theorem comm_of_cyclic {X : Type} [Group X] (h : IsCyclic X) : IsMulCommutative X := by
  apply MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (MonoidHom.id X)
  intro x hx
  rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hx
  rw [hx]
  exact one_mem _
end Local
theorem const_of_mono {f : ℕ → ℕ} {n i0 : ℕ} (hn : 1 ≤ n) (hper : ∀ i, f (i + n) = f i)
    (hmono : ∀ i, i0 ≤ i → f i ≤ f (i + 1)) : ∀ i, i0 ≤ i → f (i + 1) = f i := by
  intro i hi
  have key : ∀ j, f (i + 1) ≤ f (i + 1 + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hmono (i + 1 + j) (by omega))
  have h := key (n - 1)
  rw [show i + 1 + (n - 1) = i + n by omega, hper] at h
  exact le_antisymm h (hmono i hi)
theorem const_of_anti {f : ℕ → ℕ} {n i0 : ℕ} (hn : 1 ≤ n) (hper : ∀ i, f (i + n) = f i)
    (hanti : ∀ i, i0 ≤ i → f (i + 1) ≤ f i) : ∀ i, i0 ≤ i → f (i + 1) = f i := by
  intro i hi
  have key : ∀ j, f (i + 1 + j) ≤ f (i + 1) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hanti (i + 1 + j) (by omega)).trans ih
  have h := key (n - 1)
  rw [show i + 1 + (n - 1) = i + n by omega, hper] at h
  exact le_antisymm (hanti i hi) h
abbrev Lv (G : Type) [Group G] (i : ℕ) := (tower G i).1
instance lvGroup (G : Type) [Group G] (i : ℕ) : Group (Lv G i) := (tower G i).2
section Cycle
variable {G : Type} [Group G]
theorem lvFinite (hc : OnCycle G) (i : ℕ) : Finite (Lv G i) := (NilReduction.levelCycle hc i).1
theorem period (hc : OnCycle G) : ∃ n, 2 ≤ n ∧ (∀ i, Nonempty (Lv G (i + n) ≃* Lv G i)) ∧
    ∀ i k, Nonempty (Lv G (i + k * n) ≃* Lv G i) := by
  obtain ⟨_, _, n, hn, ⟨e⟩⟩ := hc
  have h1 : ∀ i, Nonempty (Lv G (i + n) ≃* Lv G i) := by
    intro i
    rw [Nat.add_comm i n]
    obtain ⟨a⟩ := NilReduction.levelAdd G n i
    obtain ⟨b⟩ := NilReduction.levelCongr e i
    exact ⟨a.trans b⟩
  refine ⟨n, hn, h1, fun i k => ?_⟩
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨MulEquiv.refl _⟩
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    obtain ⟨a⟩ := h1 (i + k * n)
    obtain ⟨b⟩ := ih
    exact ⟨a.trans b⟩
theorem back_cyclic (hc : OnCycle G) (i : ℕ) (h : IsCyclic (Lv G (i + 1))) : IsCyclic (Lv G i) := by
  haveI := lvFinite hc i
  by_contra hn
  have h' : IsCyclic (MulAut (Lv G i)) := h
  exact aut_noncomm (comm_of_aut_cyclic h') hn (comm_of_cyclic h')
theorem back_many (hc : OnCycle G) :
    ∀ k m N, m + k = N → IsCyclic (Lv G N) → IsCyclic (Lv G m) := by
  intro k
  induction k with
  | zero =>
    intro m N h hN
    subst h
    exact hN
  | succ k ih =>
    intro m N h hN
    exact back_cyclic hc m (ih (m + 1) N (by omega) hN)
theorem noncyclic (hc : OnCycle G) (j : ℕ) : ¬ IsCyclic (Lv G j) := by
  intro hj
  obtain ⟨n, hn, h1, _⟩ := period hc
  obtain ⟨e⟩ := h1 j
  have hjn : IsCyclic (Lv G (j + n)) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hall : ∀ m, m ≤ j + n → IsCyclic (Lv G m) := fun m hm =>
    back_many hc (j + n - m) m (j + n) (by omega) hjn
  have hcard : ∀ m, m + 1 ≤ j + n → Nat.card (Lv G (m + 1)) ≤ Nat.card (Lv G m) := by
    intro m hm
    haveI := lvFinite hc m
    haveI : IsCyclic (Lv G m) := hall m (by omega)
    exact (cyclic_aut_card (X := Lv G m)).1
  have hchain : ∀ t, 1 + t ≤ n → Nat.card (Lv G (1 + t)) ≤ Nat.card (Lv G 1) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      exact (hcard (1 + t) (by omega)).trans (ih (by omega))
  have hn1 := hchain (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at hn1
  have hG0 : IsCyclic (Lv G 0) := hall 0 (by omega)
  haveI := lvFinite hc 0
  obtain ⟨e0⟩ := h1 0
  have hc0 : Nat.card (Lv G (0 + n)) = Nat.card (Lv G 0) := Nat.card_congr e0.toEquiv
  rw [Nat.zero_add] at hc0
  have h10 : Nat.card (Lv G 1) = Nat.card (MulAut (Lv G 0)) := rfl
  by_cases h1G : 1 < Nat.card (Lv G 0)
  · have := (cyclic_aut_card (X := Lv G 0)).2 h1G
    omega
  · have hG1 : Nat.card G ≤ 1 := by
      change Nat.card (Lv G 0) ≤ 1
      omega
    haveI : Finite G := hc.1
    haveI : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hG1
    haveI : Subsingleton (MulAut G) := ⟨fun a b => MulEquiv.ext fun x => Subsingleton.elim _ _⟩
    exact hc.2.1.false (MulEquiv.ofBijective (1 : MulAut G →* G)
      ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨1, Subsingleton.elim _ _⟩⟩)
theorem pgrp {p : ℕ} (hp : p.Prime) (hc : OnCycle G) (h : IsPGroup p G) :
    ∀ i, IsPGroup p (Lv G i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite G := hc.1
  have hnil : Group.IsNilpotent G := h.isNilpotent
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    haveI := lvFinite hc i
    haveI : Group.IsNilpotent (MulAut (Lv G i)) := NilReduction.levelNil hc hnil (i + 1)
    exact NilReduction.autPrimary ih (noncyclic hc i)
theorem lvFix (hc : OnCycle G) (i : ℕ) : IsEmpty (MulAut (Lv G i) ≃* Lv G i) :=
  (NilReduction.levelCycle hc i).2.1
end Cycle
theorem main (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hc : OnCycle G) (h : IsPGroup p G) :
    False := by
  obtain ⟨n, hn, h1, -⟩ := period hc
  have hfin := lvFinite hc
  have hpg := pgrp hp hc h
  have hnc := noncyclic hc
  have hzc : ∀ i, 0 ≤ i → zExp (Lv G (i + 1)) = zExp (Lv G i) :=
    const_of_anti (f := fun i => zExp (Lv G i)) (by omega)
      (fun i => zExp_congr (h1 i).some)
      (fun i _ => by haveI := hfin i; exact (zexp_step hp (hpg i) (hpg (i + 1)) (hnc i)).1)
  have hnab : ∀ i, ¬ IsMulCommutative (Lv G i) := by
    intro i hab
    haveI := hfin i
    have h2 : zExp (MulAut (Lv G i)) < zExp (Lv G i) :=
      (zexp_step hp (hpg i) (hpg (i + 1)) (hnc i)).2 hab
    have h3 : zExp (MulAut (Lv G i)) = zExp (Lv G i) := hzc i (Nat.zero_le _)
    omega
  have hrk : ∀ i, 0 ≤ i → eaRank p (Lv G (i + 1)) = eaRank p (Lv G i) :=
    const_of_mono (f := fun i => eaRank p (Lv G i)) (by omega)
      (fun i => eaRank_congr (h1 i).some)
      (fun i _ => by haveI := hfin i; exact rank_mono hp (hpg i) (hpg (i + 1)) (hnab i))
  have hE : ∀ i, Edge p (Lv G i) := fun i =>
    ⟨hpg i, hpg (i + 1), hnab i, hrk i (Nat.zero_le _)⟩
  have hS : ∀ i, SLeFrat p (Lv G i) := fun i => by haveI := hfin i; exact sle_frat hp (hE i)
  have hqm : ∀ i, qInv p (Lv G (i + 1)) ≤ qInv p (Lv G i) - 1 := fun i => by
    haveI := hfin i; exact q_mono hp (hE i) (hS i)
  have hqc : ∀ i, 0 ≤ i → qInv p (Lv G (i + 1)) = qInv p (Lv G i) :=
    const_of_anti (f := fun i => qInv p (Lv G i)) (by omega)
      (fun i => qInv_congr (h1 i).some)
      (fun i _ => (hqm i).trans (Nat.sub_le _ _))
  have hNM : ∀ i, ∃ M : Subgroup (Lv G i), IsNormalMax p M := by
    intro i
    haveI := hfin i
    have a := hqm i
    have b := hqc i (Nat.zero_le _)
    exact normal_max_of_q_zero hp (hpg i) (by omega)
  have bigsF : ∀ j, (∀ k, j ≤ k → BigCent p (Lv G k)) → False := by
    intro j hb
    haveI := hfin j
    haveI := hfin (j + 1)
    have hU : UniqAbove p (Lv G j) :=
      uniq_above hp (hE j) (hE (j + 1)) (hS j) (hS (j + 1)) (hb (j + 1) (by omega))
    have hUA : UniqAbove p (Lv G (j + 1)) :=
      uniq_above hp (hE (j + 1)) (hE (j + 2)) (hS (j + 1)) (hS (j + 2)) (hb (j + 2) (by omega))
    exact big_contra hp (hE j) (hE (j + 1)) (hS j) (hS (j + 1)) (hb j le_rfl) (hb (j + 1) (by omega))
      hU hUA
  obtain ⟨j, hj⟩ : ∃ j, ¬ BigCent p (Lv G j) := by
    by_contra hcon
    push Not at hcon
    exact bigsF 0 fun k _ => hcon k
  have hZj : ZElem p (Lv G j) := by
    by_contra hz
    obtain ⟨M, hM⟩ := hNM j
    exact hj ⟨M, hM, center_nonelem_big hM.1 hz⟩
  have hZ : ∀ k, j ≤ k → ZElem p (Lv G k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hZj
    | succ k _ ih =>
      haveI := hfin k
      exact center_elem_step hp (hpg k) (hpg (k + 1)) (hnc k) ih
  have huniq : ∀ k, j ≤ k → p < Nat.card (center (Lv G k)) → ∀ M : Subgroup (Lv G k),
      IsNormalMax p M → ∀ B : Subgroup (Lv G k), IsNormalMax p B → B = M := by
    intro k hk hr M hM B hB
    haveI := hfin k
    exact normal_max_unique hp (hE k) (hS k) hM hB (Or.inl (by rw [sCard_eq (hZ k hk)]; exact hr))
  have hmono : ∀ k, j ≤ k → Nat.card (Lv G k) ≤ Nat.card (Lv G (k + 1)) := by
    intro k hk
    haveI := hfin k
    by_cases hr : p < Nat.card (center (Lv G k))
    · obtain ⟨M, hM⟩ := hNM k
      have hu := huniq k hk hr M hM
      rcases lt_or_eq_of_le (le_centralizer hM.1) with hlt | heq
      · exact noDrop_bigCentralizer hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
          (hZ (k + 1) (by omega)) hr hM hu hlt
      · exact (noDrop_selfCentralizing hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
          hr hM hu heq.symm).le
    · exact gaschutz_order hp (hpg k) (hnab k) (by omega)
  have hcard : ∀ k, j ≤ k → Nat.card (Lv G (k + 1)) = Nat.card (Lv G k) :=
    const_of_mono (f := fun i => Nat.card (Lv G i)) (by omega)
      (fun i => Nat.card_congr (h1 i).some.toEquiv) hmono
  obtain ⟨k0, hk0, hr0⟩ : ∃ k0, j ≤ k0 ∧ p < Nat.card (center (Lv G k0)) := by
    by_contra hcon
    push Not at hcon
    haveI := hfin j
    have hm := muller_r1 hp (hE j) (hS j) (hcon j le_rfl) (hcard j le_rfl) (lvFix hc j)
    exact absurd hm (not_lt.mpr (hcon (j + 1) (by omega)))
  have hstep : ∀ k, j ≤ k → p < Nat.card (center (Lv G k)) →
      BigCent p (Lv G k) ∧ p < Nat.card (center (Lv G (k + 1))) := by
    intro k hk hr
    haveI := hfin k
    obtain ⟨M, hM⟩ := hNM k
    have hu := huniq k hk hr M hM
    rcases lt_or_eq_of_le (le_centralizer hM.1) with hlt | heq
    · exact ⟨⟨M, hM, hlt⟩, jordan_center hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
        (hZ (k + 1) (by omega)) hr hM hu hlt (hcard k hk)⟩
    · have h3 := noDrop_selfCentralizing hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
        hr hM hu heq.symm
      have h2 : Nat.card (MulAut (Lv G k)) = Nat.card (Lv G k) := hcard k hk
      omega
  have hrall : ∀ k, k0 ≤ k → p < Nat.card (center (Lv G k)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hr0
    | succ k hk ih => exact (hstep k (by omega) ih).2
  exact bigsF k0 fun k hk => (hstep k (by omega) (hrall k hk)).1
end PG
theorem pgroup_cycle_false (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hG : OnCycle G)
    (h : IsPGroup p G) : False :=
  PG.main p G hp hG h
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
theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G :=
  fun h => pgroup_cycle_false 2 G Nat.prime_two hG h
theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (_hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G :=
  fun h => pgroup_cycle_false p G hp hG h
theorem L_twist (G K N : Type) [Group G] [Group K] [Group N] (hG : OnCycle G) (hd : DirectShape G K N)
    (heven : Even (Nat.card (Abelianization K))) : False := by
  obtain ⟨p, H, _, hp, hp2, hH, hP⟩ := twist_to_odd G K N hG hd heven
  exact L_odd p H hp hp2 hH hP
theorem L_nondirect (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False :=
  nondirect_false G hG hnil hnd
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
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27861.main) :=
  MO27861Skel.disproof


open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let raw : List (String × String) := [("MO27861Skel.NilReduction.Level", "MO27861Skel.PG.NilReduction.Level"), ("MO27861Skel.NdA.Level", "MO27861Skel.PG.NilReduction.Level"), ("MO27861Skel.NilReduction.levelCongr", "MO27861Skel.PG.NilReduction.levelCongr"), ("MO27861Skel.NdA.levelCongr", "MO27861Skel.PG.NilReduction.levelCongr"), ("MO27861Skel.NilReduction.levelAdd", "MO27861Skel.PG.NilReduction.levelAdd"), ("MO27861Skel.NdA.levelAdd", "MO27861Skel.PG.NilReduction.levelAdd"), ("MO27861Skel.NilReduction.levelShift", "MO27861Skel.PG.NilReduction.levelShift"), ("MO27861Skel.NdA.levelShift", "MO27861Skel.PG.NilReduction.levelShift"), ("MO27861Skel.NilReduction.autCycle", "MO27861Skel.PG.NilReduction.autCycle"), ("MO27861Skel.Direct.PrimeReduction.autCycle", "MO27861Skel.PG.NilReduction.autCycle"), ("MO27861Skel.NdA.autCycle", "MO27861Skel.PG.NilReduction.autCycle"), ("MO27861Skel.NilReduction.levelCycle", "MO27861Skel.PG.NilReduction.levelCycle"), ("MO27861Skel.Direct.PrimeReduction.levelCycle", "MO27861Skel.PG.NilReduction.levelCycle"), ("MO27861Skel.NdA.levelCycle", "MO27861Skel.PG.NilReduction.levelCycle"), ("MO27861Skel.NilReduction.nilBack", "MO27861Skel.PG.NilReduction.nilBack"), ("MO27861Skel.Direct.PrimeReduction.nilBack", "MO27861Skel.PG.NilReduction.nilBack"), ("MO27861Skel.NilReduction.nilBackMany", "MO27861Skel.PG.NilReduction.nilBackMany"), ("MO27861Skel.Direct.PrimeReduction.nilBackMany", "MO27861Skel.PG.NilReduction.nilBackMany"), ("MO27861Skel.NilReduction.levelNil", "MO27861Skel.PG.NilReduction.levelNil"), ("MO27861Skel.Direct.PrimeReduction.levelNil", "MO27861Skel.PG.NilReduction.levelNil"), ("MO27861Skel.PG.ZExpStep.primeQuotient", "MO27861Skel.PG.NilReduction.primeQuotient"), ("MO27861Skel.NilReduction.primeQuotient", "MO27861Skel.PG.NilReduction.primeQuotient"), ("MO27861Skel.Direct.PrimeReduction.primeQuotient", "MO27861Skel.PG.NilReduction.primeQuotient"), ("MO27861Skel.NdA.primeQuotient", "MO27861Skel.PG.NilReduction.primeQuotient"), ("MO27861Skel.NilReduction.pCommute", "MO27861Skel.PG.NilReduction.pCommute"), ("MO27861Skel.Direct.PrimeReduction.pCommute", "MO27861Skel.PG.NilReduction.pCommute"), ("MO27861Skel.PG.ZExpStep.autPow", "MO27861Skel.PG.NilReduction.autPow"), ("MO27861Skel.NilReduction.autPow", "MO27861Skel.PG.NilReduction.autPow"), ("MO27861Skel.Direct.PrimeReduction.autPow", "MO27861Skel.PG.NilReduction.autPow"), ("MO27861Skel.PG.ZExpStep.shear", "MO27861Skel.PG.NilReduction.shear"), ("MO27861Skel.NilReduction.shear", "MO27861Skel.PG.NilReduction.shear"), ("MO27861Skel.Direct.PrimeReduction.shear", "MO27861Skel.PG.NilReduction.shear"), ("MO27861Skel.NilReduction.fixedShift", "MO27861Skel.PG.NilReduction.fixedShift"), ("MO27861Skel.Direct.PrimeReduction.fixedShift", "MO27861Skel.PG.NilReduction.fixedShift"), ("MO27861Skel.NilReduction.displacementCentral", "MO27861Skel.PG.NilReduction.displacementCentral"), ("MO27861Skel.Direct.PrimeReduction.displacementCentral", "MO27861Skel.PG.NilReduction.displacementCentral"), ("MO27861Skel.NilReduction.noMove", "MO27861Skel.PG.NilReduction.noMove"), ("MO27861Skel.Direct.PrimeReduction.noMove", "MO27861Skel.PG.NilReduction.noMove"), ("MO27861Skel.NilReduction.oddCommutative", "MO27861Skel.PG.NilReduction.oddCommutative"), ("MO27861Skel.NilReduction.oddNoncyclic", "MO27861Skel.PG.NilReduction.oddNoncyclic"), ("MO27861Skel.Direct.PrimeReduction.oddNoncyclic", "MO27861Skel.PG.NilReduction.oddNoncyclic"), ("MO27861Skel.NilReduction.autPrimary", "MO27861Skel.PG.NilReduction.autPrimary"), ("MO27861Skel.Direct.PrimeReduction.autPrimary", "MO27861Skel.PG.NilReduction.autPrimary"), ("MO27861Skel.NilReduction.autNoncyclic", "MO27861Skel.PG.NilReduction.autNoncyclic"), ("MO27861Skel.Direct.PrimeReduction.autNoncyclic", "MO27861Skel.PG.NilReduction.autNoncyclic"), ("MO27861Skel.PG.BG.primeQuotient", "MO27861Skel.PG.CenterElem.primeQuotient"), ("MO27861Skel.PG.StrictLift.primeQuotient", "MO27861Skel.PG.CenterElem.primeQuotient"), ("MO27861Skel.PG.SC31.BG.primeQuotient", "MO27861Skel.PG.CenterElem.primeQuotient"), ("MO27861Skel.PG.MullerR1.gzSecond", "MO27861Skel.PG.gzSecond"), ("MO27861Skel.PG.MullerR1.gz_cpow", "MO27861Skel.PG.gz_cpow"), ("MO27861Skel.PG.MullerR1.gz_fix", "MO27861Skel.PG.gz_fix"), ("MO27861Skel.PG.MullerR1.gzSecond.mul", "MO27861Skel.PG.gzSecond.mul"), ("MO27861Skel.PG.MullerR1.gzSecond.one", "MO27861Skel.PG.gzSecond.one"), ("MO27861Skel.PG.MullerR1.gzSecond.pow", "MO27861Skel.PG.gzSecond.pow"), ("MO27861Skel.PG.MullerR1.gz_enlarge", "MO27861Skel.PG.gz_enlarge"), ("MO27861Skel.PG.MullerR1.gz_central_hit", "MO27861Skel.PG.gz_central_hit"), ("MO27861Skel.PG.MullerR1.gz_maximal", "MO27861Skel.PG.gz_maximal"), ("MO27861Skel.PG.MullerR1.gzGood", "MO27861Skel.PG.gzGood"), ("MO27861Skel.PG.MullerR1.GzStep.extend", "MO27861Skel.PG.GzStep.extend"), ("MO27861Skel.PG.MullerR1.gz_step", "MO27861Skel.PG.gz_step"), ("MO27861Skel.PG.MullerR1.GzStep.back", "MO27861Skel.PG.GzStep.back"), ("MO27861Skel.PG.MullerR1.gz_swap_count", "MO27861Skel.PG.gz_swap_count"), ("MO27861Skel.PG.MullerR1.gz_displace", "MO27861Skel.PG.gz_displace"), ("MO27861Skel.PG.MullerR1.gz_cross", "MO27861Skel.PG.gz_cross"), ("MO27861Skel.PG.MullerR1.gz_norm", "MO27861Skel.PG.gz_norm"), ("MO27861Skel.PG.MullerR1.gz_lift", "MO27861Skel.PG.gz_lift"), ("MO27861Skel.PG.MullerR1.gzDer", "MO27861Skel.PG.gzDer"), ("MO27861Skel.PG.MullerR1.gzB", "MO27861Skel.PG.gzB"), ("MO27861Skel.PG.MullerR1.gzB_normal", "MO27861Skel.PG.gzB_normal"), ("MO27861Skel.PG.MullerR1.gzTurn", "MO27861Skel.PG.gzTurn"), ("MO27861Skel.PG.MullerR1.gzTurn_pres", "MO27861Skel.PG.gzTurn_pres"), ("MO27861Skel.PG.MullerR1.gz_fixed", "MO27861Skel.PG.gz_fixed"), ("MO27861Skel.PG.MullerR1.gz_down", "MO27861Skel.PG.gz_down"), ("MO27861Skel.PG.MullerR1.gz_descent", "MO27861Skel.PG.gz_descent"), ("MO27861Skel.PG.MullerR1.gz_compare", "MO27861Skel.PG.gz_compare"), ("MO27861Skel.PG.MullerR1.gz_complement", "MO27861Skel.PG.gz_complement"), ("MO27861Skel.PG.MullerR1.gz_cyclic", "MO27861Skel.PG.gz_cyclic"), ("MO27861Skel.PG.Jordan.mr_coatom_hom", "MO27861Skel.PG.MullerR1.mr_coatom_hom"), ("MO27861Skel.PG.Jordan.mr_center_map", "MO27861Skel.PG.MullerR1.mr_center_map"), ("MO27861Skel.PG.Unique30.inn", "MO27861Skel.PG.BG.inn"), ("MO27861Skel.PG.SC31.BG.inn", "MO27861Skel.PG.BG.inn"), ("MO27861Skel.PG.Unique30.displacement_mul", "MO27861Skel.PG.BG.displacement_mul"), ("MO27861Skel.PG.SC31.BG.displacement_mul", "MO27861Skel.PG.BG.displacement_mul"), ("MO27861Skel.PG.Unique30.shiftGroup", "MO27861Skel.PG.BG.shiftGroup"), ("MO27861Skel.PG.SC31.BG.shiftGroup", "MO27861Skel.PG.BG.shiftGroup"), ("MO27861Skel.PG.Unique30.shift_properties", "MO27861Skel.PG.BG.shift_properties"), ("MO27861Skel.PG.SC31.BG.shift_properties", "MO27861Skel.PG.BG.shift_properties"), ("MO27861Skel.PG.SC31.BG.shift_normal", "MO27861Skel.PG.BG.shift_normal"), ("MO27861Skel.PG.SC31.BG.socle_elem", "MO27861Skel.PG.BG.socle_elem"), ("MO27861Skel.PG.SC31.BG.socle_char", "MO27861Skel.PG.BG.socle_char"), ("MO27861Skel.PG.SC31.BG.Cp", "MO27861Skel.PG.BG.Cp"), ("MO27861Skel.NdA.Cp", "MO27861Skel.PG.BG.Cp"), ("MO27861Skel.PG.SC31.BG.invariant_section", "MO27861Skel.PG.BG.invariant_section"), ("MO27861Skel.PG.SC31.BG.normal_generation", "MO27861Skel.PG.BG.normal_generation"), ("MO27861Skel.PG.SC31.BG.layers_exist", "MO27861Skel.PG.BG.layers_exist"), ("MO27861Skel.PG.Unique30.size_le", "MO27861Skel.PG.BG.size_le"), ("MO27861Skel.PG.SC31.BG.size_le", "MO27861Skel.PG.BG.size_le"), ("MO27861Skel.PG.SC31.BG.auto_max", "MO27861Skel.PG.BG.auto_max"), ("MO27861Skel.PG.Unique30.card_index", "MO27861Skel.PG.BG.card_index"), ("MO27861Skel.PG.SC31.BG.card_index", "MO27861Skel.PG.BG.card_index"), ("MO27861Skel.PG.Unique30.card_inf_index", "MO27861Skel.PG.BG.card_inf_index"), ("MO27861Skel.PG.SC31.BG.card_inf_index", "MO27861Skel.PG.BG.card_inf_index"), ("MO27861Skel.PG.Unique30.card_join", "MO27861Skel.PG.BG.card_join"), ("MO27861Skel.PG.SC31.BG.card_join", "MO27861Skel.PG.BG.card_join"), ("MO27861Skel.PG.Unique30.ea_join", "MO27861Skel.PG.BG.ea_join"), ("MO27861Skel.PG.SC31.BG.ea_join", "MO27861Skel.PG.BG.ea_join"), ("MO27861Skel.PG.Unique30.adjoin_elem", "MO27861Skel.PG.BG.adjoin_elem"), ("MO27861Skel.PG.SC31.BG.adjoin_elem", "MO27861Skel.PG.BG.adjoin_elem"), ("MO27861Skel.PG.Unique30.max_contains", "MO27861Skel.PG.BG.max_contains"), ("MO27861Skel.PG.SC31.BG.max_contains", "MO27861Skel.PG.BG.max_contains"), ("MO27861Skel.PG.SC31.BG.layer_le", "MO27861Skel.PG.BG.layer_le"), ("MO27861Skel.PG.SC31.BG.pow_index", "MO27861Skel.PG.BG.pow_index"), ("MO27861Skel.PG.SC31.BG.prime_step", "MO27861Skel.PG.BG.prime_step"), ("MO27861Skel.PG.Unique30.central_line", "MO27861Skel.PG.BG.central_line"), ("MO27861Skel.PG.SC31.BG.central_line", "MO27861Skel.PG.BG.central_line"), ("MO27861Skel.PG.RankLift.ScalarClass", "MO27861Skel.PG.BG.ScalarClass"), ("MO27861Skel.PG.Unique30.ScalarClass", "MO27861Skel.PG.BG.ScalarClass"), ("MO27861Skel.PG.StrictLift.ScalarClass", "MO27861Skel.PG.BG.ScalarClass"), ("MO27861Skel.PG.SC31.BG.ScalarClass", "MO27861Skel.PG.BG.ScalarClass"), ("MO27861Skel.PG.Unique30.Fibre", "MO27861Skel.PG.BG.Fibre"), ("MO27861Skel.PG.SC31.BG.Fibre", "MO27861Skel.PG.BG.Fibre"), ("MO27861Skel.PG.RankLift.Col", "MO27861Skel.PG.BG.Col"), ("MO27861Skel.PG.Unique30.Col", "MO27861Skel.PG.BG.Col"), ("MO27861Skel.PG.StrictLift.Col", "MO27861Skel.PG.BG.Col"), ("MO27861Skel.PG.SC31.BG.Col", "MO27861Skel.PG.BG.Col"), ("MO27861Skel.PG.RankLift.Coeff", "MO27861Skel.PG.BG.Coeff"), ("MO27861Skel.PG.Unique30.Coeff", "MO27861Skel.PG.BG.Coeff"), ("MO27861Skel.PG.StrictLift.Coeff", "MO27861Skel.PG.BG.Coeff"), ("MO27861Skel.PG.SC31.BG.Coeff", "MO27861Skel.PG.BG.Coeff"), ("MO27861Skel.PG.RankLift.conv", "MO27861Skel.PG.BG.conv"), ("MO27861Skel.PG.Unique30.conv", "MO27861Skel.PG.BG.conv"), ("MO27861Skel.PG.StrictLift.conv", "MO27861Skel.PG.BG.conv"), ("MO27861Skel.PG.SC31.BG.conv", "MO27861Skel.PG.BG.conv"), ("MO27861Skel.PG.RankLift.obstruction", "MO27861Skel.PG.BG.obstruction"), ("MO27861Skel.PG.Unique30.obstruction", "MO27861Skel.PG.BG.obstruction"), ("MO27861Skel.PG.StrictLift.obstruction", "MO27861Skel.PG.BG.obstruction"), ("MO27861Skel.PG.SC31.BG.obstruction", "MO27861Skel.PG.BG.obstruction"), ("MO27861Skel.PG.RankLift.obsRank", "MO27861Skel.PG.BG.obsRank"), ("MO27861Skel.PG.Unique30.obsRank", "MO27861Skel.PG.BG.obsRank"), ("MO27861Skel.PG.StrictLift.obsRank", "MO27861Skel.PG.BG.obsRank"), ("MO27861Skel.PG.SC31.BG.obsRank", "MO27861Skel.PG.BG.obsRank"), ("MO27861Skel.PG.RankLift.orbit_detection", "MO27861Skel.PG.BG.orbit_detection"), ("MO27861Skel.PG.Unique30.orbit_detection", "MO27861Skel.PG.BG.orbit_detection"), ("MO27861Skel.PG.SC31.BG.orbit_detection", "MO27861Skel.PG.BG.orbit_detection"), ("MO27861Skel.PG.RankLift.orbit_embedding", "MO27861Skel.PG.BG.orbit_embedding"), ("MO27861Skel.PG.Unique30.orbit_embedding", "MO27861Skel.PG.BG.orbit_embedding"), ("MO27861Skel.PG.SC31.BG.orbit_embedding", "MO27861Skel.PG.BG.orbit_embedding"), ("MO27861Skel.PG.RankLift.translate", "MO27861Skel.PG.BG.translate"), ("MO27861Skel.PG.Unique30.translate", "MO27861Skel.PG.BG.translate"), ("MO27861Skel.PG.SC31.BG.translate", "MO27861Skel.PG.BG.translate"), ("MO27861Skel.PG.RankLift.orbit_cokernel", "MO27861Skel.PG.BG.orbit_cokernel"), ("MO27861Skel.PG.Unique30.orbit_cokernel", "MO27861Skel.PG.BG.orbit_cokernel"), ("MO27861Skel.PG.SC31.BG.orbit_cokernel", "MO27861Skel.PG.BG.orbit_cokernel"), ("MO27861Skel.PG.RankLift.as_coeff", "MO27861Skel.PG.BG.as_coeff"), ("MO27861Skel.PG.Unique30.as_coeff", "MO27861Skel.PG.BG.as_coeff"), ("MO27861Skel.PG.SC31.BG.as_coeff", "MO27861Skel.PG.BG.as_coeff"), ("MO27861Skel.PG.SC31.BG.additive_resolution", "MO27861Skel.PG.BG.additive_resolution"), ("MO27861Skel.PG.RankLift.regular_resolution", "MO27861Skel.PG.BG.regular_resolution"), ("MO27861Skel.PG.SC31.BG.regular_resolution", "MO27861Skel.PG.BG.regular_resolution"), ("MO27861Skel.PG.RankLift.Resolution.vanish", "MO27861Skel.PG.BG.Resolution.vanish"), ("MO27861Skel.PG.Unique30.Resolution.vanish", "MO27861Skel.PG.BG.Resolution.vanish"), ("MO27861Skel.PG.StrictLift.Resolution.vanish", "MO27861Skel.PG.BG.Resolution.vanish"), ("MO27861Skel.PG.SC31.BG.Resolution.vanish", "MO27861Skel.PG.BG.Resolution.vanish"), ("MO27861Skel.PG.RankLift.Resolution.power", "MO27861Skel.PG.BG.Resolution.power"), ("MO27861Skel.PG.Unique30.Resolution.power", "MO27861Skel.PG.BG.Resolution.power"), ("MO27861Skel.PG.StrictLift.Resolution.power", "MO27861Skel.PG.BG.Resolution.power"), ("MO27861Skel.PG.SC31.BG.Resolution.power", "MO27861Skel.PG.BG.Resolution.power"), ("MO27861Skel.PG.RankLift.potential", "MO27861Skel.PG.BG.potential"), ("MO27861Skel.PG.Unique30.potential", "MO27861Skel.PG.BG.potential"), ("MO27861Skel.PG.StrictLift.potential", "MO27861Skel.PG.BG.potential"), ("MO27861Skel.PG.SC31.BG.potential", "MO27861Skel.PG.BG.potential"), ("MO27861Skel.PG.RankLift.potential_diff", "MO27861Skel.PG.BG.potential_diff"), ("MO27861Skel.PG.Unique30.potential_diff", "MO27861Skel.PG.BG.potential_diff"), ("MO27861Skel.PG.StrictLift.potential_diff", "MO27861Skel.PG.BG.potential_diff"), ("MO27861Skel.PG.SC31.BG.potential_diff", "MO27861Skel.PG.BG.potential_diff"), ("MO27861Skel.PG.Unique30.twist", "MO27861Skel.PG.BG.twist"), ("MO27861Skel.PG.SC31.BG.twist", "MO27861Skel.PG.BG.twist"), ("MO27861Skel.PG.Unique30.defect", "MO27861Skel.PG.BG.defect"), ("MO27861Skel.PG.SC31.BG.defect", "MO27861Skel.PG.BG.defect"), ("MO27861Skel.PG.Unique30.derivative", "MO27861Skel.PG.BG.derivative"), ("MO27861Skel.PG.SC31.BG.derivative", "MO27861Skel.PG.BG.derivative"), ("MO27861Skel.PG.Unique30.defect_const", "MO27861Skel.PG.BG.defect_const"), ("MO27861Skel.PG.SC31.BG.defect_const", "MO27861Skel.PG.BG.defect_const"), ("MO27861Skel.PG.Unique30.potential_const", "MO27861Skel.PG.BG.potential_const"), ("MO27861Skel.PG.SC31.BG.potential_const", "MO27861Skel.PG.BG.potential_const"), ("MO27861Skel.PG.Unique30.clinear", "MO27861Skel.PG.BG.clinear"), ("MO27861Skel.PG.SC31.BG.clinear", "MO27861Skel.PG.BG.clinear"), ("MO27861Skel.PG.Unique30.defect_injective", "MO27861Skel.PG.BG.defect_injective"), ("MO27861Skel.PG.SC31.BG.defect_injective", "MO27861Skel.PG.BG.defect_injective"), ("MO27861Skel.PG.SC31.BG.derivative_bound", "MO27861Skel.PG.BG.derivative_bound"), ("MO27861Skel.PG.Unique30.affine_lift", "MO27861Skel.PG.BG.affine_lift"), ("MO27861Skel.PG.SC31.BG.affine_lift", "MO27861Skel.PG.BG.affine_lift"), ("MO27861Skel.PG.Unique30.solution_of_lift", "MO27861Skel.PG.BG.solution_of_lift"), ("MO27861Skel.PG.SC31.BG.solution_of_lift", "MO27861Skel.PG.BG.solution_of_lift"), ("MO27861Skel.PG.Unique30.lift_count", "MO27861Skel.PG.BG.lift_count"), ("MO27861Skel.PG.SC31.BG.lift_count", "MO27861Skel.PG.BG.lift_count"), ("MO27861Skel.PG.Unique30.fibre_lower", "MO27861Skel.PG.BG.fibre_lower"), ("MO27861Skel.PG.SC31.BG.fibre_lower", "MO27861Skel.PG.BG.fibre_lower"), ("MO27861Skel.PG.SC31.BG.affine_count", "MO27861Skel.PG.BG.affine_count"), ("MO27861Skel.PG.RankLift.scalar_add", "MO27861Skel.PG.BG.scalar_add"), ("MO27861Skel.PG.Unique30.scalar_add", "MO27861Skel.PG.BG.scalar_add"), ("MO27861Skel.PG.StrictLift.scalar_add", "MO27861Skel.PG.BG.scalar_add"), ("MO27861Skel.PG.SC31.BG.scalar_add", "MO27861Skel.PG.BG.scalar_add"), ("MO27861Skel.PG.Unique30.coordinates", "MO27861Skel.PG.BG.coordinates"), ("MO27861Skel.PG.SC31.BG.coordinates", "MO27861Skel.PG.BG.coordinates"), ("MO27861Skel.PG.Unique30.shift_of_cocycle", "MO27861Skel.PG.BG.shift_of_cocycle"), ("MO27861Skel.PG.SC31.BG.shift_of_cocycle", "MO27861Skel.PG.BG.shift_of_cocycle"), ("MO27861Skel.PG.SC31.BG.fibre_bound", "MO27861Skel.PG.BG.fibre_bound"), ("MO27861Skel.PG.Above30.Cyc.retractEA", "MO27861Skel.PG.BG.retractEA"), ("MO27861Skel.PG.SC31.BG.retractEA", "MO27861Skel.PG.BG.retractEA"), ("MO27861Skel.PG.Line31.Cyc.retractEA", "MO27861Skel.PG.BG.retractEA"), ("MO27861Skel.PG.Jordan.Cyc.retractEA", "MO27861Skel.PG.BG.retractEA"), ("MO27861Skel.PG.SC31.BG.shift_saturation", "MO27861Skel.PG.BG.shift_saturation"), ("MO27861Skel.PG.SC31.BG.contracted", "MO27861Skel.PG.BG.contracted"), ("MO27861Skel.PG.SC31.BG.induced_cocycle", "MO27861Skel.PG.BG.induced_cocycle"), ("MO27861Skel.PG.SC31.BG.restricted_scalar", "MO27861Skel.PG.BG.restricted_scalar"), ("MO27861Skel.PG.SC31.BG.strict_shift", "MO27861Skel.PG.BG.strict_shift"), ("MO27861Skel.PG.SC31.BG.plane_obstruction", "MO27861Skel.PG.BG.plane_obstruction"), ("MO27861Skel.PG.SC31.BG.separating_plane", "MO27861Skel.PG.BG.separating_plane"), ("MO27861Skel.PG.SC31.BG.layer_comm", "MO27861Skel.PG.BG.layer_comm"), ("MO27861Skel.PG.SC31.BG.layer_cent", "MO27861Skel.PG.BG.layer_cent"), ("MO27861Skel.PG.SC31.BG.single_obstruction", "MO27861Skel.PG.BG.single_obstruction"), ("MO27861Skel.PG.SC31.BG.saturated_obstruction", "MO27861Skel.PG.BG.saturated_obstruction"), ("MO27861Skel.PG.SC31.BG.lifted_obstruction", "MO27861Skel.PG.BG.lifted_obstruction"), ("MO27861Skel.PG.SC31.BG.choose_character", "MO27861Skel.PG.BG.choose_character"), ("MO27861Skel.PG.Unique30.conj_kernel", "MO27861Skel.PG.BG.conj_kernel"), ("MO27861Skel.PG.SC31.BG.conj_kernel", "MO27861Skel.PG.BG.conj_kernel"), ("MO27861Skel.PG.Unique30.conj_comm", "MO27861Skel.PG.BG.conj_comm"), ("MO27861Skel.PG.SC31.BG.conj_comm", "MO27861Skel.PG.BG.conj_comm"), ("MO27861Skel.PG.Unique30.shifts_comm", "MO27861Skel.PG.BG.shifts_comm"), ("MO27861Skel.PG.SC31.BG.shifts_comm", "MO27861Skel.PG.BG.shifts_comm"), ("MO27861Skel.PG.Unique30.s_gt_one", "MO27861Skel.PG.BG.s_gt_one"), ("MO27861Skel.PG.SC31.BG.s_gt_one", "MO27861Skel.PG.BG.s_gt_one"), ("MO27861Skel.PG.SC31.BG.twoChars", "MO27861Skel.PG.BG.twoChars"), ("MO27861Skel.PG.SC31.BG.not_central", "MO27861Skel.PG.BG.not_central"), ("MO27861Skel.PG.SC31.BG.invariant_hyperplane", "MO27861Skel.PG.BG.invariant_hyperplane"), ("MO27861Skel.PG.Unique30.inn_ea", "MO27861Skel.PG.BG.inn_ea"), ("MO27861Skel.PG.SC31.BG.inn_ea", "MO27861Skel.PG.BG.inn_ea"), ("MO27861Skel.PG.Unique30.shift_product", "MO27861Skel.PG.BG.shift_product"), ("MO27861Skel.PG.SC31.BG.shift_product", "MO27861Skel.PG.BG.shift_product"), ("MO27861Skel.PG.Unique30.idx_pos", "MO27861Skel.PG.BG.idx_pos"), ("MO27861Skel.PG.SC31.BG.idx_pos", "MO27861Skel.PG.BG.idx_pos"), ("MO27861Skel.PG.Unique30.shift_compare", "MO27861Skel.PG.BG.shift_compare"), ("MO27861Skel.PG.SC31.BG.shift_compare", "MO27861Skel.PG.BG.shift_compare"), ("MO27861Skel.PG.SC31.BG.log_index_add", "MO27861Skel.PG.BG.log_index_add"), ("MO27861Skel.PG.SC31.BG.evaluation_bound", "MO27861Skel.PG.BG.evaluation_bound"), ("MO27861Skel.PG.SC31.BG.restrictions", "MO27861Skel.PG.BG.restrictions"), ("MO27861Skel.PG.SC31.BG.restriction_bound", "MO27861Skel.PG.BG.restriction_bound"), ("MO27861Skel.PG.SC31.BG.shift_count", "MO27861Skel.PG.BG.shift_count"), ("MO27861Skel.PG.SC31.BG.realize", "MO27861Skel.PG.BG.realize"), ("MO27861Skel.PG.StrictLift.rankSet_bddAbove", "MO27861Skel.PG.RankLift.rankSet_bddAbove"), ("MO27861Skel.PG.StrictLift.maximum_exists", "MO27861Skel.PG.RankLift.maximum_exists"), ("MO27861Skel.PG.StrictLift.card_bound", "MO27861Skel.PG.RankLift.card_bound"), ("MO27861Skel.PG.StrictLift.elem_map", "MO27861Skel.PG.RankLift.elem_map"), ("MO27861Skel.PG.StrictLift.shifts", "MO27861Skel.PG.RankLift.shifts"), ("MO27861Skel.PG.StrictLift.shifts_elem", "MO27861Skel.PG.RankLift.shifts_elem"), ("MO27861Skel.PG.StrictLift.FixesCharacters", "MO27861Skel.PG.RankLift.FixesCharacters"), ("MO27861Skel.PG.StrictLift.elem_range", "MO27861Skel.PG.RankLift.elem_range"), ("MO27861Skel.PG.StrictLift.inner_product", "MO27861Skel.PG.RankLift.inner_product"), ("MO27861Skel.PG.StrictLift.span_of_prime_index", "MO27861Skel.PG.RankLift.span_of_prime_index"), ("MO27861Skel.PG.StrictLift.centralizer_bound", "MO27861Skel.PG.RankLift.centralizer_bound"), ("MO27861Skel.PG.StrictLift.central_part_normal", "MO27861Skel.PG.RankLift.central_part_normal"), ("MO27861Skel.PG.StrictLift.Useful", "MO27861Skel.PG.RankLift.Useful"), ("MO27861Skel.PG.StrictLift.layer_exists", "MO27861Skel.PG.RankLift.layer_exists"), ("MO27861Skel.PG.StrictLift.Enhanced", "MO27861Skel.PG.RankLift.Enhanced"), ("MO27861Skel.PG.StrictLift.Solutions", "MO27861Skel.PG.RankLift.Solutions"), ("MO27861Skel.PG.StrictLift.cocycle_shift", "MO27861Skel.PG.RankLift.cocycle_shift"), ("MO27861Skel.PG.StrictLift.solutions_bound", "MO27861Skel.PG.RankLift.solutions_bound"), ("MO27861Skel.PG.StrictLift.Boundary", "MO27861Skel.PG.RankLift.Boundary"), ("MO27861Skel.PG.StrictLift.conv_equation", "MO27861Skel.PG.RankLift.conv_equation"), ("MO27861Skel.PG.StrictLift.enhanced_witness", "MO27861Skel.PG.RankLift.enhanced_witness"), ("MO27861Skel.PG.StrictLift.lift_potential", "MO27861Skel.PG.RankLift.lift_potential"), ("MO27861Skel.PG.StrictLift.solution_of_lift", "MO27861Skel.PG.RankLift.solution_of_lift"), ("MO27861Skel.PG.StrictLift.lift_count", "MO27861Skel.PG.RankLift.lift_count"), ("MO27861Skel.PG.StrictLift.rank_mono_strong", "MO27861Skel.PG.RankLift.rank_mono_strong"), ("MO27861Skel.PG.BigContra.fixes", "MO27861Skel.PG.Above30.fixes"), ("MO27861Skel.PG.Line31.fixes", "MO27861Skel.PG.Above30.fixes"), ("MO27861Skel.PG.Jordan.fixes", "MO27861Skel.PG.Above30.fixes"), ("MO27861Skel.PG.BigContra.onCosets", "MO27861Skel.PG.Above30.onCosets"), ("MO27861Skel.PG.Line31.onCosets", "MO27861Skel.PG.Above30.onCosets"), ("MO27861Skel.PG.Jordan.onCosets", "MO27861Skel.PG.Above30.onCosets"), ("MO27861Skel.PG.BigContra.shifts", "MO27861Skel.PG.Above30.shifts"), ("MO27861Skel.PG.Jordan.shifts", "MO27861Skel.PG.Above30.shifts"), ("MO27861Skel.PG.Line31.NormOnto", "MO27861Skel.PG.Above30.NormOnto"), ("MO27861Skel.PG.Jordan.NormOnto", "MO27861Skel.PG.Above30.NormOnto"), ("MO27861Skel.PG.Line31.Cyc.fixed", "MO27861Skel.PG.Above30.Cyc.fixed"), ("MO27861Skel.PG.Jordan.Cyc.fixed", "MO27861Skel.PG.Above30.Cyc.fixed"), ("MO27861Skel.PG.Line31.Cyc.embed", "MO27861Skel.PG.Above30.Cyc.embed"), ("MO27861Skel.PG.Jordan.Cyc.embed", "MO27861Skel.PG.Above30.Cyc.embed"), ("MO27861Skel.PG.Line31.Cyc.cochains", "MO27861Skel.PG.Above30.Cyc.cochains"), ("MO27861Skel.PG.Jordan.Cyc.cochains", "MO27861Skel.PG.Above30.Cyc.cochains"), ("MO27861Skel.PG.Line31.Cyc.act", "MO27861Skel.PG.Above30.Cyc.act"), ("MO27861Skel.PG.Jordan.Cyc.act", "MO27861Skel.PG.Above30.Cyc.act"), ("MO27861Skel.PG.Line31.Cyc.act_mul", "MO27861Skel.PG.Above30.Cyc.act_mul"), ("MO27861Skel.PG.Jordan.Cyc.act_mul", "MO27861Skel.PG.Above30.Cyc.act_mul"), ("MO27861Skel.PG.Line31.Cyc.act_one", "MO27861Skel.PG.Above30.Cyc.act_one"), ("MO27861Skel.PG.Jordan.Cyc.act_one", "MO27861Skel.PG.Above30.Cyc.act_one"), ("MO27861Skel.PG.Line31.Cyc.action", "MO27861Skel.PG.Above30.Cyc.action"), ("MO27861Skel.PG.Jordan.Cyc.action", "MO27861Skel.PG.Above30.Cyc.action"), ("MO27861Skel.PG.Line31.Cyc.action_eval", "MO27861Skel.PG.Above30.Cyc.action_eval"), ("MO27861Skel.PG.Jordan.Cyc.action_eval", "MO27861Skel.PG.Above30.Cyc.action_eval"), ("MO27861Skel.PG.Line31.Cyc.action_kill", "MO27861Skel.PG.Above30.Cyc.action_kill"), ("MO27861Skel.PG.Jordan.Cyc.action_kill", "MO27861Skel.PG.Above30.Cyc.action_kill"), ("MO27861Skel.PG.Line31.Cyc.coord", "MO27861Skel.PG.Above30.Cyc.coord"), ("MO27861Skel.PG.Jordan.Cyc.coord", "MO27861Skel.PG.Above30.Cyc.coord"), ("MO27861Skel.PG.Line31.Cyc.lift_fixed", "MO27861Skel.PG.Above30.Cyc.lift_fixed"), ("MO27861Skel.PG.Jordan.Cyc.lift_fixed", "MO27861Skel.PG.Above30.Cyc.lift_fixed"), ("MO27861Skel.PG.Line31.Cyc.ev", "MO27861Skel.PG.Above30.Cyc.ev"), ("MO27861Skel.PG.Jordan.Cyc.ev", "MO27861Skel.PG.Above30.Cyc.ev"), ("MO27861Skel.PG.Line31.Cyc.card_lower", "MO27861Skel.PG.Above30.Cyc.card_lower"), ("MO27861Skel.PG.Jordan.Cyc.card_lower", "MO27861Skel.PG.Above30.Cyc.card_lower"), ("MO27861Skel.PG.Line31.Cyc.bound", "MO27861Skel.PG.Above30.Cyc.bound"), ("MO27861Skel.PG.Jordan.Cyc.bound", "MO27861Skel.PG.Above30.Cyc.bound"), ("MO27861Skel.PG.Line31.Cyc.norm_functions", "MO27861Skel.PG.Above30.Cyc.norm_functions"), ("MO27861Skel.PG.Jordan.Cyc.norm_functions", "MO27861Skel.PG.Above30.Cyc.norm_functions"), ("MO27861Skel.PG.Line31.Cyc.norm_surj", "MO27861Skel.PG.Above30.Cyc.norm_surj"), ("MO27861Skel.PG.Jordan.Cyc.norm_surj", "MO27861Skel.PG.Above30.Cyc.norm_surj"), ("MO27861Skel.PG.Line31.cocycle_count", "MO27861Skel.PG.Above30.cocycle_count"), ("MO27861Skel.PG.Jordan.cocycle_count", "MO27861Skel.PG.Above30.cocycle_count"), ("MO27861Skel.PG.Line31.central_extension", "MO27861Skel.PG.Above30.central_extension"), ("MO27861Skel.PG.Jordan.central_extension", "MO27861Skel.PG.Above30.central_extension"), ("MO27861Skel.PG.BigContra.rank_bound", "MO27861Skel.PG.Above30.rank_bound"), ("MO27861Skel.PG.Line31.rank_bound", "MO27861Skel.PG.Above30.rank_bound"), ("MO27861Skel.PG.Jordan.rank_bound", "MO27861Skel.PG.Above30.rank_bound"), ("MO27861Skel.PG.BigContra.max_contains", "MO27861Skel.PG.Above30.max_contains"), ("MO27861Skel.PG.Line31.max_contains", "MO27861Skel.PG.Above30.max_contains"), ("MO27861Skel.PG.Jordan.max_contains", "MO27861Skel.PG.Above30.max_contains"), ("MO27861Skel.PG.BigContra.shift_elem", "MO27861Skel.PG.Above30.shift_elem"), ("MO27861Skel.PG.Jordan.shift_elem", "MO27861Skel.PG.Above30.shift_elem"), ("MO27861Skel.PG.BigContra.comap_card", "MO27861Skel.PG.Above30.comap_card"), ("MO27861Skel.PG.Line31.comap_card", "MO27861Skel.PG.Above30.comap_card"), ("MO27861Skel.PG.Jordan.comap_card", "MO27861Skel.PG.Above30.comap_card"), ("MO27861Skel.PG.BigContra.central_line", "MO27861Skel.PG.Above30.central_line"), ("MO27861Skel.PG.Line31.central_line", "MO27861Skel.PG.Above30.central_line"), ("MO27861Skel.PG.Jordan.central_line", "MO27861Skel.PG.Above30.central_line"), ("MO27861Skel.PG.Line31.big_line", "MO27861Skel.PG.Above30.big_line"), ("MO27861Skel.PG.Jordan.big_line", "MO27861Skel.PG.Above30.big_line"), ("MO27861Skel.PG.Jordan.shift_card", "MO27861Skel.PG.Above30.shift_card"), ("MO27861Skel.PG.BigContra.inner_fixes", "MO27861Skel.PG.Above30.inner_fixes"), ("MO27861Skel.PG.Jordan.inner_fixes", "MO27861Skel.PG.Above30.inner_fixes"), ("MO27861Skel.PG.BigContra.inner_shift", "MO27861Skel.PG.Above30.inner_shift"), ("MO27861Skel.PG.Jordan.Line", "MO27861Skel.PG.StrictLift.Line"), ("MO27861Skel.PG.Jordan.character_onto", "MO27861Skel.PG.StrictLift.character_onto"), ("MO27861Skel.PG.Jordan.inner_cosets", "MO27861Skel.PG.BigContra.inner_cosets"), ("MO27861Skel.PG.Jordan.central_of_conj_one", "MO27861Skel.PG.BigContra.central_of_conj_one"), ("MO27861Skel.PG.Jordan.elemAb_map'", "MO27861Skel.PG.SC31.elemAb_map'"), ("MO27861Skel.PG.Jordan.char_of_unique", "MO27861Skel.PG.SC31.char_of_unique"), ("MO27861Skel.PG.Jordan.card_range_mul_ker", "MO27861Skel.PG.SC31.card_range_mul_ker"), ("MO27861Skel.PG.Jordan.index_count", "MO27861Skel.PG.SC31.index_count"), ("MO27861Skel.Direct.PrimeReduction.coordEq", "MO27861Skel.NilReduction.coordEq"), ("MO27861Skel.Direct.PrimeReduction.autPi", "MO27861Skel.NilReduction.autPi"), ("MO27861Skel.Direct.PrimeReduction.Syl", "MO27861Skel.NilReduction.Syl"), ("MO27861Skel.NdA.Syl", "MO27861Skel.NilReduction.Syl"), ("MO27861Skel.Direct.PrimeReduction.Pr", "MO27861Skel.NilReduction.Pr"), ("MO27861Skel.NdA.Pr", "MO27861Skel.NilReduction.Pr"), ("MO27861Skel.Direct.PrimeReduction.sylPi", "MO27861Skel.NilReduction.sylPi"), ("MO27861Skel.NdA.sylPi", "MO27861Skel.NilReduction.sylPi"), ("MO27861Skel.Direct.PrimeReduction.sylAutPi", "MO27861Skel.NilReduction.sylAutPi")]
  let mut cur : List (Name × Name) := raw.map fun (a, b) => (a.toName, b.toName)
  repeat
    let m : NameMap Name := cur.foldl (fun m (d, k) => m.insert d k) {}
    let f : Expr → Expr := fun e => e.replace fun x => match x with
      | .const n us => (m.find? n).map fun k => .const k us
      | _ => none
    let ok := cur.filter fun (d, k) => match env.find? d, env.find? k with
      | some cd, some ck =>
        cd.levelParams == ck.levelParams && f cd.type == f ck.type &&
          (cd.isTheorem || (match cd.value?, ck.value? with
            | some a, some b => f a == f b
            | _, _ => false))
      | _, _ => false
    if ok.length == cur.length then break
    cur := ok
  let mut out : Array String := cur.toArray.map fun (d, k) => s!"P\t{d}\t{k}"
  for (n, _) in env.constants.map₂.toList do
    out := out.push s!"C\t{n}"
  IO.FS.writeFile "C:/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/lean/assembly/_dedup_dump.txt" (String.intercalate "\n" out.toList)
