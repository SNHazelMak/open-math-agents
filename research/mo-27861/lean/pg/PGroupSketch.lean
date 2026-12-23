import Mathlib

/-!
# Sketch skB: no finite `p`-group lies on an automorphism-tower cycle (Lp5b_gen + Lp5b_rev1)

Leaves (all local statements about one finite group `P`, `Aut P`, `Aut (Aut P)`):
L02 aut_noncomm, L03 zexp_step, L04 rank_mono, L05 split_central,
L06 rank_strict_of_abelian_factor, L07 q_mono, L08 normal_max_of_q_zero, L09 normal_max_unique,
L10 uniq_above, L11 big_contra, L12 center_elem_step, L13 gaschutz_order,
L14 noDrop_selfCentralizing, L15 noDrop_bigCentralizer, L16 muller_r1, L17 jordan_center,
(L01 cyclic_aut_card and isomorphism invariance of a(P), q(P) are proved).
All cycle-level reasoning (periodicity, monotone ⇒ constant, the case analysis of §5–§7) is proved.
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

-- BEGIN PGDEFS
/-! ## Invariants (Lp5b, "Claim" and §0–§2 notation)

All invariants are honest definitions for an arbitrary group `P` and a prime `p`;
they are only *used* for finite `p`-groups. -/

open Subgroup

/-- `H` is elementary abelian of exponent dividing `p`. -/
def IsElemAb (p : ℕ) {P : Type} [Group P] (H : Subgroup P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x ^ p = 1

/-- `a(P)`: the largest dimension of an elementary abelian `p`-subgroup (Lp5b, Claim). -/
noncomputable def eaRank (p : ℕ) (P : Type) [Group P] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup P, IsElemAb p H ∧ Nat.card H = p ^ k}

/-- A *maximum*: an elementary abelian subgroup of dimension `a(P)`. -/
def IsMaximum (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsElemAb p M ∧ Nat.card M = p ^ eaRank p P

/-- The cost of `M`: `log_p |(⟨M^P⟩)'|`. -/
noncomputable def maxCost (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  Nat.log p (Nat.card ↥⁅normalClosure (M : Set P), normalClosure (M : Set P)⁆)

/-- `q(P) = min` of the cost over all maxima (Lp5b, Claim). -/
noncomputable def qInv (p : ℕ) (P : Type) [Group P] : ℕ :=
  sInf {c : ℕ | ∃ M : Subgroup P, IsMaximum p M ∧ maxCost p M = c}

/-- Exponent of the centre (P3 §1). -/
noncomputable def zExp (P : Type) [Group P] : ℕ := Monoid.exponent (center P)

/-- `|S|` for `S = Z(P)[p]`; thus `r = log_p (sCard p P)` and `r ≥ 2 ↔ p < sCard p P`. -/
noncomputable def sCard (p : ℕ) (P : Type) [Group P] : ℕ :=
  Nat.card {z : P // z ∈ center P ∧ z ^ p = 1}

/-- The centre is elementary abelian (`S = Z(P)`, Lp5b §5 end / §6). -/
def ZElem (p : ℕ) (P : Type) [Group P] : Prop := ∀ z ∈ center P, z ^ p = 1

/-- `S = Z(P)[p] ≤ Φ(P)` (Lp5b §1). -/
def SLeFrat (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ z ∈ center P, z ^ p = 1 → z ∈ frattini P

/-- A normal maximum. -/
def IsNormalMax (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : Prop :=
  IsMaximum p M ∧ M.Normal

/-- The large-centralizer alternative of Lp5b §4–§5: a normal maximum `M` with `C_P(M) > M`. -/
def BigCent (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ M : Subgroup P, IsNormalMax p M ∧ M < centralizer (M : Set P)

/-- Lp5b §5 conclusion "T is the unique subgroup of order p in W = P/M", phrased without
quotients: for every normal maximum `M` with `C_P(M) > M` there is exactly one subgroup `H ≥ M`
with `|H : M| = p`. -/
def UniqAbove (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ M : Subgroup P, IsNormalMax p M → M < centralizer (M : Set P) →
    ∃! H : Subgroup P, M ≤ H ∧ Nat.card H = p * Nat.card M

/-- A nonabelian *equality edge* `P → Aut P` of `p`-groups (Lp5b §1): `P`, `Aut P` are `p`-groups,
`P` is nonabelian and `a(Aut P) = a(P)`. -/
def Edge (p : ℕ) (P : Type) [Group P] : Prop :=
  IsPGroup p P ∧ IsPGroup p (MulAut P) ∧ ¬ IsMulCommutative P ∧ eaRank p (MulAut P) = eaRank p P

-- END PGDEFS
/-! ## Leaves (sorried; each is a statement about one finite group `P` and its first
automorphism groups) -/

section Proved_aut_noncomm
-- source: lean\r27\aut_noncomm_a1.lean (nexus r27 02d2cef5)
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
  -- With commuting automorphisms no two nontrivial factors can share a prime.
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
-- source: lean\r27\split_central_a1.lean (nexus r27 02d2cef5)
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
-- source: lean\r27\normal_max_of_q_zero_a1.lean (nexus r27 02d2cef5)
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
-- source: lean\r28\zexp_step_a1.lean (nexus)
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

/-- Commuting with a shift from a surjection `G / ⟨z⟩ → ⟨z⟩` forces `a` to preserve `⟨z⟩`. -/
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
/-- Raising `a` to the `p`th power lowers the displacement exponent by one
step: on `x ^ (p ^ n)` the displacement already has order dividing `p`. -/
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
  -- In the abelian case every `x ^ (p ^ m)` is central and killed by `p`.
  have hx : x ∈ center P := (center_eq_top_iff.mpr hc).symm ▸ mem_top x
  have hpw := kill x hx
  rw [pow_succ, pow_mul] at hpw
  have hf := ZExpStep.fixesTorsion hP hA hn a ha ((center P).pow_mem hx (p ^ m)) hpw
  rw [ZExpStep.displacementPow a ha x (p ^ m), mul_eq_left] at hf
  exact hf
end Proved_zexp_step

section Proved_center_elem_step
-- source: lean\r28\center_elem_step_a1.lean (nexus)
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

/-- A shear from the quotient by a central line onto that line forces every
element of the centre of the automorphism group to preserve the line. -/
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

/-- On a line of order `p`, raising the scalar to a `p`-power does not change it. -/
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

section Leaves
variable {p : ℕ} {P : Type} [Group P]

/-- **[L01] §0 (cyclic members).** For a finite cyclic group `X`, `|Aut X| = φ(|X|) ≤ |X|`,
strictly when `X` is nontrivial. Difficulty: easy. -/
theorem cyclic_aut_card {X : Type} [Group X] [Finite X] [IsCyclic X] :
    Nat.card (MulAut X) ≤ Nat.card X ∧ (1 < Nat.card X → Nat.card (MulAut X) < Nat.card X) := by
  rw [IsCyclic.card_mulAut]
  exact ⟨Nat.totient_le _, Nat.totient_lt _⟩

-- aut_noncomm: proved (nexus r27 02d2cef5), spliced in section Proved_aut_noncomm

-- zexp_step: proved (nexus), spliced in section Proved_zexp_step

/-- **[L04] L2p4 §§1–4 (rank monotonicity), Lp5b §1.** For a finite nonabelian `p`-group `P`
(here also with `Aut P` a `p`-group), `a(Aut P) ≥ a(P)`. Uses the obstruction matrix / twisted group
ring rank bound. Difficulty: hard-needs-cohomology. -/
theorem rank_mono [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) : eaRank p P ≤ eaRank p (MulAut P) := by
  sorry

-- split_central: proved (nexus r27 02d2cef5), spliced in section Proved_split_central

/-- **[L06] L2p4 §5 (strictness with an abelian direct factor), Lp5b §1.** If a finite nonabelian
`p`-group `P` (with `Aut P` a `p`-group) has a nontrivial abelian direct factor then
`a(Aut P) > a(P)`. Difficulty: hard-needs-cohomology (relies on L04 for the nonabelian factor). -/
theorem rank_strict_of_abelian_factor [Finite P] {H B : Type} [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B] (hp : p.Prime) (hP : IsPGroup p P) (hA : IsPGroup p (MulAut P))
    (hn : ¬ IsMulCommutative P) (e : P ≃* H × B) (hB : ∀ x y : B, x * y = y * x) :
    eaRank p P < eaRank p (MulAut P) := by
  sorry

/-- **[L07] Lp5b §3, inequality (1) (second monotonicity).** On a nonabelian equality edge with
`S ≤ Φ(P)`: `q(Aut P) ≤ max(0, q(P) - 1)` (natural subtraction). Proof uses the §1 splitting lemma,
the §2 realization rule (3) and the normal-maximum construction. Difficulty: hard-needs-cohomology. -/
theorem q_mono [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P) :
    qInv p (MulAut P) ≤ qInv p P - 1 := by
  sorry

-- normal_max_of_q_zero: proved (nexus r27 02d2cef5), spliced in section Proved_normal_max_of_q_zero

/-- **[L09] Lp5b §4 (uniqueness of the normal maximum).** On a nonabelian equality edge with
`S ≤ Φ(P)`, a normal maximum `M` is the unique normal maximum if `r ≥ 2` or `C_P(M) > M`
(realization rule of §2 in `MB`, and for `C > M` the freeness (4) + splitting lemma of §1).
Difficulty: hard-needs-cohomology. -/
theorem normal_max_unique [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    {M B : Subgroup P} (hM : IsNormalMax p M) (hB : IsNormalMax p B)
    (h : p < sCard p P ∨ M < centralizer (M : Set P)) : B = M := by
  sorry

/-- **[L10] Lp5b §5, first half ("T is the unique subgroup of order p in W").** On two consecutive
nonabelian equality edges `P → A → Aut A` (with `S ≤ Φ` at `P` and `A`), if `A` has a normal maximum
with large centralizer then for every normal maximum `M` of `P` with `C_P(M) > M`, `W = P/M` has a
unique subgroup of order `p` (lift of order `p`, freeness of `D_M` over `kH_*` vs. the fixed-space
count `a/p + r`). Difficulty: hard-needs-cohomology. -/
theorem uniq_above [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hBA : BigCent p (MulAut P)) :
    UniqAbove p P := by
  sorry

/-- **[L11] Lp5b §5, second half (local form of "C > M at every level is impossible").** On two
consecutive nonabelian equality edges `P → A → Aut A`, it is impossible that both `P` and `A` have a
normal maximum with large centralizer and both have the unique-order-`p` property (then `W` is
cyclic, and the automorphism `x ↦ x^{1+p^{k-1}}` of `P` fixing `M` contradicts uniqueness in
`W_* = A/D_M`). Difficulty: hard. -/
theorem big_contra [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hB : BigCent p P) (hBA : BigCent p (MulAut P))
    (hU : UniqAbove p P) (hUA : UniqAbove p (MulAut P)) : False := by
  sorry

-- center_elem_step: proved (nexus), spliced in section Proved_center_elem_step

/-- **[L13] Lp5b §6, case `r = 1` (Gaschütz's theorem).** A finite nonabelian `p`-group with
`|Z(P)| ≤ p` has `|Aut P| ≥ |P|` (Gaschütz: a noninner `p`-automorphism exists).
Difficulty: hard (classical theorem). -/
theorem gaschutz_order [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (hz : Nat.card (center P) ≤ p) : Nat.card P ≤ Nat.card (MulAut P) := by
  sorry

/-- **[L14] Lp5b §4 (5) + §6, case `r ≥ 2`, `C = M`.** On equality edges `P → A → Aut A` with
`S ≤ Φ`, `Z(P)` elementary of order `> p`, and a unique normal maximum `M = C_P(M)`, the normal
maximum `D` of the normal-maximum construction satisfies `I_P ∩ D = I_M`, and (2) at `A` forces
`|Aut P| > |P|`. Difficulty: hard-needs-cohomology. -/
theorem noDrop_selfCentralizing [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P)
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : centralizer (M : Set P) = M) :
    Nat.card P < Nat.card (MulAut P) := by
  sorry

/-- **[L15] Lp5b §6, case `r ≥ 2`, `C > M` (equation (6), the cohomology count with the patched
`h₀ ≤ 1` of Lp5b_rev1).** On equality edges `P → A → Aut A` with `S ≤ Φ`, elementary centres
`Z(P)` (of order `> p`) and `Z(A)`, and a unique normal maximum `M < C_P(M)`, `|Aut P| ≥ |P|`.
Difficulty: hard-needs-cohomology. -/
theorem noDrop_bigCentralizer [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P)) :
    Nat.card P ≤ Nat.card (MulAut P) := by
  sorry

/-- **[L16] Lp5b §7 / P1 §1 (Müller's theorem, Singh–Garg, Arch. Math. 119 (2022) 563–567).**
On a nonabelian equality edge with `S ≤ Φ`, if `|Z(P)| ≤ p`, `|Aut P| = |P|` and `Aut P ≇ P`, then
`|Z(Aut P)| > p`: a noninner automorphism trivial on `P/Φ(P)` makes all of `Aut P` act trivially on
`P/Φ(P)` and `Z(P)`, so the `d(P) ≥ 2` shifts are central. (The hypothesis `Aut P ≇ P` excludes
`D₈`.) Difficulty: hard (classical theorem). -/
theorem muller_r1 [Finite P] (hp : p.Prime) (hE : Edge p P) (hS : SLeFrat p P)
    (hz : Nat.card (center P) ≤ p) (hcard : Nat.card (MulAut P) = Nat.card P)
    (hfix : IsEmpty (MulAut P ≃* P)) : p < Nat.card (center (MulAut P)) := by
  sorry

/-- **[L17] Lp5b §7 (Jordan-block bound).** On equality edges `P → A → Aut A` with `S ≤ Φ`,
elementary centres, `|Z(P)| > p`, a unique normal maximum `M < C_P(M)` and `|Aut P| = |P|`:
`dim Z(A)[p] ≥ min(d(W), r) ≥ 2`, in particular `|Z(Aut P)| > p`. Difficulty: medium. -/
theorem jordan_center [Finite P] (hp : p.Prime) (hE : Edge p P) (hEA : Edge p (MulAut P))
    (hS : SLeFrat p P) (hSA : SLeFrat p (MulAut P)) (hz : ZElem p P) (hzA : ZElem p (MulAut P))
    (hr : p < Nat.card (center P)) {M : Subgroup P} (hM : IsNormalMax p M)
    (hu : ∀ B : Subgroup P, IsNormalMax p B → B = M) (hc : M < centralizer (M : Set P))
    (hcard : Nat.card (MulAut P) = Nat.card P) : p < Nat.card (center (MulAut P)) := by
  sorry

end Leaves

/-! ## Proved local facts -/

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

/-- `a(P)` is an isomorphism invariant. -/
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

/-- `q(P)` is an isomorphism invariant. -/
theorem qInv_congr {Q : Type} [Group Q] (e : P ≃* Q) : qInv p P = qInv p Q := by
  unfold qInv
  rw [Set.Subset.antisymm (qInv_sub e) (qInv_sub e.symm)]
theorem zExp_congr {Q : Type} [Group Q] (e : P ≃* Q) : zExp P = zExp Q :=
  Monoid.exponent_eq_of_mulEquiv (Subgroup.centerCongr e)

theorem le_centralizer {M : Subgroup P} (hM : IsMaximum p M) : M ≤ centralizer (M : Set P) :=
  fun x hx => mem_centralizer_iff.mpr fun h hh => hM.1.1 h hh x hx

/-- Lp5b §5 end: a non-elementary centre lies in `C_P(M)` but not in the elementary `M`. -/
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

/-- Lp5b §1: on an equality edge `S ≤ Φ(P)` (L05 + L06). -/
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

/-! ## Cycle-level assembly (sorry-free) -/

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

/-- Lp5b §0: no member of the cycle is cyclic. -/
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

/-- All members are `p`-groups (nilpotence propagates along the cycle, then `autPrimary`). -/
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
  -- §1: all members nonabelian (exp Z is antitone, hence constant, and strictly drops at abelian members)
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
  -- §1: rank is monotone, hence constant: every edge is an equality edge
  have hrk : ∀ i, 0 ≤ i → eaRank p (Lv G (i + 1)) = eaRank p (Lv G i) :=
    const_of_mono (f := fun i => eaRank p (Lv G i)) (by omega)
      (fun i => eaRank_congr (h1 i).some)
      (fun i _ => by haveI := hfin i; exact rank_mono hp (hpg i) (hpg (i + 1)) (hnab i))
  have hE : ∀ i, Edge p (Lv G i) := fun i =>
    ⟨hpg i, hpg (i + 1), hnab i, hrk i (Nat.zero_le _)⟩
  have hS : ∀ i, SLeFrat p (Lv G i) := fun i => by haveI := hfin i; exact sle_frat hp (hE i)
  -- §3: q is antitone, hence constant, hence 0: every member has a normal maximum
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
  -- §5: large centralizers cannot persist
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
  -- §5 end: from some level on the centres are elementary abelian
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
  -- §6: orders are monotone from level j on, hence constant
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
  -- §7: some level from j on has `r ≥ 2` (Müller), and then all later levels do (Jordan)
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

/-- Lp5b, Claim: no finite `p`-group lies on an automorphism-tower cycle. -/
theorem pgroup_cycle_false (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hG : OnCycle G)
    (h : IsPGroup p G) : False :=
  PG.main p G hp hG h

end MO27861Skel
