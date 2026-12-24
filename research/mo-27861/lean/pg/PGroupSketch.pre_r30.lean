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

section Proved_gaschutz_order
-- source: lean\r28\gaschutz_order_a2.lean (nexus)
/- Gaschütz for prime centre. A maximal normal abelian subgroup A is self-centralizing.
If all p-automorphisms are inner, every automorphism acting trivially on A and P/A
is induced by A (`gzGood`). The cyclic norm count and a fixed-point argument descend
this property to all intermediate subgroups. Lifting the trivial map on A back up gives
a complement. A central character nontrivial on A is then conjugation by some t outside A.
Applying rigidity over ⟨A,t⟩ contradicts the power map on the second centre. -/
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

/-- Any `p`-subgroup of `Aut P` not contained in `Inn P` forces `p * |Inn P| ≤ |Aut P|`. -/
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

/-- A central endomorphism of `P` kills the centre (else `P = Z(P) × ker f` would have a larger
centre, or be abelian). -/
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

/-- The central automorphism `x ↦ x * f x` (copied from `NilReduction.autPow`/`shear`). -/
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

/-- Central case: a central endomorphism that is not a commutator map yields a noninner
automorphism of order dividing `p`. -/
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

/-- A central conjugation, written with the central displacement on the right. -/
def gzSecond (x : P) : Prop := ∀ y : P, ∃ z ∈ center P, MulAut.conj x y = y * z

/-- For a commuting pair in the second centre, find an overgroup and a central
conjugation outside it on whose coset the power map detects noncentral elements. -/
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

/-- For odd primes the power map on the second centre is a homomorphism with
kernel the centre. Two successive probes give too many independent elements. -/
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

/-- A probe must commute with every element of order four in its subgroup's
second-centre part. Probing such a commuting pair rules out order four altogether. -/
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

/-- Vanishing of `H¹(N/A,A)` in terms of maps of `N` fixing `A` and `N/A`. -/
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

/-- Cyclic norm surjectivity on `C_A(M)`. Rigidity on `N` shows that the kernel
of the norm consists of coboundaries. Counting kernels and images gives the reverse
exactness, so every invariant is a norm. -/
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

/-- Correct an intertwiner by a norm preimage to preserve the power relation. -/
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

/-- Values outside `M` are immaterial; keeping the ambient domain avoids any transport. -/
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

/-- If the smaller group has a nonzero cocycle class, it has one fixed by the
normalizer. Its representative extends by `gz_lift`, contradicting rigidity. -/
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

/-- Extend the trivial map on `A` through successive cyclic factors to obtain a
projection onto a complement. The same norm correction works for non-injective maps. -/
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

/-- **Gaschütz 1966, case `|Z(P)| = p`, all central automorphisms inner.**
A finite nonabelian `p`-group with `|Z(P)| ≤ p` in which every central endomorphism is a
commutator map `x ↦ x⁻¹ c x c⁻¹` has a `p`-subgroup of `Aut P` not contained in `Inn P`. -/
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
-- source: lean\r28\muller_r1_a2.lean (nexus)
/-! ## `muller_r1` (attempt 2)

We bypass the full Müller theorem. If the successor centre is small, every shift
associated to a maximal subgroup is inner. If `Φ(P) ≰ Z(P)`, this gives two commuting
second-centre elements `x,y` independent modulo the centre. Extend them to a maximal
normal abelian subgroup `A`. An outer automorphism fixing `A` pointwise would force
both conjugations to be central in `Aut P`, so rigidity holds for `A`. Gaschütz descent
then splits `A` off and yields a cyclic restriction whose norm embeds the two
independent directions into the prime centre, an impossibility.

For `Φ(P) ≤ Z(P)` we use rank equality directly, rather than classifying extraspecial
groups. The inner automorphisms are elementary abelian, hence `P` has an elementary
abelian maximal subgroup `E`. Choose another maximal subgroup `M` containing a chosen
`x ∉ E`. Then `E ∩ M` is central, `M` is abelian, and `P` splits over `M`. Inverting
`M` forces `p = 2`. Choosing `x` of order greater than two makes the product dihedral;
its affine action on the reflections embeds `P` in `Aut P`, hence gives an isomorphism.

Everything else is proved: `|Z(P)| = p`, `Z(P) ≤ Φ(P)` (from `SLeFrat`), `[Aut P : Inn P] = p`
(from `|Aut P| = |P|`), so `Aut P = ⟨Inn P, α⟩` for any non-inner `α`; for `α ∈ Aut^Φ(P)` every
central shift `x ↦ x·f(x)` with `f : P → Z(P)` killing a maximal subgroup commutes with `Inn P`
and with `α` (which fixes `Z(P)` pointwise as `Aut P` is a `p`-group), hence is central in
`Aut P`; two such shifts for distinct maximal subgroups do not generate a group of order `p`
(`P` is noncyclic), so `|Z(Aut P)| > p`.
-/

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

/- Over an involutory complement, a translation on the nonidentity coset
is a cocycle. Composing with the action on the kernel gives a faithful
copy of the semidirect product inside its own automorphism group. -/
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
/- Gaschütz descent: adapted from the local proof in gaschutz_order_a2.lean.
Rigidity over P descends through cyclic steps, then forces splitting. -/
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

/-- Values outside `M` are immaterial; keeping the ambient domain avoids any transport. -/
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

/- End of descent. -/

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
  -- Cyclic rigidity implies that the norm kernel consists of commutators
  -- with t. Since t belongs to the second centre, these are central.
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

-- gaschutz_order: proved (nexus), spliced in section Proved_gaschutz_order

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

-- muller_r1: proved (nexus), spliced in section Proved_muller_r1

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
