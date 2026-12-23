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

theorem r_pos (h : IsPGroup p P) (hn : ¬ IsCyclic P) (he : zexp P = p) : 0 < r p P := by
  have : Nontrivial P := Nontrivial.of_not_isCyclic hn
  have hz : S p P = center P := by
    apply le_antisymm (fun _ hx => hx.1)
    intro x hx
    refine ⟨hx, ?_⟩
    rw [← he]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨x,hx⟩ : center P))
  obtain ⟨n, hn', hc⟩ := (h.to_subgroup (center P)).nontrivial_iff_card.mp h.center_nontrivial
  rw [r, hz, hc, Nat.log_pow hp.out.one_lt]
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
theorem socle_frattini (h : IsPGroup p P) (hb : ¬ AbelianFactor P) :
    S p P ≤ frattini P := by sorry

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

theorem socle (e : Edge p P) : S p P ≤ frattini P := socle_frattini e.src (no_factor e)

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
