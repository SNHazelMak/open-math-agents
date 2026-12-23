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

end PG
end MO27861Skel
