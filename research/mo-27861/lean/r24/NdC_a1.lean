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

namespace NdC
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

section Separation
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

end Separation

noncomputable section
variable {X Y : Type} [Group X] [Group Y]

theorem highest (X : Type) [Group X] [Finite X] :
    ∃ n, ∀ i, Subgroup.upperCentralSeries X i ≤ Subgroup.upperCentralSeries X n := by
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := (Set.range (Subgroup.upperCentralSeries X)).toFinite.exists_maximal
    (Set.range_nonempty _)
  refine ⟨n,fun i => ?_⟩
  rcases le_total i n with h|h
  · exact Subgroup.upperCentralSeries_mono X h
  · exact hm ⟨i,rfl⟩ (Subgroup.upperCentralSeries_mono X h)

def Z (X : Type) [Group X] [Finite X] := Subgroup.upperCentralSeries X (highest X).choose
instance zChar [Finite X] : (Z X).Characteristic := by unfold Z; infer_instance
abbrev Base (X : Type) [Group X] [Finite X] := X ⧸ Z X
abbrev q (X : Type) [Group X] [Finite X] : X →* Base X := QuotientGroup.mk' (Z X)

abbrev C (p : ℕ) := Multiplicative (ZMod p)
def Two (p : ℕ) (Y : Type) [Group Y] :=
  ∃ f : Y →* C p × C p, Function.Surjective f

variable [Finite X] [Finite Y]

theorem locked {α : Type} [PartialOrder α]
    (v : ∀ (A : Type) [Group A] [Finite A], α)
    (iso : ∀ {A B : Type} [Group A] [Group B] [Finite A] [Finite B],
      (A ≃* B) → v A = v B)
    (inc : ∀ {A : Type} [Group A] [Finite A], OnCycle A → v A ≤ v (MulAut A))
    (hc : OnCycle X) : v X = v (MulAut X) := by
  obtain ⟨n,hn,⟨e⟩⟩ := hc.2.2
  have ff : ∀ i, Finite (Level X i) := fun i => (levelCycle hc i).1
  have aux (i : ℕ) (hi : 1 ≤ i) : v (MulAut X) ≤ v (Level X i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => exact le_rfl
      | succ i =>
        have h := levelCycle hc (i+1)
        exact (ih (Nat.succ_pos _)).trans (inc h)
  exact le_antisymm (inc hc) ((aux n (by omega)).trans_eq (iso e))

theorem qsurj (X : Type) [Group X] [Finite X] : Function.Surjective (q X) :=
  QuotientGroup.mk'_surjective _

theorem qone {x : X} : q X x = 1 ↔ x ∈ Z X := QuotientGroup.eq_one_iff _

theorem zmap (e : X ≃* Y) : (Z X).map e.toMonoidHom = Z Y := by
  refine le_antisymm ((Subgroup.upperCentralSeries.map (f := e.toMonoidHom) e.surjective
    (highest X).choose).trans ((highest Y).choose_spec _)) ?_
  intro y hy
  exact ⟨e.symm y,(highest X).choose_spec _ (Subgroup.upperCentralSeries.map
    (f := e.symm.toMonoidHom) e.symm.surjective (highest Y).choose ⟨_,hy,rfl⟩),e.apply_symm_apply _⟩

def baseIso (e : X ≃* Y) : Base X ≃* Base Y := QuotientGroup.congr _ _ e (zmap e)

abbrev diag (X : Type) [Group X] [Finite X] := (q (MulAut X)).comp MulAut.conj

theorem diagKer (X : Type) [Group X] [Finite X] : (diag X).ker ≤ Z X :=
  fun x hx => (highest X).choose_spec _ (pull_conj (highest (MulAut X)).choose x (qone.mp hx))

theorem diagBounds (X : Type) [Group X] [Finite X] :
    Nat.card (Base X) ≤ Nat.card (diag X).range ∧
    Nat.card (diag X).range ≤ Nat.card (Base (MulAut X)) := by
  rw [← index_eq_card, ← index_ker]
  exact ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le (diagKer X)),by
    rw [index_ker]; exact card_le_card_group _⟩

theorem edge (hc : OnCycle X) :
    ∃ e : Base X ≃* Base (MulAut X), ∀ x, e (q X x) = q _ (MulAut.conj x) := by
  have he := locked (fun A _ _ => Nat.card (Base A))
    (fun e => Nat.card_congr (baseIso e).toEquiv)
    (fun {_} _ _ _ => (diagBounds _).1.trans (diagBounds _).2) hc
  obtain ⟨h₁,h₂⟩ := diagBounds X
  have hs : Function.Surjective (diag X) :=
    MonoidHom.range_eq_top.mp (eq_of_le_of_card_ge le_top (by
      rw [card_top]; exact he ▸ h₁))
  have hk : Z X = (diag X).ker := by
    apply Eq.symm
    apply eq_of_le_of_card_ge (diagKer X)
    have hi : (Z X).index = (diag X).ker.index := by
      rw [index_eq_card,index_ker]
      exact le_antisymm h₁ (h₂.trans_eq he.symm)
    apply le_of_mul_le_mul_left _ (show 0 < (Z X).index from Nat.pos_of_ne_zero index_ne_zero_of_finite)
    rw [index_mul_card,hi,index_mul_card]
  exact ⟨QuotientGroup.liftEquiv _ hs hk,fun _ => rfl⟩

theorem baseCenter (X : Type) [Group X] [Finite X] : center (Base X) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨x,rfl⟩ := qsurj X a
  apply mem_bot.mpr
  apply qone.mpr
  apply (highest X).choose_spec ((highest X).choose+1)
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  apply qone.mp
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp ha _).symm

theorem zsurj (f : X →* Y) (hf : Function.Surjective f) {x : X} (hx : x ∈ Z X) :
    f x ∈ Z Y :=
  (highest Y).choose_spec _ (Subgroup.upperCentralSeries.map hf (highest X).choose ⟨x,hx,rfl⟩)

omit [Finite X] in
theorem conjNat (a : MulAut X) (x : X) :
    a * MulAut.conj x * a⁻¹ = MulAut.conj (a x) := by
  apply MulEquiv.ext
  intro y
  obtain ⟨w,rfl⟩ := a.surjective y
  change a (x * a.symm (a w) * x⁻¹) = a x * a w * (a x)⁻¹
  rw [a.symm_apply_apply,map_mul,map_mul,map_inv]

theorem diagOnto (hc : OnCycle X) : Function.Surjective (diag X) := by
  obtain ⟨e,he⟩ := edge hc
  intro a
  obtain ⟨x,rfl⟩ := (e.surjective.comp (qsurj X)) a
  exact ⟨x,(he x).symm⟩

theorem bottomSeries (X : Type) [Group X] [Finite X] :
    ∃ n, ∀ i, (⊤ : Subgroup X).lowerCentralSeries n ≤ (⊤ : Subgroup X).lowerCentralSeries i := by
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := (Set.range (⊤ : Subgroup X).lowerCentralSeries).toFinite.exists_minimal
    (Set.range_nonempty _)
  refine ⟨n,fun i => ?_⟩
  rcases le_total i n with h|h
  · exact Subgroup.lowerCentralSeries_antitone _ h
  · exact hm ⟨i,rfl⟩ (Subgroup.lowerCentralSeries_antitone _ h)

def D (X : Type) [Group X] [Finite X] :=
  (⊤ : Subgroup X).lowerCentralSeries (bottomSeries X).choose
instance dChar : (D X).Characteristic := by unfold D; infer_instance

theorem dMap (f : X →* Y) (hf : Function.Surjective f) : (D X).map f = D Y := by
  refine le_antisymm ?_ ?_
  · refine (map_mono ((bottomSeries X).choose_spec (bottomSeries Y).choose)).trans ?_
    rw [map_lowerCentralSeries,map_top_of_surjective f hf]
    exact le_rfl
  · unfold D
    rw [map_lowerCentralSeries,map_top_of_surjective f hf]
    exact (bottomSeries Y).choose_spec _

theorem dNil (X : Type) [Group X] [Finite X] : Group.IsNilpotent X ↔ D X = ⊥ := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨n,hn⟩
    exact eq_bot_iff.mpr (((bottomSeries X).choose_spec n).trans_eq hn)
  · exact fun h => ⟨_,h⟩

theorem nilImage (f : X →* Y) (hf : Function.Surjective f)
    (h : ∀ x ∈ D X, f x = 1) : Group.IsNilpotent Y := by
  rw [dNil,← dMap f hf,Subgroup.map_eq_bot_iff]
  exact fun x hx => h x hx

/-- After factoring out the inner image of the residual, the quotient by the
hypercentre is a nilpotent image of X, hence trivial by centrelessness. -/
theorem residualCover (hc : OnCycle X) (u : MulAut X →* Y)
    (hu : Function.Surjective u) (hk : ∀ x ∈ D X, u (MulAut.conj x) = 1) :
    Group.IsNilpotent Y := by
  let f := ((q Y).comp u).comp MulAut.conj
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a,rfl⟩ := ((qsurj Y).comp hu) b
    obtain ⟨x,hx⟩ := diagOnto hc (q _ a)
    have hz : MulAut.conj x / a ∈ Z (MulAut X) := qone.mp (by rw [map_div,div_eq_one]; exact hx)
    have hh := qone.mpr (zsurj u hu hz)
    rw [map_div,map_div,div_eq_one] at hh
    exact ⟨x,hh⟩
  have : Group.IsNilpotent (Base Y) := nilImage f hf (by
    intro x hx
    change q Y (u (MulAut.conj x)) = 1
    rw [hk x hx,map_one])
  have : Subsingleton (Base Y) := not_nontrivial_iff_subsingleton.mp fun hn =>
    Group.IsNilpotent.center_ne_bot (Base Y) (baseCenter Y)
  exact ⟨(highest Y).choose,eq_top_iff.mpr fun y _ => qone.mp (Subsingleton.elim _ _)⟩

theorem dRange (hc : OnCycle X) : D (MulAut X) ≤ (D X).map MulAut.conj := by
  let M := (D X).map MulAut.conj
  have : M.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ a
    exact ⟨a x,characteristic_iff_le_comap.mp inferInstance a hx,(conjNat a x).symm⟩
  let f := QuotientGroup.mk' M
  have h := residualCover hc f (QuotientGroup.mk'_surjective M)
    (fun x hx => (QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩)
  have hd := (dMap f (QuotientGroup.mk'_surjective _)).trans ((dNil _).mp h)
  exact fun x hx => (QuotientGroup.eq_one_iff _).mp ((Subgroup.map_eq_bot_iff _).mp hd hx)

theorem dBound (hc : OnCycle X) : Nat.card (D (MulAut X)) ≤ Nat.card (D X) :=
  (Nat.card_le_card_of_injective _ (inclusion_injective (dRange hc))).trans
    (Nat.le_of_dvd Nat.card_pos ((D X).card_map_dvd _))

theorem dLocked (hc : OnCycle X) : Nat.card (D X) = Nat.card (D (MulAut X)) := by
  apply locked (α := OrderDual ℕ) (fun A _ _ => Nat.card (D A)) _ _ hc
  · intro A B _ _ _ _ e
    change Nat.card (D A) = Nat.card (D B)
    rw [← dMap e.toMonoidHom e.surjective]
    exact Nat.card_congr (e.subgroupMap (D A)).toEquiv
  · exact fun h => dBound h

theorem separate (hc : OnCycle X) (z : X) (hz : z ∈ center X) (hn : z ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P), Group.IsNilpotent P ∧
      ∃ f : X →* P, f z ≠ 1 := by
  let f := (MulAut.conj : X →* MulAut X).subgroupMap (D X)
  have hi : Function.Injective f := by
    apply ((Nat.bijective_iff_surjective_and_card f).mpr
      ⟨MonoidHom.subgroupMap_surjective _ _,?_⟩).1
    exact le_antisymm ((dLocked hc).le.trans
      (Nat.card_le_card_of_injective _ (inclusion_injective (dRange hc))))
      (Nat.le_of_dvd Nat.card_pos ((D X).card_map_dvd _))
  refine ⟨X ⧸ D X,inferInstance,inferInstance,
    nilImage (QuotientGroup.mk' (D X)) (QuotientGroup.mk'_surjective _)
      (fun _ hx => (QuotientGroup.eq_one_iff _).mpr hx), QuotientGroup.mk' (D X), ?_⟩
  intro h
  let t : D X := ⟨z,(QuotientGroup.eq_one_iff _).mp h⟩
  have he : f t = f 1 := by
    rw [map_one]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp hz x).symm
  exact hn (congrArg Subtype.val (hi he))

theorem action (hc : OnCycle X) :
    ∃ r : MulAut X →* Base X, (∀ a, r a = 1 ↔ a ∈ Z (MulAut X)) ∧
      ∀ a x, q X (a x) = MulAut.conj (r a) (q X x) := by
  obtain ⟨e,he⟩ := edge hc
  let r := e.symm.toMonoidHom.comp (q (MulAut X))
  refine ⟨r,fun a => e.symm.map_eq_one_iff.trans qone,?_⟩
  intro a x
  have hr : e (r a) = q _ a := e.apply_symm_apply _
  apply e.injective
  rw [he,← conjNat,map_mul,map_mul,map_inv,MulAut.conj_apply,map_mul,map_mul,map_inv,hr,he]

theorem trivialAction (hc : OnCycle X) (a : MulAut X) :
    a ∈ Z (MulAut X) ↔ ∀ x, q X (a x) = q X x := by
  obtain ⟨r,hr,ha⟩ := action hc
  rw [← hr]
  constructor
  · intro h x
    rw [ha,h,map_one,MulAut.one_apply]
  · intro h
    rw [← mem_bot,← baseCenter,mem_center_iff]
    intro b
    obtain ⟨x,rfl⟩ := qsurj X b
    exact (mul_inv_eq_iff_eq_mul.mp ((ha a x).symm.trans (h x))).symm

section Growth
variable {p : ℕ}

def Good (p : ℕ) (E : Subgroup X) : Prop :=
  (∀ x ∈ E, q X x = 1) ∧ (∀ x ∈ E, x ^ p = 1) ∧
    (∀ x ∈ E, ∀ y ∈ E, Commute x y) ∧
      ∀ k : Base X, ∃ x, q X x = k ∧ ∀ y ∈ E, Commute x y

theorem largest (p : ℕ) (X : Type) [Group X] [Finite X] :
    ∃ E : Subgroup X, Good p E ∧ ∀ B : Subgroup X, Good p B → Nat.card B ≤ Nat.card E := by
  classical
  let _ := Fintype.ofFinite (Subgroup X)
  let s := Finset.univ.filter (Good (X := X) p)
  have hb : Good p (⊥ : Subgroup X) := by
    refine ⟨by simp,by simp,by simp,?_⟩
    intro k
    obtain ⟨x,rfl⟩ := qsurj X k
    exact ⟨x,rfl,by simp⟩
  have hs : s.Nonempty := ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  obtain ⟨E,hE,hm⟩ := s.exists_max_image (fun B => Nat.card B) hs
  exact ⟨E,(Finset.mem_filter.mp hE).2,fun B h => hm B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

def m (p : ℕ) (X : Type) [Group X] [Finite X] := Nat.card (largest p X).choose

theorem m_le (p : ℕ) (e : X ≃* Y) : m p X ≤ m p Y := by
  let E := (largest p X).choose
  obtain ⟨hq,hp,hm,hc⟩ := (show Good p E from (largest p X).choose_spec.1)
  refine (Nat.card_congr (e.subgroupMap E).toEquiv).le.trans ((largest p Y).choose_spec.2 _ ?_)
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact qone.mpr (zsurj e.toMonoidHom e.surjective (qone.mp (hq x hx)))
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow,hp x hx,map_one]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hm x hx y hy).map e.toMonoidHom
  · intro k
    obtain ⟨b,rfl⟩ := (baseIso e).surjective k
    obtain ⟨x,rfl,hx⟩ := hc b
    refine ⟨e x,rfl,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hx y hy).map e.toMonoidHom

def V (p : ℕ) (G : Type) [Group G] : Subgroup G where
  carrier := {x | x ∈ center G ∧ x ^ p = 1}
  one_mem' := ⟨(center G).one_mem,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx,hxp⟩ ⟨hy,hyp⟩
    refine ⟨(center G).mul_mem hx hy,?_⟩
    rw [(show Commute x y from mem_center_iff.mp hy x).mul_pow,hxp,hyp,one_mul]
  inv_mem' := by
    rintro x ⟨hx,hxp⟩
    exact ⟨(center G).inv_mem hx,by rw [inv_pow,hxp,inv_one]⟩

variable [hp : Fact p.Prime]

omit [Finite X] in
def along (v : V p X) : C p →* X where
  toFun a := (v : X) ^ a.toAdd.val
  map_one' := by change (v : X) ^ (0 : ZMod p).val = 1; simp
  map_mul' a b := by
    change (v : X) ^ (a.toAdd + b.toAdd).val = _ * _
    rw [ZMod.val_add,← pow_add]
    rw [eq_comm,← pow_mod_orderOf,← Nat.mod_mod_of_dvd _
      (orderOf_dvd_of_pow_eq_one (show (v : X)^p = 1 from v.property.2)),pow_mod_orderOf]

omit hp in
theorem vq (v : V p X) : q X v = 1 := by
  apply qone.mpr
  apply (highest X).choose_spec 1
  rw [Subgroup.upperCentralSeries_one]
  exact v.property.1

def transvection (χ : Base X →* C p) (v : V p X) : MulAut X :=
  let f := (along v).comp (χ.comp (q X))
  have h (x : X) : q X (f x) = 1 := by
    change q X ((v : X) ^ (χ (q X x)).toAdd.val) = 1
    rw [map_pow,vq,one_pow]
  have hk (x : X) : f (f x) = 1 := by
    change along v (χ (q X (f x))) = 1
    rw [h,map_one,map_one]
  have hc (x : X) : f x ∈ center X := (center X).pow_mem v.property.1 _
  { toFun := fun x => x * f x
    invFun := fun x => x / f x
    left_inv := by intro x; simp [hk]
    right_inv := by intro x; simp [hk]
    map_mul' := by
      intro x y
      rw [map_mul,mul_assoc,mul_assoc,← mul_assoc y,mem_center_iff.mp (hc x) y,mul_assoc] }

theorem tr (χ : Base X →* C p) (v : V p X) (x : X) :
    transvection χ v x = x * (v : X) ^ (χ (q X x)).toAdd.val := rfl

theorem tq (χ : Base X →* C p) (v : V p X) (x : X) :
    q X (transvection χ v x) = q X x := by rw [tr,map_mul,map_pow,vq,one_pow,mul_one]

def shifts (χ : Base X →* C p) : V p X →* MulAut X where
  toFun := transvection χ
  map_one' := MulEquiv.ext fun x => by rw [tr,coe_one,one_pow,mul_one,MulAut.one_apply]
  map_mul' v w := by
    apply MulEquiv.ext
    intro x
    have h : Commute (w : X) v.val := mem_center_iff.mp v.property.1 _
    rw [MulAut.mul_apply,tr,tr,tq,tr,coe_mul,← h.eq,h.mul_pow,mul_assoc]

theorem sh (χ : Base X →* C p) (v : V p X) (x : X) :
    shifts χ v x = x * (v : X) ^ (χ (q X x)).toAdd.val := rfl

theorem shComm (χ ψ : Base X →* C p) (v w : V p X) :
    Commute (shifts χ v) (shifts ψ w) := by
  show transvection χ v * transvection ψ w = transvection ψ w * transvection χ v
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply,MulAut.mul_apply,tr χ,tq,tr ψ w x,tr ψ,tq,tr χ,mul_assoc,mul_assoc]
  exact congrArg (x * ·) (mem_center_iff.mp ((center X).pow_mem v.property.1 _) _)

theorem shInner (χ : Base X →* C p) (v : V p X) (x : X) :
    Commute (shifts χ v) (MulAut.conj x) := by
  have he : MulAut.conj (v : X) = 1 := MulEquiv.ext fun y =>
    mul_inv_eq_iff_eq_mul.mpr (mem_center_iff.mp v.property.1 y).symm
  apply mul_inv_eq_iff_eq_mul.mp
  rw [conjNat,sh,map_mul,map_pow,he,one_pow,mul_one]

def pairSh (F : Base X →* C p × C p) : V p X × V p X →* MulAut X :=
  (shifts ((MonoidHom.fst _ _).comp F)).noncommCoprod
    (shifts ((MonoidHom.snd _ _).comp F)) (shComm _ _)

theorem pairEval (F : Base X →* C p × C p) (v w : V p X) (x : X) :
    pairSh F (v,w) x = x * (w : X) ^ (F (q X x)).2.toAdd.val *
      (v : X) ^ (F (q X x)).1.toAdd.val := by
  unfold pairSh
  rw [MonoidHom.noncommCoprod_apply,MulAut.mul_apply]
  change transvection _ v (transvection _ w x) = _
  rw [tr,tq,tr]
  rfl

theorem pairInner (F : Base X →* C p × C p) (u : V p X × V p X) (x : X) :
    Commute (pairSh F u) (MulAut.conj x) :=
  (shInner _ _ _).mul_left (shInner _ _ _)

abbrev innerE (E : Subgroup X) := (MulAut.conj : X →* MulAut X).comp E.subtype

def pack (F : Base X →* C p × C p) (E : Subgroup X) :
    (V p X × V p X) × (innerE E).range →* MulAut X :=
  (pairSh F).noncommCoprod (innerE E).range.subtype (by
    rintro u ⟨_,x,rfl⟩
    exact pairInner _ _ _)

/-- The two shears can be read off on lifts centralizing E, where the inner
coordinate disappears. This is why adjoining them does not incur an overlap. -/
theorem packInj (F : Base X →* C p × C p) (hf : Function.Surjective F)
    (E : Subgroup X) (he : Good p E) : Function.Injective (pack F E) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨⟨v,w⟩,a⟩ ha
  change pairSh F (v,w) * a.val = 1 at ha
  have read (b c : C p) : (w : X) ^ c.toAdd.val * (v : X) ^ b.toAdd.val = 1 := by
    obtain ⟨k,hk⟩ := hf (b,c)
    obtain ⟨x,hx,hc⟩ := he.2.2.2 k
    have hax : a.val x = x := by
      obtain ⟨y,hy⟩ := a.property
      rw [← hy]
      exact mul_inv_eq_iff_eq_mul.mpr (hc _ y.property).symm.eq
    have eq := DFunLike.congr_fun ha x
    rw [MulAut.mul_apply,hax,pairEval,hx,hk,MulAut.one_apply,mul_assoc,mul_eq_left] at eq
    exact eq
  have v1 : v = 1 := by
    apply Subtype.ext
    have h := read (Multiplicative.ofAdd 1) 1
    change (w : X) ^ (0 : ZMod p).val * (v : X) ^ (1 : ZMod p).val = 1 at h
    simpa [ZMod.val_one'' hp.out.ne_one] using h
  have w1 : w = 1 := by
    apply Subtype.ext
    have h := read 1 (Multiplicative.ofAdd 1)
    change (w : X) ^ (1 : ZMod p).val * (v : X) ^ (0 : ZMod p).val = 1 at h
    simpa [ZMod.val_one'' hp.out.ne_one] using h
  rw [v1,w1,show ((1,1) : V p X × V p X) = 1 from rfl,map_one,one_mul] at ha
  exact Prod.ext (Prod.ext v1 w1) (Subtype.ext ha)

theorem packGood (hc : OnCycle X) (F : Base X →* C p × C p)
    (E : Subgroup X) (he : Good p E) : Good p (pack F E).range := by
  have vc (u v : V p X) : u * v = v * u := Subtype.ext (mem_center_iff.mp v.property.1 u)
  have vp (u : V p X) : u ^ p = 1 := Subtype.ext u.property.2
  obtain ⟨e,h⟩ := edge hc
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨⟨⟨v,w⟩,⟨_,x,rfl⟩⟩,rfl⟩
    have hs : q (MulAut X) (pairSh F (v,w)) = 1 := by
      apply qone.mpr
      apply (trivialAction hc _).mpr
      intro y
      rw [pairEval,map_mul,map_mul,map_pow,map_pow,vq,vq,one_pow,one_pow,mul_one,mul_one]
    change q (MulAut X) (pairSh F (v,w) * MulAut.conj (x : X)) = 1
    rw [map_mul,hs,one_mul,← h,he.1 _ x.property,map_one]
  · rintro _ ⟨⟨⟨v,w⟩,a⟩,rfl⟩
    have ha : a ^ p = 1 := by
      obtain ⟨_,x,rfl⟩ := a
      apply Subtype.ext
      change (MulAut.conj (x : X)) ^ p = 1
      rw [← map_pow,he.2.1 _ x.property,map_one]
    rw [← map_pow, show ((v,w),a) ^ p = 1 from Prod.ext (Prod.ext (vp v) (vp w)) ha, map_one]
  · rintro _ ⟨⟨⟨v,w⟩,a⟩,rfl⟩ _ ⟨⟨⟨v',w'⟩,b⟩,rfl⟩
    have hab : a * b = b * a := by
      obtain ⟨_,x,rfl⟩ := a
      obtain ⟨_,y,rfl⟩ := b
      exact Subtype.ext ((he.2.2.1 _ x.property _ y.property).map MulAut.conj).eq
    exact Commute.map (show Commute ((v,w),a) ((v',w'),b) from
      Prod.ext (Prod.ext (vc v v') (vc w w')) hab) _
  · intro k
    obtain ⟨b,rfl⟩ := e.surjective k
    obtain ⟨x,rfl,hx⟩ := he.2.2.2 b
    refine ⟨MulAut.conj x,(h x).symm,?_⟩
    rintro _ ⟨⟨u,⟨_,y,rfl⟩⟩,rfl⟩
    exact (pairInner F u x).symm.mul_right ((hx _ y.property).map MulAut.conj)

omit hp in
theorem kerBound (E : Subgroup X) (he : Good p E) :
    Nat.card (innerE E).ker ≤ Nat.card (V p X) := by
  have hz (x : (innerE E).ker) : (x.val : X) ∈ center X := by
    have h : MulAut.conj (x.val : X) = 1 := x.property
    exact mem_center_iff.mpr fun y =>
      (mul_inv_eq_iff_eq_mul.mp (show (x.val : X) * y * (x.val : X)⁻¹ = y from
        DFunLike.congr_fun h y)).symm
  exact Nat.card_le_card_of_injective
    (fun x : (innerE E).ker => (⟨x.val,hz x,he.2.1 _ x.val.property⟩ : V p X))
    (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (V p X).subtype eq)))

theorem growth (hc : OnCycle X) (ht : Two p (Base X)) :
    m p X * Nat.card (V p X) ≤ m p (MulAut X) := by
  obtain ⟨F,hf⟩ := ht
  let E := (largest p X).choose
  have he : Good p E := (largest p X).choose_spec.1
  let j := pack F E
  have hi : Function.Injective j.rangeRestrict := fun _ _ h =>
    packInj F hf E he (congrArg Subtype.val h)
  refine le_trans ?_ ((Nat.card_le_card_of_injective _ hi).trans
    ((largest p (MulAut X)).choose_spec.2 _ (packGood hc F E he)))
  change Nat.card E * Nat.card (V p X) ≤ _
  rw [Nat.card_prod,Nat.card_prod,← index_ker, Nat.mul_comm _ (innerE E).ker.index,
    ← mul_assoc,← index_mul_card (innerE E).ker]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (kerBound E he))

open Classical in
def score (p : ℕ) (X : Type) [Group X] [Finite X] :=
  if Two p (Base X) then m p X else 0

omit hp [Finite X] [Finite Y] in
theorem twoIso (e : X ≃* Y) (h : Two p X) : Two p Y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩

omit hp in
theorem scoreIso (p : ℕ) (e : X ≃* Y) : score p X = score p Y := by
  classical
  have h : Two p (Base X) ↔ Two p (Base Y) :=
    ⟨twoIso (baseIso e),twoIso (baseIso e).symm⟩
  simp only [score,h,le_antisymm (m_le p e) (m_le p e.symm)]

theorem scoreInc (hc : OnCycle X) : score p X ≤ score p (MulAut X) := by
  classical
  obtain ⟨e,_⟩ := edge hc
  by_cases ht : Two p (Base X)
  · rw [score,score,if_pos ht,if_pos (twoIso e ht)]
    exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (growth hc ht)
  rw [score,if_neg ht]
  exact Nat.zero_le _

end Growth

theorem noTwo (hc : OnCycle X) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card (center X)) :
    ¬ Two p (Base X) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro ht
  obtain ⟨e,_⟩ := edge hc
  have he := locked (score p) (scoreIso p) (scoreInc (p := p)) hc
  rw [score,score,if_pos ht,if_pos (twoIso e ht)] at he
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨hxp,hx1⟩ := orderOf_eq_prime_iff.mp hx
  have : Nontrivial (V p X) :=
    ⟨⟨x,x.property,congrArg (center X).subtype hxp⟩,1,
      fun h => hx1 (Subtype.ext (congrArg (V p X).subtype h))⟩
  have hlt : m p X * 1 < m p X * Nat.card (V p X) :=
    Nat.mul_lt_mul_of_pos_left Finite.one_lt_card (Nat.card_pos (α := (largest p X).choose))
  rw [mul_one] at hlt
  exact (hlt.trans_le (growth hc ht)).ne he

/-- A noncyclic finite p-group has two independent characters. After choosing
the first, kill a lift of a generator by passing to a maximal subgroup. -/
theorem twoOfNoncyclic {p : ℕ} [hp : Fact p.Prime] (hg : IsPGroup p X) (hn : ¬ IsCyclic X) :
    Two p X := by
  have : Nontrivial X := Nontrivial.of_not_isCyclic hn
  have : Group.IsNilpotent X := hg.isNilpotent
  have hcard : Nat.card (C p) = p := Nat.card_zmod _
  obtain ⟨f,hf⟩ := primeQuotient hg hcard
  obtain ⟨t,ht⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (C p))
  obtain ⟨x,hx⟩ := hf t
  have hne : zpowers x ≠ ⊤ := fun h => hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,h⟩)
  obtain ⟨L,hL,hle⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left hne
  have : L.Normal := NormalizerCondition.normal_of_coatom L Group.normalizerCondition_of_isNilpotent hL
  have : Nontrivial (X ⧸ L) := not_subsingleton_iff_nontrivial.mp
    (fun h => hL.1 (QuotientGroup.subgroup_eq_top_of_subsingleton L h))
  obtain ⟨g,hg'⟩ := primeQuotient (hg.to_quotient L) hcard
  let b := g.comp (QuotientGroup.mk' L)
  have bx : b x = 1 := by
    change g (QuotientGroup.mk' L x) = 1
    rw [show QuotientGroup.mk' L x = 1 from (QuotientGroup.eq_one_iff _).mpr (hle (mem_zpowers _)),
      map_one]
  refine ⟨f.prod b,?_⟩
  rintro ⟨u,v⟩
  obtain ⟨y,hy⟩ := (hg'.comp (QuotientGroup.mk'_surjective L)) v
  have hm : u / f y ∈ zpowers t := by rw [ht]; trivial
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hm
  refine ⟨x ^ k * y,Prod.ext ?_ ?_⟩
  · change f (x ^ k * y) = u
    rw [map_mul,map_zpow,hx,hk,div_mul_cancel]
  · change b (x ^ k * y) = v
    rw [map_mul,map_zpow,bx,one_zpow,one_mul]
    exact hy

/-- Keep exactly those primary projections which can detect the centre. -/
def W (X : Type) [Group X] : Subgroup X where
  carrier := {x | ∀ p : ℕ, p.Prime → p ∣ Nat.card (center X) →
    ∀ (T : Type) [Group T] [Finite T], IsPGroup p T → ∀ f : X →* T, f x = 1}
  one_mem' := fun _ _ _ _ _ _ _ f => map_one f
  mul_mem' := by
    intro x y hx hy p hp hd T _ _ ht f
    rw [map_mul,hx p hp hd T ht f, hy p hp hd T ht f,one_mul]
  inv_mem' := by
    intro x hx p hp hd T _ _ ht f
    rw [map_inv,hx p hp hd T ht f,inv_one]

instance wChar : (W X).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx p hp hd T _ _ ht f
  exact hx p hp hd T ht (f.comp a.toMonoidHom)

theorem dW (X : Type) [Group X] [Finite X] : D X ≤ W X := by
  intro x hx p hp hd T _ _ ht f
  have : Fact p.Prime := ⟨hp⟩
  have hnil := (ht.to_subgroup f.range).isNilpotent
  have h := (dMap f.rangeRestrict f.rangeRestrict_surjective).trans ((dNil _).mp hnil)
  have h1 : f.rangeRestrict x = 1 := (Subgroup.map_eq_bot_iff _).mp h hx
  exact congrArg f.range.subtype h1

theorem wCenter (hc : OnCycle X) (x : X) (hx : x ∈ W X) (hz : x ∈ center X) : x = 1 := by
  classical
  by_contra hn
  obtain ⟨P,_,_,hP,f,hf⟩ := separate hc x hz hn
  obtain ⟨e⟩ := sylPi P
  apply hf
  apply e.symm.map_eq_one_iff.mp
  funext i
  let g := (Pi.evalMonoidHom (fun i : Pr P => ↥(Syl P i)) i).comp (e.symm.toMonoidHom.comp f)
  change g x = 1
  have hi := Nat.prime_of_mem_primeFactors i.property
  have : Fact i.val.Prime := ⟨hi⟩
  have hpg : IsPGroup i.val (Syl P i) := (default : Sylow i P).isPGroup'
  by_contra hne
  have hd : i.val ∣ Nat.card (center X) := (hpg.dvd_orderOf hne).trans
    ((orderOf_map_dvd (g.comp (center X).subtype) (⟨x,hz⟩ : center X)).trans (orderOf_dvd_natCard _))
  exact hne (hx i hi hd _ hpg g)

theorem wZ (hc : OnCycle X) : ∀ x ∈ W X, x ∈ Z X → x = 1 := by
  suffices h : ∀ n, ∀ x ∈ W X, x ∈ Subgroup.upperCentralSeries X n → x = 1 from
    h (highest X).choose
  intro n
  induction n with
  | zero => exact fun _ _ hx => hx
  | succ n ih =>
    intro x hx hz
    apply wCenter hc _ hx
    apply mem_center_iff.mpr
    intro y
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply ih _ _ (Subgroup.mem_upperCentralSeries_succ_iff.mp hz y)
    exact commutator_le_left (W X) ⊤ (commutator_mem_commutator hx (mem_top y))

omit [Finite X] in
theorem wOutside {p : ℕ} [hp : Fact p.Prime] (hd : ¬ p ∣ Nat.card (center X)) :
    Syl X p ≤ W X := by
  intro x hx r hr hrd T _ _ ht f
  have : Fact r.Prime := ⟨hr⟩
  have hne : r ≠ p := fun h => hd (h ▸ hrd)
  obtain ⟨k,hk⟩ := (default : Sylow p X).isPGroup' ⟨x,hx⟩
  have hpow : f x ^ p ^ k = 1 := by
    rw [← map_pow,show x ^ p ^ k = 1 from congrArg (Syl X p).subtype hk,map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (ht.orderOf_coprime (((Nat.coprime_primes hr hp.out).mpr hne).pow_right k) (f x))
    dvd_rfl (orderOf_dvd_of_pow_eq_one hpow))

theorem quotientCyclic (hc : OnCycle X) {p : ℕ} [hp : Fact p.Prime]
    (hg : IsPGroup p Y) (f : X →* Y) (hf : Function.Surjective f)
    (hw : W X ≤ f.ker) (hz : Z X ≤ f.ker) : IsCyclic Y := by
  by_contra hn
  have hd : p ∣ Nat.card (center X) := by
    by_contra h
    let Q := Sylow.mapSurjective hf (default : Sylow p X)
    have htop : (⊤ : Subgroup Y) ≤ Q := (Q.is_maximal' (hg.to_subgroup _) le_top).le
    have : Nontrivial Y := Nontrivial.of_not_isCyclic hn
    obtain ⟨y,hy⟩ := exists_ne (1 : Y)
    obtain ⟨x,hx,rfl⟩ := (show y ∈ (Syl X p).map f from htop (mem_top y))
    exact hy (hw (wOutside h hx))
  obtain ⟨u,hu⟩ := twoOfNoncyclic hg hn
  exact noTwo hc p hp.out hd ⟨u.comp (QuotientGroup.lift (Z X) f hz),
    hu.comp (QuotientGroup.lift_surjective_of_surjective _ f hf hz)⟩

theorem quotientComm (hc : OnCycle X) [Group.IsNilpotent Y]
    (f : X →* Y) (hf : Function.Surjective f) (hw : W X ≤ f.ker) (hz : Z X ≤ f.ker)
    (a b : Y) : a * b = b * a := by
  classical
  obtain ⟨e⟩ := sylPi Y
  apply e.symm.injective
  rw [map_mul,map_mul]
  funext i
  have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let g := (Pi.evalMonoidHom (fun i : Pr Y => ↥(Syl Y i)) i).comp e.symm.toMonoidHom
  have hs : Function.Surjective g := by
    intro t
    refine ⟨e (Pi.mulSingle i t),?_⟩
    change e.symm (e _) i = t
    rw [e.symm_apply_apply,Pi.mulSingle_eq_same]
  have : IsCyclic (Syl Y i) := quotientCyclic hc (default : Sylow i Y).isPGroup'
    (g.comp f) (hs.comp hf)
    (fun x hx => show g (f x) = 1 by rw [MonoidHom.mem_ker.mp (hw hx),map_one])
    (fun x hx => show g (f x) = 1 by rw [MonoidHom.mem_ker.mp (hz hx),map_one])
  exact (inferInstance : IsMulCommutative (Syl Y i)).is_comm.comm _ _

theorem cutoff (hc : OnCycle X) :
    ∃ W : Subgroup X, W.Characteristic ∧ (∀ x ∈ W, x ∈ Z X → x = 1) ∧
      ∀ x y : X, ∃ w ∈ W, q X w = q X ⁅x,y⁆ := by
  let M := W X ⊔ Z X
  let f := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hw : W X ≤ f.ker := fun x hx => (QuotientGroup.eq_one_iff x).mpr (mem_sup_left hx)
  have hz : Z X ≤ f.ker := fun x hx => (QuotientGroup.eq_one_iff x).mpr (mem_sup_right hx)
  have : Group.IsNilpotent (X ⧸ M) := nilImage f hf (fun _ hx => hw (dW X hx))
  refine ⟨W X,inferInstance,wZ hc,?_⟩
  intro x y
  have h : ⁅x,y⁆ ∈ W X ⊔ Z X := by
    apply (QuotientGroup.eq_one_iff _ (N := M)).mp
    change f ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact quotientComm hc f hf hw hz _ _
  obtain ⟨w,h₁,z,h₂,h₃⟩ := mem_sup_of_normal_right.mp h
  exact ⟨w,h₁,by rw [← h₃,map_mul,qone.mpr h₂,mul_one]⟩

section Splitting
variable {N : Subgroup X} [N.Characteristic]

abbrev remQ (N : Subgroup X) [N.Characteristic] := QuotientGroup.mk' N

theorem jointEq (hi : ∀ x ∈ N, x ∈ Z X → x = 1) {x y : X}
    (hq : q X x = q X y) (hn : remQ N x = remQ N y) : x = y := by
  apply div_eq_one.mp
  apply hi
  · apply (QuotientGroup.eq_one_iff _ (N := N)).mp
    change remQ N (x / y) = 1
    rw [map_div,div_eq_one]
    exact hn
  · apply qone.mp
    rw [map_div,div_eq_one]
    exact hq

omit [Finite X] in
theorem remPreserved (a : MulAut X) {x y : X} (h : remQ N x = remQ N y) :
    remQ N (a x) = remQ N (a y) := by
  have hxy : x / y ∈ N := (QuotientGroup.eq_one_iff _).mp
    (show remQ N (x / y) = 1 by rw [map_div,div_eq_one]; exact h)
  have ha : a (x / y) ∈ N := characteristic_iff_le_comap.mp inferInstance a hxy
  rw [← div_eq_one,← map_div,← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ha

/-- On the base act by conjugation, and on the retained primary quotients
act trivially. The commutator condition gives existence of the lift;
injectivity of the pair of projections then gives all its laws. -/
theorem oneLift (hi : ∀ x ∈ N, x ∈ Z X → x = 1)
    (hw : ∀ x y : X, ∃ w ∈ N, q X w = q X ⁅x,y⁆) (b : Base X) :
    ∃ a : MulAut X, (∀ y, q X (a y) = MulAut.conj b (q X y)) ∧
      ∀ y, remQ N (a y) = remQ N y := by
  obtain ⟨x,rfl⟩ := qsurj X b
  have h (y : X) : ∃ z : X, q X z = MulAut.conj (q X x) (q X y) ∧ remQ N z = remQ N y := by
    obtain ⟨w,h₁,h₂⟩ := hw x y
    refine ⟨w*y,?_,?_⟩
    · rw [map_mul,h₂,map_commutatorElement,commutatorElement_def,MulAut.conj_apply,
        inv_mul_cancel_right]
    · rw [map_mul,show remQ N w = 1 from (QuotientGroup.eq_one_iff _).mpr h₁,one_mul]
  choose f hf hg using h
  let t : X →* X :=
    { toFun := f
      map_one' := jointEq hi (by rw [hf,map_one,map_one]) (hg _)
      map_mul' := by
        intro u v
        apply jointEq hi
        · rw [hf,map_mul,map_mul,map_mul,hf,hf]
        · rw [hg,map_mul,map_mul,hg,hg] }
  have inj : Function.Injective t := by
    intro a b hab
    change f a = f b at hab
    apply jointEq hi
    · apply (MulAut.conj (q X x)).injective
      rw [← hf,← hf,hab]
    · rw [← hg a,← hg b,hab]
  exact ⟨MulEquiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩,hf,hg⟩

theorem sectionLift (hc : OnCycle X) (hi : ∀ x ∈ N, x ∈ Z X → x = 1)
    (hw : ∀ x y : X, ∃ w ∈ N, q X w = q X ⁅x,y⁆) :
    ∃ s : Base X →* MulAut X, (∀ b y, q X (s b y) = MulAut.conj b (q X y)) ∧
      ∀ b (a : Z (MulAut X)), Commute (s b) a.val := by
  choose f hf hg using oneLift hi hw
  let s : Base X →* MulAut X :=
    { toFun := f
      map_one' := by
        apply MulEquiv.ext
        intro x
        apply jointEq hi
        · rw [hf,map_one,MulAut.one_apply,MulAut.one_apply]
        · exact hg _ _
      map_mul' := by
        intro b c
        apply MulEquiv.ext
        intro x
        rw [MulAut.mul_apply]
        apply jointEq hi
        · rw [hf,hf,hf,map_mul,MulAut.mul_apply]
        · rw [hg,hg,hg] }
  refine ⟨s,hf,?_⟩
  intro b a
  have ha := (trivialAction hc a.val).mp a.property
  show f b * a.val = a.val * f b
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply,MulAut.mul_apply]
  apply jointEq hi
  · rw [hf,ha,ha,hf]
  · rw [hg,remPreserved a.val (hg b x)]

end Splitting

theorem baseFaithful (X : Type) [Group X] [Finite X] :
    Function.Injective (MulAut.conj : Base X →* MulAut (Base X)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro b hb
  rw [← mem_bot,← baseCenter,mem_center_iff]
  intro y
  exact (mul_inv_eq_iff_eq_mul.mp (show b * y * b⁻¹ = y from DFunLike.congr_fun hb y)).symm

theorem zNil (X : Type) [Group X] [Finite X] : Group.IsNilpotent (Z X) := by
  have h (n : ℕ) (x : Z X) (hx : x.val ∈ Subgroup.upperCentralSeries X n) :
      x ∈ Subgroup.upperCentralSeries (Z X) n := by
    induction n generalizing x with
    | zero => exact mem_bot.mpr (Subtype.ext (mem_bot.mp hx))
    | succ n ih =>
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      exact ih _ (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y.val)
  exact ⟨(highest X).choose,eq_top_iff.mpr fun x _ => h _ x x.property⟩

theorem splitProduct (r : Y →* Base X) (hr : ∀ a, r a = 1 ↔ a ∈ Z Y)
    (s : Base X →* Y) (hs : ∀ k, r (s k) = k) (hcomm : ∀ k (a : Z Y), Commute (s k) a.val) :
    ∃ e : Base X × Z Y ≃* Y, ∀ k z, r (e (k,z)) = k := by
  let f := s.noncommCoprod (Z Y).subtype hcomm
  have proj (k : Base X) (z : Z Y) : r (f (k,z)) = k := by
    change r (s k * (z : Y)) = k
    rw [map_mul,hs,(hr _).mpr z.property,mul_one]
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      rintro ⟨k,z⟩ h
      have hk : k = 1 := by rw [← proj k z,h,map_one]
      change s k * (z : Y) = 1 at h
      rw [hk,map_one,one_mul] at h
      exact Prod.ext hk (Subtype.ext h)
    · intro y
      have hz : (s (r y))⁻¹ * y ∈ Z Y := (hr _).mp (by rw [map_mul,map_inv,hs,inv_mul_cancel])
      exact ⟨(r y,⟨_,hz⟩),mul_inv_cancel_left _ _⟩
  exact ⟨MulEquiv.ofBijective f bij,proj⟩

theorem completeFactor (hc : OnCycle Y) (r : Y →* Base X) (hr : ∀ a, r a = 1 ↔ a ∈ Z Y)
    (e : Base X × Z Y ≃* Y) (he : ∀ k z, r (e (k,z)) = k) :
    IsCompleteGroup (Base X) := by
  obtain ⟨u,_,hu⟩ := action hc
  refine ⟨baseCenter X,?_⟩
  intro a
  let b : MulAut Y := e.symm.trans ((MulEquiv.prodCongr a (MulEquiv.refl (Z Y))).trans e)
  obtain ⟨y,hy⟩ := qsurj Y (u b)
  refine ⟨r y,MulEquiv.ext fun k => ?_⟩
  have h (x : Y) : q Y (b x) = q Y (MulAut.conj y x) := by
    rw [hu,← hy,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have hh (x : Y) : r (b x) = r (MulAut.conj y x) := by
    rw [← div_eq_one,← map_div,hr,← qone,map_div,div_eq_one]
    exact h x
  have hb : b (e (k,1)) = e (a k,1) := by
    change e ((MulEquiv.prodCongr a (MulEquiv.refl (Z Y))) (e.symm (e (k,1)))) = _
    rw [e.symm_apply_apply]
    rfl
  have eq := hh (e (k,1))
  rw [hb,he,MulAut.conj_apply,map_mul,map_mul,map_inv,he] at eq
  exact eq.symm

theorem successor (hc : OnCycle X) : DirectShape (MulAut X) (Base X) (Z (MulAut X)) := by
  obtain ⟨N,hN,hi,hw⟩ := cutoff hc
  obtain ⟨s,hs,hcomm⟩ := sectionLift hc hi hw
  obtain ⟨r,hr,ha⟩ := action hc
  have hrs (k : Base X) : r (s k) = k := by
    apply baseFaithful
    apply MulEquiv.ext
    intro t
    obtain ⟨x,rfl⟩ := qsurj X t
    exact (ha _ _).symm.trans (hs _ _)
  obtain ⟨e,he⟩ := splitProduct r hr s hrs hcomm
  exact ⟨⟨e.symm⟩,completeFactor (autCycle hc) r hr e he,zNil _⟩

end
end NdC

attribute [local instance] NdC.levelGroup

theorem nondirect_false (G : Type) [Group G] (hG : OnCycle G) (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False := by
  have _ := hnil
  obtain ⟨n,hn,⟨e⟩⟩ := hG.2.2
  cases n with
  | zero => omega
  | succ n =>
    have hc := NdC.levelCycle hG n
    have : Finite (NdC.Level G n) := hc.1
    obtain ⟨⟨a⟩,hk,hz⟩ := NdC.successor hc
    exact hnd _ _ ⟨⟨e.symm.trans a⟩,hk,hz⟩

end MO27861Skel
