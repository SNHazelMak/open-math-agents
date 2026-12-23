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

end MO27861Skel
