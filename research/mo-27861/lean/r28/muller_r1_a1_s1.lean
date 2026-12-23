import Mathlib

namespace MullerScratch
open Subgroup

variable {p : ℕ} {P : Type} [Group P]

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

end MullerScratch
