
theorem shear_comm (f : Y →* Y) (hf : ∀ x, f x ∈ center Y) (τ : MulAut Y)
    (hτ : ∀ x, τ x = x * f x) (y : Y) : Commute τ (MulAut.conj y) := by
  show τ * MulAut.conj y = MulAut.conj y * τ
  apply MulEquiv.ext
  intro w
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, hτ, hτ,
    map_mul, map_mul, map_inv]
  have c1 := Subgroup.mem_center_iff.mp (hf y)
  have c2 := Subgroup.mem_center_iff.mp (hf w)
  rw [show f y * f w * (f y)⁻¹ = f w by rw [← c1 (f w), mul_inv_cancel_right],
    mul_assoc (y * w), c2 y⁻¹]
  simp only [mul_assoc]

theorem tau_exists (l : Y →* C2) (z : Y) (hzc : z ∈ center Y) (hzz : z * z = 1)
    (hlz : l z = 1) :
    ∃ τ : MulAut Y, τ * τ = 1 ∧ (∀ x, l x = 1 → τ x = x) ∧
      (∀ x, l x = Multiplicative.ofAdd 1 → τ x = x * z) ∧
      ∀ y, Commute τ (MulAut.conj y) := by
  let f : Y →* Y := (c2pow z hzz).comp l
  have hf : ∀ x, f x ∈ center Y := fun x => (center Y).pow_mem hzc _
  have hff : ∀ x, f (f x) = 1 := by
    intro x
    show c2pow z hzz (l (z ^ _)) = 1
    rw [map_pow, hlz, one_pow, map_one]
  have ht : ∀ x, f x ^ 2 = 1 := by
    intro x
    show c2pow z hzz (l x) ^ 2 = 1
    rw [sq, ← map_mul, c2_sq, map_one]
  obtain ⟨τ, h2, hτ⟩ := shear (p := 2) f hf hff ht
  refine ⟨τ, by rw [← sq, h2], fun x hx => ?_, fun x hx => ?_, fun y => shear_comm f hf τ hτ y⟩
  · rw [hτ]
    show x * c2pow z hzz (l x) = x
    rw [hx, map_one, mul_one]
  · rw [hτ]
    show x * c2pow z hzz (l x) = x * z
    rw [hx, c2pow_gen]

theorem strict_of_tau [Finite K] [Finite Y] (heven : Even (Nat.card (Abelianization K)))
    (τ : MulAut Y) (hτ : τ * τ = 1) (hfix : ∀ x ∈ center Y, τ x = x)
    (hcomm : ∀ y, Commute τ (MulAut.conj y)) (hout : ∀ y, τ ≠ MulAut.conj y) :
    eaSize Y < eaSize (Next K Y) := by
  obtain ⟨χ, hχ⟩ := chi_exists heven
  obtain ⟨E, hE, hc⟩ := ea_spec (X := Y)
  have h := crit χ hχ E hE τ hτ (fun x _ hx => hfix x hx) (fun x _ => hcomm x)
    (fun x _ => hout x)
  have := ea_pos (X := Y)
  omega

theorem char_exists [Finite Y] (hY : IsPGroup 2 Y) (H : Subgroup Y) (hH : H ≠ ⊤) :
    ∃ l : Y →* C2, Function.Surjective l ∧ ∀ h ∈ H, l h = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain hc | ⟨N, hN, hle⟩ := eq_top_or_exists_le_coatom H
  · exact absurd hc hH
  have : Group.IsNilpotent Y := hY.isNilpotent
  have : N.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom N hN
  have : Nontrivial (Y ⧸ N) := not_subsingleton_iff_nontrivial.mp
    (fun h => hN.1 (QuotientGroup.subgroup_eq_top_of_subsingleton _ h))
  obtain ⟨f, hf⟩ := primeQuotient (hY.to_quotient N) c2_card
  refine ⟨f.comp (QuotientGroup.mk' N), hf.comp (QuotientGroup.mk'_surjective N),
    fun h hh => ?_⟩
  show f (QuotientGroup.mk h) = 1
  rw [(QuotientGroup.eq_one_iff h).mpr (hle hh), map_one]

theorem normal_center_inv [Finite Y] (hY : IsPGroup 2 Y) (N : Subgroup Y) [N.Normal]
    (hN : N ≠ ⊥) : ∃ z ∈ N, z ≠ 1 ∧ z * z = 1 ∧ z ∈ center Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  obtain ⟨n, hn0, hn⟩ := (hY.to_subgroup N).nontrivial_iff_card.mp hNt
  have hdvd : 2 ∣ Nat.card N := hn ▸ dvd_pow_self 2 hn0.ne'
  have hfix1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct Y) N := fun g => smul_one g
  obtain ⟨b, hb, hne⟩ := (hY.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd hfix1
  have hbc : (b : Y) ∈ center Y := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg Subtype.val (hb (ConjAct.toConjAct g))
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  let S := N ⊓ center Y
  have hS : S ≠ ⊥ := by
    intro h
    have hbS : (b : Y) ∈ S := ⟨b.2, hbc⟩
    rw [h, Subgroup.mem_bot] at hbS
    exact hne (Subtype.ext hbS.symm)
  have hSt : Nontrivial S := (Subgroup.nontrivial_iff_ne_bot S).mpr hS
  obtain ⟨m, hm0, hm⟩ := (hY.to_subgroup S).nontrivial_iff_card.mp hSt
  have hdvd' : 2 ∣ Nat.card S := hm ▸ dvd_pow_self 2 hm0.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := S) 2 hdvd'
  have hzz : z * z = 1 := by rw [← sq, ← hz, pow_orderOf_eq_one]
  refine ⟨z, z.2.1, fun h => ?_, congrArg Subtype.val hzz, z.2.2⟩
  have : z = 1 := Subtype.ext h
  rw [this, orderOf_one] at hz
  omega
