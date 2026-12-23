
theorem center_left {y : Next K P} (hy : y ∈ center (Next K P)) (β : MulAut P) :
    action K P β y.left = y.left := by
  have h := congrArg SemidirectProduct.left
    (Subgroup.mem_center_iff.mp hy (SemidirectProduct.inr β))
  simpa [SemidirectProduct.mul_left] using h

theorem center_right {y : Next K P} (hy : y ∈ center (Next K P)) :
    y.right ∈ center (MulAut P) := by
  rw [Subgroup.mem_center_iff]
  intro β
  have h := congrArg SemidirectProduct.right
    (Subgroup.mem_center_iff.mp hy (SemidirectProduct.inr β))
  simpa [SemidirectProduct.mul_right] using h

theorem inl_central (hall : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m)
    (m : Shear K P) : (SemidirectProduct.inl m : Next K P) ∈ center (Next K P) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    simp [hall, mul_comm]
  · simp [SemidirectProduct.mul_right]

def fixL (K P : Type) [Group K] [Group P] : Subgroup (Next K P) where
  carrier := {y | ∀ β, action K P β y.left = y.left}
  one_mem' := fun β => map_one _
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro β
    rw [SemidirectProduct.mul_left, hb a.right, map_mul, ha β, hb β]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro β
    rw [SemidirectProduct.inv_left, map_inv (action K P a.right⁻¹), ha, map_inv, ha]

theorem ush_sq (χ : K →* C2) (z : X) (hz : z ∈ center X) (hzz : z * z = 1) :
    ush χ z hz hzz * ush χ z hz hzz = 1 :=
  MonoidHom.ext fun k => Subtype.ext (by
    rw [MonoidHom.mul_apply, Subgroup.coe_mul, ush_apply, ← (Commute.refl z).mul_pow, hzz,
      one_pow, MonoidHom.one_apply, Subgroup.coe_one])

theorem conj_map (r : MulAut P) (p : P) :
    MulAut.conj (r p) = r * MulAut.conj p * r⁻¹ := by
  ext w
  simp [MulAut.mul_apply, map_mul, map_inv]

theorem strict_case1 [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (hc : ¬ ∀ (β : MulAut P) (m : Shear K P), action K P β m = m) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  have hH : fixL K P ≠ ⊤ := by
    intro h
    apply hc
    intro β m
    have : (SemidirectProduct.inl m : Next K P) ∈ fixL K P := h ▸ Subgroup.mem_top _
    exact this β
  obtain ⟨l, hl, hlH⟩ := char_exists hQ _ hH
  let N := (SemidirectProduct.inr.comp MulAut.conj : P →* Next K P).range
  have hNn : N.Normal := by
    constructor
    rintro _ ⟨p, rfl⟩ g
    refine ⟨g.right p, ?_⟩
    have e1 : (SemidirectProduct.inr (MulAut.conj (g.right p)) : Next K P) =
        SemidirectProduct.inl g.left * SemidirectProduct.inr (MulAut.conj (g.right p)) *
          SemidirectProduct.inl g.left⁻¹ := by
      rw [(comm_inl_inr _ g.left (action_conj _ _)).eq, map_inv, mul_inv_cancel_right]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, conj_map]
    conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  have hN : N ≠ ⊥ := by
    obtain ⟨a, b, hab⟩ := h1
    intro h
    have hm : (SemidirectProduct.inr.comp MulAut.conj : P →* Next K P) a ∈ N := ⟨a, rfl⟩
    rw [h, Subgroup.mem_bot, MonoidHom.comp_apply] at hm
    have h2 : MulAut.conj a = 1 := SemidirectProduct.inr_injective (hm.trans (map_one _).symm)
    apply hab
    have := DFunLike.congr_fun h2 b
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this
  obtain ⟨z, hzN, hz1, hzz, hzc⟩ := normal_center_inv hQ N hN
  have hlz : l z = 1 := hlH z (fun β => center_left hzc β)
  obtain ⟨τ, hτ, hfix, hgen, hcomm⟩ := tau_exists l z hzc hzz hlz
  refine strict_of_tau heven τ hτ (fun x hx => hfix x (hlH x (fun β => center_left hx β)))
    hcomm ?_
  intro y hy
  obtain ⟨w, hw⟩ := hl (Multiplicative.ofAdd 1)
  have hinr : l (SemidirectProduct.inr w.right) = 1 := hlH _ (fun β => map_one _)
  have hw' : l (SemidirectProduct.inl w.left) = Multiplicative.ofAdd 1 := by
    have := congrArg l (SemidirectProduct.inl_left_mul_inr_right w)
    rw [map_mul, hinr, mul_one, hw] at this
    exact this
  have key := hgen _ hw'
  rw [hy] at key
  have hr := congrArg SemidirectProduct.right key
  obtain ⟨p, rfl⟩ := hzN
  simp [MulAut.conj_apply, SemidirectProduct.mul_right] at hr
  apply hz1
  rw [MonoidHom.comp_apply, ← hr, map_one]

theorem strict_case2 [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a)
    (hall : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := (center (MulAut P)).comap (SemidirectProduct.rightHom : Next K P →* MulAut P)
  have hH : H ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := h2
    apply hab
    have hb : b ∈ H := h.symm ▸ Subgroup.mem_top b
    have hb' : b.right ∈ center (MulAut P) := hb
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, hall, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
      exact Subgroup.mem_center_iff.mp hb' a.right
  obtain ⟨l, hl, hlH⟩ := char_exists hQ H hH
  have hinl : ∀ m : Shear K P, l (SemidirectProduct.inl m) = 1 :=
    fun m => hlH _ (show (1 : MulAut P) ∈ center (MulAut P) from one_mem _)
  obtain ⟨w, hw⟩ := hl (Multiplicative.ofAdd 1)
  have hw' : l (SemidirectProduct.inr w.right) = Multiplicative.ofAdd 1 := by
    have := congrArg l (SemidirectProduct.inl_left_mul_inr_right w)
    rw [map_mul, hinl, one_mul, hw] at this
    exact this
  obtain ⟨χ, hχ⟩ := chi_exists heven
  have hPn : Nontrivial P := by
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨⟨a * b, b * a, hab⟩⟩
  have hZ := hP.center_nontrivial
  obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup (center P)).nontrivial_iff_card.mp hZ
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := center P) 2
    (hn ▸ dvd_pow_self 2 hn0.ne')
  have hcc : (c : P) * c = 1 := by
    have : c * c = 1 := by rw [← sq, ← hc, pow_orderOf_eq_one]
    exact congrArg Subtype.val this
  have hc1 : (c : P) ≠ 1 := by
    intro h
    have : c = 1 := Subtype.ext h
    rw [this, orderOf_one] at hc
    omega
  have hm0 := ush_ne_one χ hχ (c : P) c.2 hcc hc1
  have hzc := inl_central hall (ush χ (c : P) c.2 hcc)
  have hzz : (SemidirectProduct.inl (ush χ (c : P) c.2 hcc) : Next K P) *
      SemidirectProduct.inl (ush χ (c : P) c.2 hcc) = 1 := by
    rw [← map_mul, ush_sq, map_one]
  obtain ⟨τ, hτ, hfix, hgen, hcomm⟩ := tau_exists l _ hzc hzz (hinl _)
  refine strict_of_tau heven τ hτ (fun x hx => hfix x (hlH x (center_right hx))) hcomm ?_
  intro y hy
  have key := hgen _ hw'
  rw [hy] at key
  have hl' := congrArg SemidirectProduct.left key
  have hsymm : ∀ (r : MulAut P) (m : Shear K P), (action K P r).symm m = m :=
    fun r m => by rw [MulEquiv.symm_apply_eq, hall]
  simp [MulAut.conj_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left, hall, hsymm] at hl'
  exact hm0 hl'.symm

theorem strict [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := by
  by_cases hc : ∀ (β : MulAut P) (m : Shear K P), action K P β m = m
  · exact strict_case2 heven hP hQ h1 h2 hc
  · exact strict_case1 heven hQ h1 hc
