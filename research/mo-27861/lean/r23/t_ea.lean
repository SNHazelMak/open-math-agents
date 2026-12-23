
theorem isEl_bot : IsEl (⊥ : Subgroup X) := by
  intro x hx
  rw [Subgroup.mem_bot.mp hx, one_mul]

theorem ea_bdd [Finite X] : BddAbove {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n} :=
  ⟨Nat.card X, by rintro n ⟨H, -, rfl⟩; exact Subgroup.card_le_card_group H⟩

theorem le_ea [Finite X] (H : Subgroup X) (hH : IsEl H) : Nat.card H ≤ eaSize X :=
  le_csSup ea_bdd ⟨H, hH, rfl⟩

theorem ea_spec [Finite X] : ∃ H : Subgroup X, IsEl H ∧ Nat.card H = eaSize X :=
  Nat.sSup_mem (s := {n | ∃ H : Subgroup X, IsEl H ∧ Nat.card H = n})
    ⟨1, ⊥, isEl_bot, Subgroup.card_bot⟩ ea_bdd

theorem el_of_isEl {H : Subgroup X} (hH : IsEl H) (a : H) : a * a = 1 :=
  Subtype.ext (hH a a.2)

theorem le_ea_hom [Finite Y] {A : Type} [Group A] (hA : ∀ a : A, a * a = 1) (f : A →* Y)
    (hf : Function.Injective f) : Nat.card A ≤ eaSize Y := by
  rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
  apply le_ea
  rintro _ ⟨a, rfl⟩
  rw [← map_mul, hA, map_one]

theorem ea_map [Finite X] [Finite Y] (f : X →* Y) (hf : Function.Injective f) :
    eaSize X ≤ eaSize Y := by
  obtain ⟨H, hH, hc⟩ := ea_spec (X := X)
  rw [← hc]
  exact le_ea_hom (el_of_isEl hH) (f.comp H.subtype) (hf.comp Subtype.val_injective)

theorem ea_congr [Finite X] [Finite Y] (e : X ≃* Y) : eaSize X = eaSize Y :=
  le_antisymm (ea_map e.toMonoidHom e.injective) (ea_map e.symm.toMonoidHom e.symm.injective)

theorem ea_pos [Finite X] : 1 ≤ eaSize X := by
  have h := le_ea (⊥ : Subgroup X) isEl_bot
  rwa [Subgroup.card_bot] at h

theorem ea_prod [Finite X] [Finite Y] : eaSize (X × Y) = eaSize X * eaSize Y := by
  apply le_antisymm
  · obtain ⟨E, hE, hc⟩ := ea_spec (X := X × Y)
    rw [← hc]
    let φ : E →* X := (MonoidHom.fst X Y).comp E.subtype
    have h1 : Nat.card E = Nat.card φ.ker * Nat.card φ.range := by
      rw [← Subgroup.index_ker, Subgroup.card_mul_index]
    have h2 : Nat.card φ.range ≤ eaSize X := by
      apply le_ea
      rintro _ ⟨a, rfl⟩
      rw [← map_mul, el_of_isEl hE, map_one]
    let ψ : φ.ker →* Y := (MonoidHom.snd X Y).comp (E.subtype.comp φ.ker.subtype)
    have hψ : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro k hk
      have hk' : φ k = 1 := k.2
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hk' hk
    have h3 : Nat.card φ.ker ≤ eaSize Y :=
      le_ea_hom (fun a => Subtype.ext (el_of_isEl hE a)) ψ hψ
    rw [h1, mul_comm]
    exact Nat.mul_le_mul h2 h3
  · obtain ⟨A, hA, ha⟩ := ea_spec (X := X)
    obtain ⟨B, hB, hb⟩ := ea_spec (X := Y)
    rw [← ha, ← hb, ← Nat.card_prod]
    refine le_ea_hom (fun a => Prod.ext (el_of_isEl hA a.1) (el_of_isEl hB a.2))
      (MonoidHom.prodMap A.subtype B.subtype) ?_
    intro a b h
    exact Prod.ext (Subtype.val_injective (congrArg Prod.fst h))
      (Subtype.val_injective (congrArg Prod.snd h))

theorem ea_odd [Finite X] (h : Odd (Nat.card X)) : eaSize X = 1 := by
  apply le_antisymm _ ea_pos
  obtain ⟨E, hE, hc⟩ := ea_spec (X := X)
  rw [← hc]
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    ((Subgroup.one_lt_card_iff_ne_bot E).mp hlt)
  have ha' : (a : X) ≠ 1 := fun h' => ha (Subtype.ext h')
  have ho : orderOf (a : X) = 2 := orderOf_eq_prime (by rw [sq]; exact hE a a.2) ha'
  have hd := orderOf_dvd_natCard (a : X)
  rw [ho] at hd
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

theorem ea_even [Finite X] (h : ¬ Odd (Nat.card X)) : 2 ≤ eaSize X := by
  have hd : 2 ∣ Nat.card X := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h2 : Nat.card (zpowers x) = 2 := by rw [Nat.card_zpowers, hx]
  rw [← h2]
  apply le_ea
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_add, ← two_mul, zpow_mul, zpow_two, ← sq, ← hx, pow_orderOf_eq_one, one_zpow]

omit [Group T] in
theorem cop2 [Finite P] (hP : IsPGroup 2 P) (hT : Odd (Nat.card T)) :
    (Nat.card P).Coprime (Nat.card T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  rw [ha]
  exact Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hT)

theorem coord_triv {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [Finite B]
    [Finite C] (f : A × B →* C × D) (cop : (Nat.card C).Coprime (Nat.card B)) (y : B) :
    (f (1, y)).1 = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_natCard _)
  exact (orderOf_map_dvd ((MonoidHom.fst C D).comp (f.comp (MonoidHom.inr A B))) y).trans
    (orderOf_dvd_natCard y)

theorem bin_extract {X₁ Y₁ X₂ Y₂ : Type} [Group X₁] [Group Y₁] [Group X₂] [Group Y₂]
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂] (e : X₁ × Y₁ ≃* X₂ × Y₂)
    (c₁ : (Nat.card X₂).Coprime (Nat.card Y₁)) (c₂ : (Nat.card X₁).Coprime (Nat.card Y₂)) :
    Nonempty (Y₁ ≃* Y₂) := by
  have inj : ∀ {A B C D : Type} [Group A] [Group B] [Group C] [Group D] [Finite B] [Finite C]
      (f : A × B ≃* C × D), (Nat.card C).Coprime (Nat.card B) →
      Function.Injective ((MonoidHom.snd C D).comp (f.toMonoidHom.comp (MonoidHom.inr A B))) := by
    intro A B C D _ _ _ _ _ _ f cop
    rw [injective_iff_map_eq_one]
    intro y hy
    have h1 := coord_triv f.toMonoidHom cop y
    have h2 : f (1, y) = f 1 := by rw [map_one]; exact Prod.ext h1 hy
    exact congrArg Prod.snd (f.injective h2)
  have i₁ := inj e c₁
  have i₂ := inj e.symm c₂
  have hc := le_antisymm (Nat.card_le_card_of_injective _ i₁) (Nat.card_le_card_of_injective _ i₂)
  exact ⟨MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr ⟨i₁, hc⟩)⟩
