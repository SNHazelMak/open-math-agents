
theorem ea_map [Finite X] [Finite Y] (f : X →* Y) (hf : Function.Injective f) :
    eaSize X ≤ eaSize Y := sorry
theorem ea_pos [Finite X] : 1 ≤ eaSize X := sorry
theorem ea_prod [Finite X] [Finite Y] : eaSize (X × Y) = eaSize X * eaSize Y := sorry
theorem ea_odd [Finite X] (h : Odd (Nat.card X)) : eaSize X = 1 := sorry
theorem ea_even [Finite X] (h : ¬ Odd (Nat.card X)) : 2 ≤ eaSize X := sorry

theorem weak [Finite K] [Finite X] (heven : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) := sorry
theorem strict [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := sorry
theorem abelian_fixed [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hab : ∀ a b : P, a * b = b * a) (hQ : IsPGroup 2 (Next K P))
    (hle : eaSize (Next K P) ≤ eaSize P) : Nonempty (Next K P ≃* P) := sorry
theorem nextEmb (X Y : Type) [Group X] [Group Y] :
    ∃ f : Next K Y →* Next K (X × Y), Function.Injective f := sorry
theorem split [Finite K] [Finite P] [Finite T] (cop : (Nat.card P).Coprime (Nat.card T)) :
    Nonempty (Next K (P × T) ≃* Next K P × Next K T) := sorry
theorem nextCongr (e : X ≃* Y) : Nonempty (Next K X ≃* Next K Y) := sorry
theorem untwist_odd [Finite K] [Finite T] (ho : Odd (Nat.card T))
    (h : Group.IsNilpotent (Next K (Next K T))) : Nonempty (Next K T ≃* MulAut T) := sorry
theorem next_two [Finite K] [Finite P] (hP : IsPGroup 2 P) (h : Group.IsNilpotent (Next K P)) :
    IsPGroup 2 (Next K P) := sorry
theorem bin_extract {X₁ Y₁ X₂ Y₂ : Type} [Group X₁] [Group Y₁] [Group X₂] [Group Y₂]
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂] (e : X₁ × Y₁ ≃* X₂ × Y₂)
    (c₁ : (Nat.card X₂).Coprime (Nat.card Y₁)) (c₂ : (Nat.card X₁).Coprime (Nat.card Y₂)) :
    Nonempty (Y₁ ≃* Y₂) := sorry
theorem decomp [Finite X] (hn : Group.IsNilpotent X) :
    ∃ (P T : Type) (_ : Group P) (_ : Group T), Finite P ∧ Finite T ∧ IsPGroup 2 P ∧
      Odd (Nat.card T) ∧ Nonempty (X ≃* P × T) := sorry
theorem nil_case' (hn : Group.IsNilpotent X) (hc : OnCycle X) :
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ∣ Nat.card X ∧ OnCycle H ∧
      IsPGroup p H := sorry
theorem cop2 [Finite P] (hP : IsPGroup 2 P) (hT : Odd (Nat.card T)) :
    (Nat.card P).Coprime (Nat.card T) := sorry
