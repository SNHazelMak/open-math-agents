
theorem weak [Finite K] [Finite X] (heven : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X) := sorry
theorem strict [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hQ : IsPGroup 2 (Next K P)) (h1 : ∃ a b : P, a * b ≠ b * a)
    (h2 : ∃ a b : Next K P, a * b ≠ b * a) :
    eaSize (Next K P) < eaSize (Next K (Next K P)) := sorry
theorem abelian_fixed [Finite K] [Finite P] (heven : Even (Nat.card (Abelianization K)))
    (hP : IsPGroup 2 P) (hab : ∀ a b : P, a * b = b * a) (hQ : IsPGroup 2 (Next K P))
    (hle : eaSize (Next K P) ≤ eaSize P) : Nonempty (Next K P ≃* P) := sorry
