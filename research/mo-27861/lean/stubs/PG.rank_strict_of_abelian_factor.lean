example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P] (H B : Type) [Group H] [Group B] [Finite H]
    [Finite B] [Nontrivial B], p.Prime → IsPGroup p P → IsPGroup p (MulAut P) →
    ¬ IsMulCommutative P → (P ≃* H × B) → (∀ x y : B, x * y = y * x) →
    MO27861Skel.PG.eaRank p P < MO27861Skel.PG.eaRank p (MulAut P) :=
  @MO27861Skel.PG.rank_strict_of_abelian_factor