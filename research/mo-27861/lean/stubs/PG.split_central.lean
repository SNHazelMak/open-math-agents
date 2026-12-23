example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P → ∀ {z : P},
    z ∈ Subgroup.center P → z ^ p = 1 → z ∉ frattini P →
    ∃ H : Subgroup P, Nonempty (P ≃* H × Subgroup.zpowers z) :=
  @MO27861Skel.PG.split_central
