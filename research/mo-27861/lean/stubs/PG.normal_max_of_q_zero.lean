example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P →
    MO27861Skel.PG.qInv p P = 0 → ∃ M : Subgroup P, MO27861Skel.PG.IsNormalMax p M :=
  @MO27861Skel.PG.normal_max_of_q_zero
