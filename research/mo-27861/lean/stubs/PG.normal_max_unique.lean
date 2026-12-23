example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → MO27861Skel.PG.Edge p P →
    MO27861Skel.PG.SLeFrat p P → ∀ (M B : Subgroup P), MO27861Skel.PG.IsNormalMax p M →
    MO27861Skel.PG.IsNormalMax p B →
    (p < MO27861Skel.PG.sCard p P ∨ M < Subgroup.centralizer (M : Set P)) → B = M :=
  @MO27861Skel.PG.normal_max_unique