example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → MO27861Skel.PG.Edge p P →
    MO27861Skel.PG.SLeFrat p P → Nat.card (Subgroup.center P) ≤ p →
    Nat.card (MulAut P) = Nat.card P → IsEmpty (MulAut P ≃* P) →
    p < Nat.card (Subgroup.center (MulAut P)) :=
  @MO27861Skel.PG.muller_r1