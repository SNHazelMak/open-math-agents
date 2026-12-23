example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P →
    ¬ IsMulCommutative P → Nat.card (Subgroup.center P) ≤ p → Nat.card P ≤ Nat.card (MulAut P) :=
  @MO27861Skel.PG.gaschutz_order