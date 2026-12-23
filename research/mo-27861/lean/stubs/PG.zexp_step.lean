example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P →
    IsPGroup p (MulAut P) → ¬ IsCyclic P →
    MO27861Skel.PG.zExp (MulAut P) ≤ MO27861Skel.PG.zExp P ∧
      (IsMulCommutative P → MO27861Skel.PG.zExp (MulAut P) < MO27861Skel.PG.zExp P) :=
  @MO27861Skel.PG.zexp_step