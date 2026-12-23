example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P →
    IsPGroup p (MulAut P) → ¬ IsCyclic P → MO27861Skel.PG.ZElem p P →
    MO27861Skel.PG.ZElem p (MulAut P) :=
  @MO27861Skel.PG.center_elem_step