example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → MO27861Skel.PG.Edge p P →
    MO27861Skel.PG.Edge p (MulAut P) → MO27861Skel.PG.SLeFrat p P →
    MO27861Skel.PG.SLeFrat p (MulAut P) → MO27861Skel.PG.BigCent p P →
    MO27861Skel.PG.BigCent p (MulAut P) → MO27861Skel.PG.UniqAbove p P →
    MO27861Skel.PG.UniqAbove p (MulAut P) → False :=
  @MO27861Skel.PG.big_contra