example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → MO27861Skel.PG.Edge p P →
    MO27861Skel.PG.Edge p (MulAut P) → MO27861Skel.PG.SLeFrat p P →
    MO27861Skel.PG.SLeFrat p (MulAut P) → MO27861Skel.PG.ZElem p P →
    MO27861Skel.PG.ZElem p (MulAut P) → p < Nat.card (Subgroup.center P) →
    ∀ (M : Subgroup P), MO27861Skel.PG.IsNormalMax p M →
    (∀ B : Subgroup P, MO27861Skel.PG.IsNormalMax p B → B = M) →
    M < Subgroup.centralizer (M : Set P) → Nat.card (MulAut P) = Nat.card P →
    p < Nat.card (Subgroup.center (MulAut P)) :=
  @MO27861Skel.PG.jordan_center