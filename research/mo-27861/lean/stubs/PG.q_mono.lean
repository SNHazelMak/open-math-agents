example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → MO27861Skel.PG.Edge p P →
    MO27861Skel.PG.SLeFrat p P →
    MO27861Skel.PG.qInv p (MulAut P) ≤ MO27861Skel.PG.qInv p P - 1 :=
  @MO27861Skel.PG.q_mono