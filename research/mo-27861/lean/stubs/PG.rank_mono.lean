example : ∀ (p : ℕ) (P : Type) [Group P] [Finite P], p.Prime → IsPGroup p P →
    IsPGroup p (MulAut P) → ¬ IsMulCommutative P →
    MO27861Skel.PG.eaRank p P ≤ MO27861Skel.PG.eaRank p (MulAut P) :=
  @MO27861Skel.PG.rank_mono