example : ∀ (G K N : Type) [Group G] [Group K] [Group N], MO27861Skel.OnCycle G →
    MO27861Skel.DirectShape G K N → Odd (Nat.card (Abelianization K)) →
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ MO27861Skel.OnCycle H ∧ IsPGroup p H :=
  @MO27861Skel.R_direct
