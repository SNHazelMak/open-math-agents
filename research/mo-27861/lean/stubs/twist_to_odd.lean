example : ∀ (G K N : Type) [Group G] [Group K] [Group N], MO27861Skel.OnCycle G →
    MO27861Skel.DirectShape G K N → Even (Nat.card (Abelianization K)) →
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ p ≠ 2 ∧ MO27861Skel.OnCycle H ∧ IsPGroup p H :=
  @MO27861Skel.twist_to_odd
