example : ∀ (G K N : Type) [Group G] [Group K] [Group N], MO27861Skel.OnCycle G →
    MO27861Skel.DirectShape G K N → Even (Nat.card (Abelianization K)) → False :=
  @MO27861Skel.L_twist
