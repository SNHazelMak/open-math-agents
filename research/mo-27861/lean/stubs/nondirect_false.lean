example : ∀ (G : Type) [Group G], MO27861Skel.OnCycle G → ¬ Group.IsNilpotent G →
    (∀ (K N : Type) [Group K] [Group N], ¬ MO27861Skel.DirectShape G K N) → False :=
  @MO27861Skel.nondirect_false
