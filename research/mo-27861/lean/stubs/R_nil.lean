example : ∀ (G : Type) [Group G], MO27861Skel.OnCycle G → Group.IsNilpotent G →
    (∀ p : ℕ, p.Prime → ¬ IsPGroup p G) →
    ∃ (p : ℕ) (H : Type) (_ : Group H), p.Prime ∧ MO27861Skel.OnCycle H ∧ IsPGroup p H :=
  @MO27861Skel.R_nil
