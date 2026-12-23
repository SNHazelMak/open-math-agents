example : ∀ {X : Type} [Group X] [Finite X], IsMulCommutative X → ¬ IsCyclic X →
    ¬ IsMulCommutative (MulAut X) :=
  @MO27861Skel.PG.aut_noncomm
