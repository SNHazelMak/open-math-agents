Print(Filtered(NamesGVars(), n -> PositionSublist(n, "Rank") <> fail), "\n");
Print(Filtered(NamesGVars(), n -> PositionSublist(n, "Abelian") <> fail
                                 and PositionSublist(n, "Max") <> fail), "\n");
Print(Filtered(NamesGVars(), n -> PositionSublist(n, "Elementar") <> fail), "\n");
QUIT_GAP(0);
