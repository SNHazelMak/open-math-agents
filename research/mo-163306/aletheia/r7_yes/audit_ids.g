SizeScreen([4000, 24]);
LoadPackage("smallgrp");
for id in [1121, 2221, 2327] do
  D := SmallGroup(128, id);
  Print("id=", id, " abelian=", IsAbelian(D), " rank=", RankPGroup(D),
        " |Aut|=", Size(AutomorphismGroup(D)), "\n");
od;
Print("IDSDONE\n");
QUIT;
