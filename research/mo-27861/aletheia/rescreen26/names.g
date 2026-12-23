LoadPackage("autpgrp");
Print(Filtered(NamesGVars(),x->Length(x)<30 and (PositionSublist(x,"Rank")<>fail or PositionSublist(x,"Elementary")<>fail)),"\n");
for G in [CyclicGroup(2),SmallGroup(8,3),SmallGroup(32,2),ElementaryAbelianGroup(64)] do Print(IdGroup(G)," RankP=",RankPGroup(G),"\n"); od;
QUIT;
