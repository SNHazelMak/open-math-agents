LoadPackage("smallgrp");
for id in [[8,3],[8,4],[16,4],[32,2],[32,9],[32,10],[32,13]] do G:=SmallGroup(id[1],id[2]); Print(id," rankP=",RankPGroup(G)," minGen=",Length(MinimalGeneratingSet(G)),"\n"); od;
QUIT;
