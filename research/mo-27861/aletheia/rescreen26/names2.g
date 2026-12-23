Print(Filtered(NamesGVars(),x->Length(x)<50 and PositionSublist(x,"Abelian")<>fail and (PositionSublist(x,"Subgroup")<>fail or PositionSublist(x,"Rank")<>fail)),"\n");
QUIT;
