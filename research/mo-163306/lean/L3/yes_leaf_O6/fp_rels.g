Read("lean/L2/yes_leaf_O6/cand_11.g");;
p:=O6Mark11()[1];;
iso:=IsomorphismFpGroup(p);;
f:=Range(iso);;
Print("gens ",Length(FreeGeneratorsOfFpGroup(f)),"\n");
for r in RelatorsOfFpGroup(f) do Print(r,"\n"); od;
QUIT;
