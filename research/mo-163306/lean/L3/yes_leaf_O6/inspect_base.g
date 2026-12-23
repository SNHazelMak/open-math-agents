SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
Read("lean/L2/yes_leaf_O6/cand_11.g");;
x:=O6Mark11();;
v:=List([x[2],x[3]],EvInv);;
Print("MN mismatches ",Filtered([1..14],i->v[1][i]<>v[2][i]),"\n");
Print("M ",v[1],"\n");
Print("N ",v[2],"\n");
Print("G exact ",List(x[4],h->[IsomorphismGroups(ClosureGroup(x[3],h),ClosureGroup(x[3],x[4][1]))<>fail,
  EvMatch(EvInv(ClosureGroup(x[3],h)),EvInv(ClosureGroup(x[3],x[4][1])))]),"\n");
QUIT;
