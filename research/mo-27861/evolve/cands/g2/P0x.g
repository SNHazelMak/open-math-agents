LoadPackage("autpgrp");
G:=SmallGroup(729,94);
Print(StructureDescription(G),"\n", AbelianInvariants(Centre(G)), " ", AbelianInvariants(G)," ", IdGroup(DerivedSubgroup(G)),"\n");
A:=AutomorphismGroup(G); P:=Image(IsomorphismPermGroup(A));
Print(IdGroup(P), " ", StructureDescription(P),"\n");
for i in [90..95] do Print(i," ",StructureDescription(SmallGroup(729,i)),"\n"); od;
QUIT;
