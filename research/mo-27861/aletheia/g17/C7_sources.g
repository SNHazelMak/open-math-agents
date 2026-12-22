for n in [128,256] do
  good:=[];
  for i in [1..NumberSmallGroups(n)] do
    P:=SmallGroup(n,i); z:=Centre(P);
    if NilpotencyClassOfGroup(P)>=3 and IsCyclic(z) and Exponent(z)>=8 then
      Add(good,[i,AbelianInvariants(P/DerivedSubgroup(P)),NilpotencyClassOfGroup(P),Size(z),
                AbelianInvariants(z),StructureDescription(P/z)]);
    fi;
  od;
  Print("SOURCES ",n," ",Length(good),"\n");
  for x in good do Print("SOURCE ",n," ",x,"\n"); od;
od;
QUIT_GAP(0);;
