LoadPackage("smallgrp");;
SizeScreen([4000,24]);;
tested:=0;
for n in [16,32,64] do
  for id in [1..NumberSmallGroups(n)] do
    X3:=SmallGroup(n,id); c3:=NilpotencyClassOfGroup(X3);
    if c3<3 then continue; fi;
    for H3 in MaximalSubgroups(X3) do
      for z3 in AsList(X3) do
        if z3 in H3 or z3^2<>One(X3) then continue; fi;
        Y3:=Group(z3);
        for j3 in [3..c3] do
          a3:=Y3;
          for s3 in [1..j3-2] do a3:=CommutatorSubgroup(a3,X3); od;
          if not IsSubset(LowerCentralSeries(X3)[j3],a3) then continue; fi;
          tested:=tested+1;
          Assert(0,LowerCentralSeries(X3)[j3]=LowerCentralSeries(H3)[j3]);
        od;
      od;
    od;
  od;
  Print("order ",n," cumulative compatible tests ",tested,"\n");
od;
Print("TOTAL ",tested,"\n");
