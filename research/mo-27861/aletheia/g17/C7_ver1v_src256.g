c:=0; ids:=[];
for i in [1..NumberSmallGroups(256)] do
  P:=SmallGroup(256,i); cenP:=Centre(P);
  if Size(cenP)>=8 and IsCyclic(cenP) and NilpotencyClassOfGroup(P)>=3 then Add(ids,i); fi;
od;
Print("SRC256 ",Length(ids)," ",ids,"\n");
QUIT_GAP(0);;
