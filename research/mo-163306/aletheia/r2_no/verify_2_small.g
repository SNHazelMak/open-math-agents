SizeScreen([4000,24]);
LoadPackage("smallgrp");
bad:=0; nY:=0; nV:=0;
SqSub:=G->Subgroup(G,List(AsList(G),x->x^2));
for n in [4,8,16,32,64] do
  for Y in AllSmallGroups(n) do
    if not IsCyclic(Y) then
      for F in List(Filtered(NormalSubgroups(Y),H->Index(Y,H)=2 and IsCyclic(H))) do
        nY:=nY+1;
        if SqSub(Y)<>SqSub(F) then bad:=bad+1; Print("sq fail ",IdGroup(Y),"\n"); fi;
      od;
    fi;
  od;
od;
for n in [8,16,32,64,128] do
  for XX in AllSmallGroups(n) do
    for V in Filtered(NormalSubgroups(XX),H->Size(H)=4 and not IsCyclic(H)) do
      nV:=nV+1;
      if Size(CommutatorSubgroup(V,XX))>2 then bad:=bad+1; Print("V fail\n"); fi;
    od;
  od;
od;
Print("square checks ",nY," kleinfour checks ",nV," failures ",bad,"\n");
