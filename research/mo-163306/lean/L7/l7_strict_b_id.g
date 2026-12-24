SizeScreen([4000,24]);
LoadPackage("smallgrp");
cnt:=0; tested:=0; fails:=0;
for n in [32,64] do
 for id in [1..NrSmallGroups(n)] do
  if n=64 and id mod 5<>0 then continue; fi;
  G:=SmallGroup(n,id);
  if IsAbelian(G) then continue; fi;
  A:=Filtered(List(NormalSubgroups(G)),X->IsAbelian(X) and Size(X)>1);
  for C in A do for B in A do
   if not IsSubgroup(C,CommutatorSubgroup(C,B)) then continue; fi;
   HB:=Centralizer(G,B);
   for t in GeneratorsOfGroup(G) do
     if not ForAll(GeneratorsOfGroup(C),c->Comm(c,t) in HB) then continue; fi;
     for c in GeneratorsOfGroup(C) do for b in GeneratorsOfGroup(B) do
       tested:=tested+1;
       # identity: [c,b^t] = [c,b]^t  when [c,t] centralizes B and [C,B]<=C
       if Comm(c,b^t)<>Comm(c,b)^t then fails:=fails+1; fi;
       # consequence: [c,[b,t]] = [c,b]^-1*[c,b]^t when [c,b] central in <C,[B,t]>
       if Comm(c,b) in Centre(Group(Concatenation(GeneratorsOfGroup(C),[Comm(b,t)]))) then
         cnt:=cnt+1;
         if Comm(c,Comm(b,t))<>Comm(c,b)^-1*Comm(c,b)^t then fails:=fails+1; fi;
       fi;
     od; od;
   od;
  od; od;
 od;
od;
Print("identity tests ",[tested,cnt,fails],"\n");
