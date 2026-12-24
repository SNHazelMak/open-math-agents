SizeScreen([4000,24]);
LoadPackage("smallgrp");
cnt:=0; bad:=0; pc:=0; pbad:=0;
for ord in [16,32,64] do
 for G in AllSmallGroups(ord) do
  ZG:=Centre(G);
  ab:=Filtered(NormalSubgroups(G), N->IsAbelian(N) and not IsSubgroup(ZG,N));
  for C in ab do
   CCm:=Centralizer(G,C); PC:=CommutatorSubgroup(C,G);
   for l in Filtered(List(ConjugacyClasses(G),Representative), x->not x in CCm) do
    if IsSubgroup(Centralizer(C,l),PC) and ForAll(GeneratorsOfGroup(G), g->Comm(l,g) in CCm) then
      cnt:=cnt+1;
      if not ForAll(GeneratorsOfGroup(C), c->Comm(c,l) in ZG) then bad:=bad+1; fi;
    fi;
   od;
   if ord<=32 then
   for B in ab do
     I:=Intersection(B,C); pc:=pc+1;
     # bimultiplicativity, image in I, radicals
     if not ForAll(GeneratorsOfGroup(B), b->ForAll(GeneratorsOfGroup(C), c->Comm(b,c) in I)) then pbad:=pbad+1; fi;
     if not ForAll(Elements(B), b->ForAll(GeneratorsOfGroup(C), c->ForAll(GeneratorsOfGroup(B), b2->Comm(b*b2,c)=Comm(b,c)*Comm(b2,c)))) then pbad:=pbad+1; fi;
     if Filtered(Elements(B), b->ForAll(GeneratorsOfGroup(C), c->Comm(b,c)=One(G)))<>Elements(Intersection(B,CCm)) then pbad:=pbad+1; fi;
   od;
   fi;
  od;
 od;
od;
Print("centrality checked ",cnt," bad ",bad,"; pairing checked ",pc," bad ",pbad,"\n");
QUIT;
