SizeScreen([4000,24]);
LoadPackage("smallgrp");
wt:=function(G,Y) return Size(Y)*Size(Centralizer(G,Y)); end;
mw:=function(G) local cl; cl:=List(ConjugacyClassesSubgroups(G),Representative);
  return Maximum(List(cl,Y->wt(G,Y))); end;
fails:=0; ex:=[]; tested:=0;
for nn in [64] do
 for id in [1..NumberSmallGroups(nn)] do
  G:=SmallGroup(nn,id);
  if IsAbelian(G) then continue; fi;
  m:=mw(G);
  if m<>Size(G)*Size(Centre(G)) then continue; fi;
  for Mc in NormalSubgroups(G) do
    if Index(G,Mc)<>4 then continue; fi;
    mm:=mw(Mc);
    if mm<>m then continue; fi;
    tested:=tested+1;
    # CD(M) subset CD(G): every CD member Y of M has C_G(Y)=C_M(Y)
    for Y in List(ConjugacyClassesSubgroups(Mc),Representative) do
      if wt(Mc,Y)=mm and Centralizer(G,Y)<>Centralizer(Mc,Y) then fails:=fails+1; fi;
    od;
    if not IsAbelian(Mc) then Add(ex,[id,IdGroup(Mc),IsCyclic(G/Mc)]); fi;
  od;
 od;
od;
Print("tested ",tested," fails ",fails,"\n");
Print("nonabelian equal-weight index-4 normal M in CD-top P (order 64): ",ex,"\n");
