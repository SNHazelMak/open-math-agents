SizeScreen([4000,24]);
LoadPackage("smallgrp");
fails:=0; tested:=0;
for n in [16,32] do
 for id in [1..NrSmallGroups(n)] do
  M:=SmallGroup(n,id);
  if IsAbelian(M) then continue; fi;
  nor:=NormalSubgroups(M);
  Ds:=Filtered(nor,D->Index(M,D)=4 and IsElementaryAbelian(M/D));
  Cs:=Filtered(nor,C->IsAbelian(C) and not IsTrivial(C));
  for D in Ds do for C in Cs do
    if ClosureGroup(C,D)<>M then continue; fi;
    tested:=tested+1;
    CD:=Intersection(C,D);
    Zc:=Centralizer(D,CD);
    gensC:=GeneratorsOfGroup(C);
    # phi_d(c)=Comm(c,d); test hom in d on Z, values in Omega1(CD), kernel = Centralizer(D,C)
    ok:=true;
    for d in GeneratorsOfGroup(Zc) do for e in GeneratorsOfGroup(Zc) do for c in gensC do
      if Comm(c,d*e)<>Comm(c,e)*Comm(c,d) then ok:=false; fi;
      if not Comm(c,d) in CD or Comm(c,d)^2<>One(M) then ok:=false; fi;
    od; od; od;
    if Centralizer(M,C)<>ClosureGroup(C,Centralizer(D,C)) then ok:=false; fi;  if not ok then fails:=fails+1; fi;
  od; od;
 od;
od;
Print("L5 tested=",tested," fails=",fails,"\n");
