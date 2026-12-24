SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
cnt:=[0,0,0,0];; st:=Runtime();;
for n in [16,32,64,128] do for i in [1..NumberSmallGroups(n)] do
  if Runtime()-st>200000 then break; fi;
  if n=128 and i mod 7<>0 then continue; fi;
  g:=SmallGroup(n,i); if IsAbelian(g) then continue; fi;
  ns:=NormalSubgroups(g); ab:=Filtered(ns,IsAbelian);
  for a in ns do
    if IsAbelian(a) then continue; fi;
    za:=Centre(a); m:=Size(a)*Size(za);
    if ForAny(ConjugacyClassesSubgroups(a),c->Size(Representative(c))*Size(Centralizer(a,Representative(c)))>m) then continue; fi;
    els:=Filtered(AsList(a),x->Index(a,Centralizer(a,x))=2);
    if Length(els)=0 then continue; fi;
    d2:=Subgroup(a,List(els,x->Comm(x,First(AsList(a),y->Comm(x,y)<>One(a)))));
    cnt[1]:=cnt[1]+1;
    for b in ab do
      cnt[2]:=cnt[2]+1;
      if not IsSubgroup(Centralizer(g,b),d2) then cnt[3]:=cnt[3]+1; Print("FAIL ",[n,i],"\n"); fi;
      if not IsSubgroup(Centralizer(g,d2),b) then cnt[4]:=cnt[4]+1; fi;
    od;
  od;
od; od;
Print("D2lemma ",cnt," ms ",Runtime()-st,"\n");
QUIT;
