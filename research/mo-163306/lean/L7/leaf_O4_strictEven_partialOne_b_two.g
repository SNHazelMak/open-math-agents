SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
TestOrderEight:=function()
  local V,E,k,p,h,z,u,l,s,O,nc,ab,cyc,G,C,F,t,i,n,d,tests,moved,exact,H,P,st;
  V:=GF(2)^3; E:=Elements(V); O:=Zero(V);
  z:=[Basis(V)[1],Basis(V)[2],Basis(V)[1]+Basis(V)[2]];
  P:=Subspace(V,z); nc:=0; ab:=0; cyc:=0;
  for p in Difference(E,[O]) do for k in Difference(E,[O]) do
    for l in [[1,0,1],[0,1,1],[1,1,0]] do
      if ForAll([1..3],i->z[i]+l[i]*k in [O,p]) then
        if Subspace(V,[k,p])<>P then Error("moving"); fi;
        nc:=nc+1;
      fi;
      if k<>p then continue; fi;
      for h in Difference(E,[O,k]) do
        if not ForAll([1..3],i->z[i]+l[i]*h in [O,p]) then continue; fi;
        if Subspace(V,[k,h])<>P then Error("stationary"); fi;
        ab:=ab+1;
        for u in E do for s in [0,1] do
          if not ForAll([1..3],i->s*z[i]+l[i]*u in [O,p]) then continue; fi;
          if not u in P or (s=0 and not u in [O,p]) then Error("square relation"); fi;
          cyc:=cyc+1;
        od; od;
      od;
    od;
  od; od;
  Print("binary moving=",nc," stationary=",ab," square relations=",cyc,"\n");
  tests:=0; moved:=0; exact:=0; st:=Runtime();
  for n in [8,16,32,64] do
    for i in [1..Minimum(NumberSmallGroups(n),30)] do
      if Runtime()-st>90000 then break; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      for C in Filtered(NormalSubgroups(G),IsElementaryAbelian) do
        for d in Filtered(Elements(G),g->g in Centralizer(G,C)) do
          if not d^2 in C then continue; fi;
          for t in Filtered(GeneratorsOfGroup(G),g->Comm(d,g) in C) do
            tests:=tests+1;
            if Comm(d^2,t)<>One(G) or Comm(d,t^2)<>Comm(Comm(d,t),t) then
              Error("square commutator"); fi;
            if Comm(d,t^2)<>One(G) then moved:=moved+1; fi;
          od;
        od;
      od;
      for C in Filtered(NormalSubgroups(G),A->Index(G,A)=8) do
        H:=G/C;
        for F in Filtered(MaximalSubgroups(H),IsElementaryAbelian) do
          if IsElementaryAbelian(H) then continue; fi;
          if Size(FrattiniSubgroup(H))<>2 or
            (not IsAbelian(H) and DerivedSubgroup(H)<>FrattiniSubgroup(H)) then
            Error("order eight quotient"); fi;
          exact:=exact+1;
        od;
      od;
    od;
  od;
  # Quotient N/I with [d,t]=y, [y,t]=w, C0/I=<y,w>.
  t:=PermList(List(E,x->Position(E,[x[1],x[1]+x[2],x[2]+x[3]])));
  d:=PermList(List(E,x->Position(E,x+z[1])));
  if Comm(d,t^2)=One(G) or Comm(d,t^2)<>Comm(Comm(d,t),t) then Error("moving example"); fi;
  Print("square commutators=",tests," moving=",moved," order-eight controls=",exact,"\n");
end;;
TestOrderEight();
QUIT;
