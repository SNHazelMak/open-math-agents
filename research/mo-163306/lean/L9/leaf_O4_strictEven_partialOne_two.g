SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

L9Quotients:=function()
  local n,i,S,X,Y,J,t,odd,checks,G,A,D,F,L,y,started;
  started:=Runtime(); checks:=[0,0,0,0,0];
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>45000 then break; fi;
      S:=SmallGroup(n,i);
      J:=DerivedSubgroup(S);
      if Size(J)=2 then
        for X in Filtered(NormalSubgroups(S),
              x->Index(S,x)=4 and IsElementaryAbelian(x) and IsElementaryAbelian(S/x)) do
          for Y in Filtered(MaximalSubgroups(S),IsElementaryAbelian) do
            if IsSubset(Y,X) then continue; fi;
            checks[1]:=checks[1]+1;
            if CommutatorSubgroup(X,Y)<>J then Error("mutual commutators"); fi;
            for t in Elements(Y) do
              if t in X or t in Centralizer(S,X) then continue; fi;
              checks[2]:=checks[2]+1;
              if Centralizer(X,t)<>Intersection(X,Y) or
                 Subgroup(S,List(Elements(X),x->Comm(x,t)))<>J then Error("odd image"); fi;
            od;
          od;
        od;
      fi;
      G:=S;
      if IsAbelian(G) or n>32 then continue; fi;
      for D in Filtered(NormalSubgroups(G),x->Index(G,x)=4 and IsCyclic(G/x)) do
        for Y in MaximalSubgroups(G) do
          F:=FrattiniSubgroup(Y);
          if IsSubset(D,F) then
            checks[3]:=checks[3]+1;
            if ForAny(Elements(Y),y->not y^2 in D) then Error("odd square"); fi;
          else
            checks[4]:=checks[4]+1;
          fi;
        od;
        for A in Filtered(NormalSubgroups(G),x->IsSubset(D,x)) do
          L:=ClosureGroup(A,J);
          if IsSubset(L,FrattiniSubgroup(G)) then Error("lost cyclic quotient"); fi;
          checks[5]:=checks[5]+1;
        od;
      od;
    od;
  od;
  Print("quotients [disjoint,acting,even,other,Frattini]=",checks,"\n");
end;;

L9Pairing:=function()
  local V,u,v,E,z,p,T,a,b,c,d,k,checks,H,Y,F,i,j,r,full;
  V:=GF(2)^3; E:=Elements(V); u:=Basis(V)[1]; v:=Basis(V)[2];
  z:=[u,v,u+v]; T:=Subspace(V,z); checks:=[0,0,0,0];
  for p in Difference(E,[Zero(V)]) do
    for a in [0,1] do for b in [0,1] do
      for c in [0,1] do for d in [0,1] do
        for i in [0,1] do for j in [0,1] do
          H:=[[u+a*p,c*p,i*p],[v+b*p,d*p,j*p]];
          Add(H,H[1]+H[2]);
          if ForAny(H,h->Dimension(Subspace(V,h))=1) then continue; fi;
          checks[1]:=checks[1]+1;
          for k in [1..3] do
            Y:=Subspace(V,H[k]); r:=Dimension(Y);
            if (r=0)<>(z[k]=p) then Error("vanishing criterion"); fi;
            if r>0 and Y<>Subspace(V,[p,z[k]]) then Error("image plane"); fi;
          od;
          if p in T then checks[2]:=checks[2]+1;
          else
            checks[3]:=checks[3]+1;
            if ForAll(Flat(H),IsZero) then Error("empty pairing"); fi;
            if ForAll(H,h->IsSubset(T,Subspace(V,h))) then Error("second target"); fi;
            for F in Subspaces(V,2) do
              if IsSubset(F,Subspace(V,Concatenation(H))) then Error("line join"); fi;
              checks[4]:=checks[4]+1;
            od;
          fi;
        od; od;
      od; od;
    od; od;
  od;
  Print("pairing [models,inside,outside,joins]=",checks,"\n");
end;;
L9Quotients();;
L9Pairing();;
QUIT;
