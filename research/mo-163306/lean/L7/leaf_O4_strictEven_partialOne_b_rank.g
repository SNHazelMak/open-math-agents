SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
RankTestL7:=function()
  local n,i,X,B,N,E,Z,L,T,t,A,V,ranks,mixed,cases,strict,moving,b,pow,phi,C,J,F,S;
  ranks:=0; mixed:=0; cases:=0; strict:=0; moving:=0;
  t:=Runtime(); phi:=FrattiniSubgroup;
  pow:=A->Subgroup(A,List(GeneratorsOfGroup(A),x->x^2));
  for n in [16,32,64] do
    for i in [1..Minimum(NumberSmallGroups(n),50)] do
      if Runtime()-t>160000 then break; fi;
      X:=SmallGroup(n,i);
      if IsAbelian(X) then continue; fi;
      S:=NormalSubgroups(X);
      for N in Filtered(S,G->IsAbelian(G) and Index(X,G)=2) do
        b:=First(Elements(X),x->not x in N);
        if Order(b)>4 or not b^2 in Centre(X) then continue; fi;
        if Exponent(CommutatorSubgroup(N,X))>2 then continue; fi;
        for C in Filtered(S,G->IsSubset(N,G)) do
          if not b^2 in N then Error("maximal"); fi;
          if not IsSubset(C,CommutatorSubgroup(N,X)) then continue; fi;
          if not b^2 in C then continue; fi;
          cases:=cases+1;
          if Intersection(phi(X),C)<>Intersection(phi(N),C) then strict:=strict+1; fi;
          if pow(Intersection(phi(X),C))<>pow(Intersection(phi(N),C)) then Error("square"); fi;
        od;
      od;
      for B in Filtered(S,IsAbelian) do
        E:=Subgroup(B,Filtered(Elements(B),x->Order(x)<=2));
        for A in Filtered(MaximalSubgroups(E),G->IsNormal(X,G)) do
          V:=CommutatorSubgroup(E,X);
          if not IsSubset(A,V) then continue; fi;
          for Z in [TrivialSubgroup(X),Intersection(Centre(X),A)] do
            T:=Filtered(Elements(X),x->Index(A,Centralizer(A,x))<=2);
            J:=Subgroup(X,Concatenation(List(T,x->List(GeneratorsOfGroup(A),a->Comm(a,x)))));
            T:=Filtered(T,x->IsSubset(ClosureGroup(J,Z),CommutatorSubgroup(E,Subgroup(X,[x]))));
            F:=Subgroup(X,T);
            L:=CommutatorSubgroup(F,X);
            ranks:=ranks+1;
            if Size(CommutatorSubgroup(E,L))>1 then mixed:=mixed+1; fi;
            if not IsSubset(J,CommutatorSubgroup(E,L)) then Error("mixed bracket"); fi;
          od;
        od;
        if Index(X,B)<4 then continue; fi;
        for N in Filtered(MaximalSubgroups(X),G->IsSubset(G,B)) do
          if Exponent(B)>4 or not IsSubset(Centre(X),pow(B)) then continue; fi;
          for b in Filtered(Elements(X),x->not x in N and x^2 in E) do
            if not IsSubset(E,CommutatorSubgroup(Subgroup(X,[b]),N)) then continue; fi;
            cases:=cases+1;
            if Intersection(phi(X),B)<>Intersection(phi(N),B) then strict:=strict+1; fi;
            if pow(Intersection(phi(X),B))<>pow(Intersection(phi(N),B)) then Error("extension"); fi;
            if Size(pow(Intersection(phi(N),B)))>1 then moving:=moving+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("rank mixed tests=",ranks," nonzero=",mixed," section square tests=",cases,
    " strict=",strict," nontrivial square=",moving,"\n");
end;;
RankTestL7();
QUIT;
