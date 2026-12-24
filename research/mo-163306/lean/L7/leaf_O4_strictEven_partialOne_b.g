SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
TestL7Quotients:=function()
  local n,i,Q,K,H,p,h,S,U,E,stable,drop,cyclic,t,phi,ord,ft,F,V,prev,j;
  stable:=0; drop:=0; cyclic:=0; ft:=0; t:=Runtime();
  for n in [4,8,16,32] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-t>90000 then break; fi;
      Q:=SmallGroup(n,i);
      for K in Filtered(NormalSubgroups(Q),G->Size(G)=2) do
        p:=NaturalHomomorphismByNormalSubgroup(Q,K);
        for H in Filtered(MaximalSubgroups(Q),G->IsSubset(G,K)) do
          h:=IsomorphismGroups(Image(p),H);
          if h=fail then continue; fi;
          phi:=G->Subgroup(Q,List(GeneratorsOfGroup(G),x->Image(h,Image(p,x))));
          if IsCyclic(H) and n>=8 and not IsCyclic(Q) then Error("cyclic maximal"); fi;
          S:=Q; prev:=Size(S); j:=0;
          repeat
            U:=phi(S);
            if U=S then break; fi;
            j:=j+1;
            if Size(S)<>2*Size(U) then Error("wrong Fitting loss"); fi;
            S:=U;
          until false;
          if j<2 or prev<>2^j*Size(S) or IsSubset(S,K) then Error("Fitting chain"); fi;
          ft:=ft+1;
          F:=FrattiniSubgroup(Q);
          if not IsSubset(F,K) and F<>FrattiniSubgroup(H) then Error("Frattini"); fi;
          for V in [F,DerivedSubgroup(Q),Centre(Q),Q] do
            if not IsSubset(V,phi(V)) then continue; fi;
            if IsSubset(V,K) then
              drop:=drop+1;
              if IsCyclic(V) then
                cyclic:=cyclic+1;
                if phi(V)<>FrattiniSubgroup(V) then Error("cyclic drop"); fi;
              fi;
            else
              stable:=stable+1;
              if V<>phi(V) then Error("stable"); fi;
            fi;
          od;
        od;
      od;
    od;
  od;
  Print("quotient chains=",ft," stable=",stable," drops=",drop," cyclic=",cyclic,"\n");
end;;
TestL7Boundary:=function()
  local n,i,X,Y,Z,C,I,J,T,L,tests,moved,t,ab;
  tests:=0; moved:=0; t:=Runtime();
  for n in [16,32,64] do
    for i in [1..Minimum(80,NumberSmallGroups(n))] do
      if Runtime()-t>90000 then break; fi;
      X:=SmallGroup(n,i);
      if IsAbelian(X) then continue; fi;
      ab:=Filtered(NormalSubgroups(X),C->IsAbelian(C) and Index(X,C)>=4);
      for C in ab do
        T:=Filtered(NormalSubgroups(X),G->G<>C and Size(G)<n and IsSubset(G,C));
        for Y in T do
          I:=Intersection(C,Centralizer(X,Y));
          for Z in T do
            if Intersection(Y,Z)<>C or Size(Y)*Size(Z)<>Size(C)*n then continue; fi;
            J:=Intersection(C,Centralizer(X,Z));
            if ClosureGroup(I,J)<>C then continue; fi;
            L:=CommutatorSubgroup(C,X);
            tests:=tests+1;
            if not IsSubset(J,CommutatorSubgroup(C,Y)) or
               not IsSubset(I,CommutatorSubgroup(C,Z)) then Error("cross containment"); fi;
            if IsSubset(I,CommutatorSubgroup(C,Y)) and IsSubset(J,CommutatorSubgroup(C,Z)) then
              if not IsSubset(Intersection(I,J),L) then Error("diagonal"); fi;
              if Size(L)>1 then moved:=moved+1; fi;
            fi;
          od;
        od;
      od;
    od;
  od;
  Print("boundary product tests=",tests," nontrivial diagonal=",moved,"\n");
end;;
TestL7Planes:=function()
  local V,F,k,d,e,O,z,y,a,b,c,h,X,T,r,dim,checks,lifts,u,v,t,odd,move,R,i,j,W;
  V:=GF(2)^4; O:=Zero(V); k:=Basis(V)[1]; e:=Basis(V)[2]; d:=Basis(V)[3];
  F:=Subspace(V,[k,e]); checks:=0; lifts:=0; odd:=0; move:=0;
  t:=Runtime();
  for a in Elements(V) do for b in Elements(V) do
    if Runtime()-t>120000 then break; fi;
    z:=[a,b,a+b];
    if Length(Set(List(z,x->x in F)))<>1 then continue; fi;
    for c in Elements(V) do for h in Elements(V) do
      y:=[c,h,c+h];
      X:=List([1..3],i->Subspace(V,[z[i],y[i]]));
      dim:=List(X,G->Dimension(G+F)-2);
      if Length(Set(dim))<>1 then continue; fi;
      W:=Intersection(X[2]+F,X[3]+F);
      if W=F then continue; fi;
      checks:=checks+1;
      if dim[1]<>2 then Error("rank"); fi;
      for u in Filtered(Elements(W),x->not x in F) do
        T:=List([2,3],i->Coefficients(Basis(V,[z[i],y[i],k,e]),u)[2]*z[i]);
        if T[1]+T[2] in F then Error("shear"); fi;
        move:=move+1;
      od;
      R:=List([1..3],i->[O,z[i],y[i]+e,y[i]+e+z[i]]);
      for i in [1..4] do for j in [1..4] do
        if not (d+R[2][i] in [O,k] and d+R[3][j] in [O,k]) then continue; fi;
        if i=j or i=1 or j=1 then Error("duplicate or low"); fi;
        if i<3 and j<3 then Error("missing high lift"); fi;
        lifts:=lifts+1;
        if i<3 or j<3 then odd:=odd+1; fi;
        if not (d+e in Subspace(V,Concatenation(z,y,[k]))) then Error("central difference"); fi;
      od; od;
    od; od;
  od; od;
  Print("planes=",checks," moving conflicts=",move," lifts=",lifts," one high=",odd,"\n");
end;;
TestL7Quotients();
TestL7Boundary();
TestL7Planes();
QUIT;
