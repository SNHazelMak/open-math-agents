SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckSelection:=function()
  local n,i,G,H,F,I,C,b,x,L,D,K,N,cases,sel,nontriv,now,
    a,d,h,v,z,y,w,t,f,V,P,j,low,inter,moved;
  now:=Runtime(); cases:=0; sel:=0; nontriv:=0;
  for n in [16,32,64] do
    for i in [1..Minimum(NumberSmallGroups(n),24)] do
      if Runtime()-now>90000 then break; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      for H in MaximalSubgroups(G) do
        F:=FrattiniSubgroup(H);
        if Size(F)=1 or IsAbelian(H) then continue; fi;
        b:=First(Elements(G),x->not x in H);
        I:=Centralizer(H,b); C:=Centralizer(H,I);
        L:=ClosureGroup(F,CommutatorSubgroup(H,Subgroup(G,[b])));
        for x in Filtered(Elements(G),x->not x in H) do
          D:=CommutatorSubgroup(H,Subgroup(G,[x]));
          cases:=cases+1;
          if ClosureGroup(F,D)<>L then Error("quotient image"); fi;
          if Size(Intersection(F,D))=1 then
            sel:=sel+1;
            if Size(D)>1 then nontriv:=nontriv+1; fi;
            if not b^-1*x in C then Error("selector"); fi;
          fi;
        od;
      od;
    od;
    Print("Through ",n," coset tests=",cases," selected=",sel," moving=",nontriv,"\n");
  od;
  N:=DihedralGroup(8); G:=DirectProduct(N,N);
  H:=PreImage(Projection(G,2),First(MaximalSubgroups(N),IsElementaryAbelian));
  b:=First(Elements(G),x->not x in H and Image(Projection(G,1),x)=One(N));
  I:=Centralizer(H,b); C:=Centralizer(H,I); F:=FrattiniSubgroup(H);
  sel:=0;
  for x in Filtered(Elements(G),x->not x in H) do
    D:=CommutatorSubgroup(H,Subgroup(G,[x]));
    if Size(Intersection(F,D))=1 then
      if Size(D)=1 or not b^-1*x in C then Error("product selector"); fi;
      sel:=sel+1;
    fi;
  od;
  Print("D8 product moving selections=",sel,"\n");
  f:=GF(2); V:=f^3;
  low:=0; inter:=0; moved:=0;
  for a in Elements(V) do for d in Elements(V) do
    z:=[a,d,a+d];
    if Length(Set(List(z,u->IsZero(u))))<>1 then continue; fi;
    for h in Elements(V) do for v in Elements(V) do
      y:=[h,v,h+v]; P:=List([1..3],j->Subspace(V,[z[j],y[j]]));
      if Length(Set(List(P,Dimension)))<>1 then continue; fi;
      K:=Intersection(P[2],P[3]);
      if Dimension(P[1])<2 then
        low:=low+1;
        if Dimension(K)>0 then Error("low intersection"); fi;
      elif Dimension(K)>0 then
        inter:=inter+1;
        for w in BasisVectors(Basis(K)) do
          t:=List([2,3],j->Coefficients(Basis(P[j],[z[j],y[j]]),w)[2]*z[j]);
          if t[1]<>t[2] then moved:=moved+1; fi;
        od;
      fi;
    od; od;
  od; od;
  Print("Low-rank=",low," intersections=",inter," moving obstructions=",moved,"\n");
end;;
CheckSelection();
QUIT;
