SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckBinary:=function()
  local n,i,G,B,U,D,H,Z,X,F,V,E,L,g,x,v,b,A,C,I,T,t,w,s,strict,
    binary,low,sandwich,rankone,now;
  now:=Runtime(); binary:=0; low:=0; rankone:=0;
  for n in [16,32,64] do
    for i in [1..Minimum(60,NumberSmallGroups(n))] do
      if Runtime()-now>120000 then return; fi;
      G:=SmallGroup(n,i); U:=Centre(G);
      if IsAbelian(G) or not IsElementaryAbelian(U) then continue; fi;
      for B in Filtered(NormalSubgroups(G),H->IsAbelian(H) and Centralizer(G,H)=H) do
        if not ForAll(GeneratorsOfGroup(B),b->b^2 in U) then continue; fi;
        D:=ClosureGroup(U,CommutatorSubgroup(B,G));
        if Index(D,U)<>2 then continue; fi;
        binary:=binary+1; low:=0;
        for g in Elements(G) do
          if g^2 in B then continue; fi;
          low:=low+1;
          if Index(B,Centralizer(B,g^2))<>2 then Error("square rank",[n,i]); fi;
        od;
        if low=0 then Error("binary movement without a rank-one square",[n,i]); fi;
        rankone:=rankone+low;
      od;
    od;
    Print("Through ",n," binary=",binary," rank-one squares=",rankone,"\n");
  od;
  # All central sandwiches with W splitting off an extra involution.
  sandwich:=0;
  for n in [8,16,32] do
    X:=AbelianGroup(Concatenation([4],List([1..LogInt(n,2)-2],i->2)));
    w:=Last(GeneratorsOfGroup(X));
    I:=Subgroup(X,GeneratorsOfGroup(X){[1..Length(GeneratorsOfGroup(X))-1]});
    U:=Subgroup(I,Filtered(Elements(I),x->Order(x)<=2));
    for E in AllSubgroups(I) do
      if IsSubset(U,E) then continue; fi;
      for Z in Filtered(AllSubgroups(X),L->IsSubset(L,E)) do
        if FrattiniSubgroup(Z)<>FrattiniSubgroup(I) then Error("sandwich"); fi;
        sandwich:=sandwich+1;
      od;
    od;
  od;
  Print("Square sandwiches ",sandwich,"\n");
end;;
CheckBinary();
QUIT;
