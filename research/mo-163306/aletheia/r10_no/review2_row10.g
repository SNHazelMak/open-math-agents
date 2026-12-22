SizeScreen([4000,24]);;
CheckCyclic:=function()
  local i,G,subs,F,H,J,C,T,lines,sig,types,a,tot,n,u,w,Y,Z,Q,p,models;
  tot:=0; types:=[]; n:=0;
  for i in [1..NrSmallGroups(64)] do
    G:=SmallGroup(64,i);
    if Size(DerivedSubgroup(G))>2 then continue; fi;
    subs:=Filtered(NormalSubgroups(G),x->Size(x)=16 and IsAbelian(x) and AbelianInvariants(x)=[2,2,4]);
    for F in subs do
      for H in subs do
        J:=Intersection(H,F);
        if Size(J)<>4 or not IsCyclic(F/J) or not IsElementaryAbelian(H/J) then continue; fi;
        C:=CommutatorSubgroup(H,F);
        if not IsSubgroup(FrattiniSubgroup(H),C) then continue; fi;
        tot:=tot+1;
        lines:=Filtered(MaximalSubgroups(H),T->IsSubgroup(T,J));
        sig:=SortedList(List(lines,T->IsAbelian(ClosureGroup(T,F))));
        if Size(C)=2 then
          if Number(sig,x->x)<>1 then Error("commutator split"); fi;
          n:=n+1;
        else
          if SortedList(List(lines,T->Size(FrattiniSubgroup(ClosureGroup(T,F)))))<>[2,4,4] then Error("square split"); fi;
        fi;
        if Length(Set(lines,T->IdGroup(ClosureGroup(T,F))))<2 then Error("equal line groups"); fi;
        AddSet(types,i);
      od;
    od;
  od;
  Print("order 64 products: ",tot," marked, nonabelian=",n," library IDs=",types,"\n");
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]); models:=[];
  for u in AllSubgroups(Y) do
    if Size(u)<>16 or not IsElementaryAbelian(Y/u) then continue; fi;
    for w in AllSubgroups(u) do
      if Size(w)<>4 or not IsCyclic(u/w) then continue; fi;
      Add(models,[AbelianInvariants(u),AbelianInvariants(w)]);
    od;
  od;
  Print("cyclic common quotients: ",Collected(models),"\nDONE review2_row10.g\n");
end;;
CheckCyclic();
QUIT;
