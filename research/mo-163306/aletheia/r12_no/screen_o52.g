SizeScreen([4000,24]);;
oq52:=function(t)
  local Y,Z,Q,O,T,rec52,k,c,B,a,u,l,h,why,L,Z2,R,UU,U,extra;
  Y:=AbelianGroup(IsPcGroup,t); B:=FrattiniSubgroup(Y);
  O:=Subgroup(Y,Filtered(AsList(Y),x->x^2=One(Y)));
  T:=ClosureGroup(O,B); rec52:=[];
  # Distinct cyclic kernels, using the epimorphisms onto C4.
  k:=CyclicGroup(IsPcGroup,4); a:=GeneratorsOfGroup(Y); l:=[];
  for u in Tuples(AsList(k),Length(a)) do
    if not ForAny(u,x->Order(x)=4) or not ForAll([1..Length(a)],j->u[j]^Order(a[j])=One(k)) then continue; fi;
    h:=GroupHomomorphismByImages(Y,k,a,u);
    if h<>fail and not Kernel(h) in l then Add(l,Kernel(h)); fi;
  od;
  extra:=[];
  for Z in l do
    L:=Intersection(B,Z);
    Z2:=Subgroup(Z,Filtered(AsList(Z),x->x^2=One(Y)));
    for Q in AllSubgroups(Z) do
      if Size(Q)<>8 or AbelianInvariants(Q)<>[2,4] or not IsElementaryAbelian(Z/Q) then continue; fi;
      c:=Index(Q,Intersection(Q,B));
      Add(rec52,[AbelianInvariants(Z),c,IsSubgroup(T,Q),Index(O,Intersection(O,Z))]);
      if not IsSubgroup(Q,L) then Add(extra,"norm"); continue; fi;
      if Length(t)=5 then
        if c<>4 or Index(Z,Z2)<>2 or IsSubgroup(ClosureGroup(Z2,L),Q) then Error("rank five"); fi;
        Add(extra,"invariant Z[2]");
      elif Length(t)=4 then
        if c<>2 then Error("rank four"); fi;
        if AbelianInvariants(B)<>[2,4] then Add(extra,"Delta U type");
        else Add(extra,"mixed"); fi;
      fi;
    od;
  od;
  Print(t," [Z type, |S|, S<=O, |Y[2]:Y[2] meet Z|] ",Collected(rec52),"\n");
  Print("Filters ",Collected(extra),"\n");
  if t=[8,4,2,2] then
    R:=FrattiniSubgroup(B);
    UU:=Filtered(AsList(Y),x->x^2 in R);
    if Size(T)<>32 or Set(UU)<>Set(AsList(T)) then Error("U size"); fi;
    Print("Mixed: |U|, |2Y + Y[2]|, |4Y| ",[Length(UU),Size(T),Size(R)],"\n");
  fi;
end;;
for dat52 in [[4,4,4,2],[8,4,2,2],[16,2,2,2],[8,2,2,2,2],[4,4,2,2,2]] do
  oq52(dat52);
od;
Print("O52 DONE\n");
QUIT;
