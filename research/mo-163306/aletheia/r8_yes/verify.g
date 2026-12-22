Read("shape.g");;
Audit8:=function(p)
  local P,M,N,D,f,s;
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4];
  f:=function(X)
    return [Collected(List(Difference(AsList(X),AsList(D)),Order)),NilpotencyClassOfGroup(X),Size(Centre(X))];
  end;
  Print("MARK ",Size(P)," ",IdGroup(D)," ",AbelianInvariants(P/M)," ",AbelianInvariants(P/N),"\n");
  Print("GROUPS ",List([M,N],X->[AbelianInvariants(X),IdGroup(DerivedSubgroup(X)),AbelianInvariants(Centre(X)),Number(AsList(X),y->y^2=One(X))]),"\n");
  Print("SHAPES ",List([M,N],f),"\n");
  Print("PDER ",Size(DerivedSubgroup(P))," J ",Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N))),"\n");
end;;
