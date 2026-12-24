SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
LineChecks7b:=function()
  local n,L,F,G,X,E,w,J,H,N,K,U,V,st,a;
  st:=[0,0];
  for n in [8,16,32,64,128] do
    L:=DihedralGroup(IsPcGroup,n);
    G:=DirectProduct(L,DihedralGroup(IsPcGroup,8));
    E:=Image(Embedding(G,1));X:=Image(Embedding(G,2));
    F:=First(MaximalSubgroups(E),a->not IsCyclic(a));
    w:=First(AsList(X),a->Order(a)=2 and not a in Centre(X));
    K:=ClosureGroup(Centre(X),w);
    J:=ClosureGroup(F,K);H:=ClosureGroup(F,X);N:=ClosureGroup(E,K);
    for a in [DerivedSubgroup,FrattiniSubgroup] do
      U:=ClosureGroup(Intersection(H,a(G)),Centre(H));
      V:=ClosureGroup(Intersection(J,a(N)),Centre(H));
      Assert(0,U=V);st[1]:=st[1]+1;
      if U<>Centre(H) then st[2]:=st[2]+1;fi;
    od;
  od;
  Print("line supports [checks, nonzero] ",st,"\n");
end;;

# After projecting to singular lines the old subspace is a binary code.
Supports7b:=function()
  local n,V,U,A,i,cov,axes,st;
  st:=[0,0,0];
  for n in [1..4] do
    V:=GF(2)^n;
    for U in Concatenation(List([0..n],r->AsList(Subspaces(V,r)))) do
      A:=AsList(U);
      cov:=Filtered([1..n],i->ForAny(A,x->not IsZero(x[i])));
      axes:=Filtered([1..n],i->IdentityMat(n,GF(2))[i] in U);
      st[1]:=st[1]+1;
      if Length(cov)=n then st[2]:=st[2]+1;fi;
      if Length(axes)=n then Assert(0,U=V);st[3]:=st[3]+1;fi;
      if Length(cov)=0 then Assert(0,Size(U)=1);fi;
    od;
  od;
  Print("supports [subspaces, full projections, all axes] ",st,"\n");
end;;
LineChecks7b();;
Supports7b();;
QUIT;
