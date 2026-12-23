SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
O6eqMark := function(data)
  local P,M,N,D,G,E,h,f,all,tight,cd,H,J,Hs,B,C,Bs,omega,R,U,W,S,A,roots;
  P:=data[1]; M:=data[2]; N:=data[3]; h:=data[4];
  D:=Intersection(M,N); G:=List(h,x->ClosureGroup(N,x));
  E:=Subgroup(P,Pcgs(P){[6..13]});
  f:=NaturalHomomorphismByNormalSubgroup(P,E);
  all:=List(AllSubgroups(Image(f)),V->PreImage(f,V));
  Assert(0,IsAbelian(E) and IsSubset(D,E) and ForAll(all,V->Index(V,E)<=Index(E,Centralizer(E,V))));
  tight:=Filtered(all,V->Index(V,E)=Index(E,Centralizer(E,V)));
  cd:=function(Y)
    local T,V;
    T:=E;
    for V in tight do if IsSubset(Y,V) then T:=ClosureGroup(T,V); fi; od;
    Assert(0,Size(T)*Size(Centralizer(Y,T))=Size(E)^2);
    return T;
  end;
  omega:=X->Subgroup(P,Filtered(AsList(Centre(X)),x->Order(x)<=2));
  roots:=X->Number(AsList(X),x->Order(x)<=2);
  A:=cd(D); J:=cd(M); H:=cd(N); Hs:=List(G,cd);
  B:=Centralizer(N,H); C:=Centralizer(M,J); Bs:=List([1..3],i->Centralizer(G[i],Hs[i]));
  R:=omega(P); U:=omega(M); W:=omega(N); S:=omega(D);
  Print("P,|A|,|J|,|H|=",List([P,A,J,H],Size)," |R,U,W,S|=",List([R,U,W,S],Size),
    " projections=",List([J,H],T->Index(T,Intersection(T,D)))," distinct bottoms=",Length(Set(Bs)),
    " [Hi:H]=",List(Hs,T->Index(T,H))," even=",List(h,x->x in ClosureGroup(M,H)),"\n");
  Print("roots M,N,G=",List(Concatenation([M,N],G),roots)," top roots=",List(Concatenation([A,J,H],Hs),roots),
    " bottom roots=",List(Concatenation([C,B],Bs),roots)," commutator equality=",CommutatorSubgroup(C,M)=CommutatorSubgroup(B,N),"\n");
end;;
O6eqMark(O6Mark11());
QUIT;
