SizeScreen([4000,24]);
LoadPackage("smallgrp");
Tet := function(n)
  local i,P,F,L,Ns,Ms,N,M,D,A,hom,G,Us,U,cyc,E,inv,res,key,tally,x,K,idN,flags,odd;
  tally:=rec();
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i); F:=FrattiniSubgroup(P);
    if Index(P,F) < 8 then continue; fi;
    L:=Filtered(NormalSubgroups(P), x->Index(P,x)=4);
    Ns:=Filtered(L, x->IsSubgroup(x,F)); Ms:=Filtered(L, x->IsCyclic(P/x));
    for N in Ns do for M in Ms do
      if Size(ClosureGroup(M,N))<>n then continue; fi;
      idN:=IdGroup(N); if IdGroup(M)<>idN then continue; fi;
      D:=Intersection(M,N); hom:=NaturalHomomorphismByNormalSubgroup(P,D); A:=Image(hom);
      K:=ClosureGroup(M,F);
      # tetrad: preimages of cyclic subgroups of order 4 of A not in Image(K)
      Us:=Filtered(List(Filtered(Elements(A),a->Order(a)=4),a->PreImage(hom,Subgroup(A,[a]))), u->true);
      Us:=Set(Us); 
      flags:=List(Us,u->[u=N, IdGroup(u)=idN]);
      G:=Filtered(IntermediateSubgroups(P,N).subgroups, x->Index(P,x)=2);
      inv:=List(G, x->Number(x, y->y^2=One(P)));
      # for each G_i the companion U_i = the other cyclic-type kernel inside G_i
      res:=List(G, g->First(Us, u->u<>N and IsSubgroup(g,u)));
      res:=List(res, u->IdGroup(u)=idN);
      key:=Concatenation(String(Length(Us))," niso=",String(Number(flags,f->f[2]))," inv=",String(inv)," compIso=",String(res));
      if not IsBound(tally.(key)) then tally.(key):=0; fi; tally.(key):=tally.(key)+1;
    od; od;
  od;
  for x in RecNames(tally) do Print(n," ",x," : ",tally.(x),"\n"); od;
end;
Tet(64);
QUIT;
