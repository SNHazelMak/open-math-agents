SizeScreen([4000,24]);
LoadPackage("smallgrp");
Opp := function(n)
  local i,P,F,L,Ns,Ms,N,M,D,hom,A,Us,others,G,inv,tally,key,x,j,ids,opp,pr;
  tally:=rec();
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i); F:=FrattiniSubgroup(P);
    if Index(P,F) < 8 then continue; fi;
    L:=Filtered(NormalSubgroups(P), x->Index(P,x)=4);
    Ns:=Filtered(L, x->IsSubgroup(x,F)); Ms:=Filtered(L, x->IsCyclic(P/x));
    for N in Ns do for M in Ms do
      if Size(ClosureGroup(M,N))<>n then continue; fi;
      if IdGroup(M)<>IdGroup(N) then continue; fi;
      D:=Intersection(M,N); hom:=NaturalHomomorphismByNormalSubgroup(P,D); A:=Image(hom);
      Us:=Set(List(Filtered(Elements(A),a->Order(a)=4),a->PreImage(hom,Subgroup(A,[a]))));
      others:=Filtered(Us,u->u<>N);
      G:=Filtered(IntermediateSubgroups(P,N).subgroups, x->Index(P,x)=2);
      pr:=[];
      for x in G do
        j:=First(others,u->IsSubgroup(x,u));
        opp:=ClosureGroup(Difference(others,[j])[1],Difference(others,[j])[2]);
        Add(pr, [IdGroup(x)=IdGroup(opp), Number(x,y->y^2=One(P))]);
      od;
      key:=String(pr);
      if not IsBound(tally.(key)) then tally.(key):=0; fi; tally.(key):=tally.(key)+1;
    od; od;
  od;
  for x in RecNames(tally) do Print(n," ",x," : ",tally.(x),"\n"); od;
end;
Opp(64);
QUIT;
