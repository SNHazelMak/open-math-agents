SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
P:=SmallGroup(128,479);; pc:=Pcgs(P);;
Elem:=g->Omega(Centre(g),2,1);;
Lift:=function(g,r)
  local f;
  f:=NaturalHomomorphismByNormalSubgroup(g,r);
  return PreImage(f,Elem(Image(f)));
end;;
R:=Elem(P);; maxs:=MaximalSubgroups(P);;
for N in NormalSubgroups(P) do
  if Index(P,N)<>4 or not IsSubset(N,FrattiniSubgroup(P)) then continue; fi;
  gs:=Filtered(maxs,g->IsSubset(g,N)); bs:=List(gs,Elem);
  if Size(Elem(N))<>4*Size(R) or not ForAll(bs,b->Size(b)=2*Size(R) and IsSubset(N,b)) then continue; fi;
  if not ForAll(gs,g->Intersection(Elem(g),DerivedSubgroup(g))=R) then continue; fi;
  s:=List(gs,g->Lift(g,Elem(g)));; a:=List(gs,g->Lift(g,R));;
  if ForAll(a,u->IsSubset(N,u)) and ForAny(s,u->not IsSubset(N,u)) then
    Print("P pc ",pc," N ",InducedPcgs(pc,N)," R ",InducedPcgs(pc,R)," W ",InducedPcgs(pc,Elem(N)),
          " B ",List(bs,b->InducedPcgs(pc,b))," G ",List(gs,IdGroup)," N ID ",IdGroup(N)," self ",Centralizer(P,N)=Centre(N),
          " S ",List(s,Size)," S-index ",List(s,u->Index(u,Intersection(u,N)))," SR ",List(a,Size),
          " SR-index ",List(a,u->Index(u,Intersection(u,N))),"\n");
  fi;
od;
Print("DONE\n");
QUIT;
