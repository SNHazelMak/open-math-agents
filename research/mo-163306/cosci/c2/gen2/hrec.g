SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Test: in Case-2 configurations (P;M,N) with M ~ N, does G_i ~ G_j imply H_i ~ H_j (H_v = M cap G_v)?
Idx4:=function(P)
  local hom,A,max,res,U,W;
  hom:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  A:=Image(hom); res:=[];
  for U in MaximalSubgroups(A) do
    for W in MaximalSubgroups(U) do
      if not ForAny(res,x->x=W) then Add(res,W); fi;
    od;
  od;
  return List(res,W->PreImage(hom,W));
end;;
stats:=rec(groups:=0,configs:=0,pairsGiso:=0,pairsHiso:=0,bad:=[],Hall:=0,Gall:=0,childcase:=[0,0]);
Run:=function(n,ids)
  local id,P,L,Cs,Vs,M,N,D,Gs,Hs,gi,hi,i,j,ga,ha;
  for id in ids do
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue; fi;
    stats.groups:=stats.groups+1;
    L:=Idx4(P);
    Cs:=Filtered(L,U->IsCyclic(P/U));
    Vs:=Filtered(L,U->not IsCyclic(P/U));
    for N in Vs do
      Gs:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
      gi:=List(Gs,IdGroup);
      for M in Cs do
        D:=Intersection(M,N);
        if Index(P,D)<>16 then continue; fi;
        if IdGroup(M)<>IdGroup(N) then continue; fi;
        stats.configs:=stats.configs+1;
        Hs:=List(Gs,X->Intersection(X,M));
        hi:=List(Hs,IdGroup);
        if Length(Set(gi))=1 then stats.Gall:=stats.Gall+1; fi;
        if Length(Set(hi))=1 then stats.Hall:=stats.Hall+1; fi;
        for i in [1..3] do for j in [i+1..3] do
          if gi[i]=gi[j] then
            stats.pairsGiso:=stats.pairsGiso+1;
            if hi[i]=hi[j] then stats.pairsHiso:=stats.pairsHiso+1;
            else Add(stats.bad,[n,id,gi,hi]); fi;
          fi;
        od; od;
      od;
    od;
  od;
end;;
Run(64,[1..267]);
Print("ORDER64 ",stats.groups," groups, ",stats.configs," configs, Gpairs ",stats.pairsGiso," Hiso ",stats.pairsHiso," Gall ",stats.Gall," Hall ",stats.Hall,"\n");
Print("bad64 ",Length(stats.bad)," first ",stats.bad{[1..Minimum(5,Length(stats.bad))]},"\n");
Run(128,[1..2328]);
Print("ORDER128 ",stats.groups," groups, ",stats.configs," configs, Gpairs ",stats.pairsGiso," Hiso ",stats.pairsHiso," Gall ",stats.Gall," Hall ",stats.Hall,"\n");
Print("bad ",Length(stats.bad)," first ",stats.bad{[1..Minimum(8,Length(stats.bad))]},"\n");
QUIT;
