SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
bad:=[];; seen:=0; triv:=0;;
TestP:=function(P)
 local N,M,D,F,u,d,q,S,g,hit;
 if not IsPGroup(P) or RankPGroup(P)<3 then return; fi;
 for N in NormalSubgroups(P) do
  if Index(P,N)<>4 or not IsElementaryAbelian(P/N) then continue; fi;
  F:=DerivedSubgroup(N);
  if not IsSubgroup(F,CommutatorSubgroup(N,P)) then continue; fi;
  triv:=triv+1;
  S:=Agemo(N,2,1);
  for M in NormalSubgroups(P) do
   if Index(P,M)<>4 or not IsCyclic(P/M) or ClosureGroup(M,N)<>P then continue; fi;
   D:=Intersection(M,N);
   hit:=false;
   for g in GeneratorsOfGroup(M) do
    if g in D then continue; fi;
    u:=g;
    for d in GeneratorsOfGroup(D) do
     q:=(u*d)^2*u^-2;
     if not q in S then
      Add(bad,[Size(P),IdGroup(P)]);
      hit:=true; break;
     fi;
    od;
    if hit then break; fi;
   od;
   seen:=seen+1;
   if hit or seen>=30 then return; fi;
  od;
  if seen>=30 or Length(bad)>0 then return; fi;
 od;
end;;
for n in [32,64] do
 for i in [1..NrSmallGroups(n)] do
  TestP(SmallGroup(n,i));
  if Length(bad)>0 then break; fi;
 od;
 if Length(bad)>0 then break; fi;
od;;
Print("trivial markings seen ",seen," trivN ",triv," square-lift failures ",bad,"\n");;
QUIT;