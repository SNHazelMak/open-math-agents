SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
st:=Runtime();; cnt:=0;; pairs:=0;; bad:=0;;
for n in [64,128] do
 for i in [1..NrSmallGroups(n)] do
  if Runtime()-st>240000 then break; fi;
  P:=SmallGroup(n,i); XX:=DerivedSubgroup(P);
  if Size(XX)<4 then continue; fi;
  L:=Filtered(NormalSubgroups(P),H->IsSubgroup(XX,H) and Size(H)>=4 and RankPGroup(H)=2);
  for H in L do
    cnt:=cnt+1;
    if not IsSubgroup(FrattiniSubgroup(H),CommutatorSubgroup(XX,H)) then bad:=bad+1; Print("BAD1 ",[n,i],"\n"); fi;
  od;
  for H in L do for F in L do
    pairs:=pairs+1;
    if not IsSubgroup(Intersection(FrattiniSubgroup(H),FrattiniSubgroup(F)),CommutatorSubgroup(H,F)) then bad:=bad+1; Print("BAD2 ",[n,i],"\n"); fi;
  od; od;
 od;
 Print("n=",n," reached i=",i," normal H tested=",cnt," pairs=",pairs," bad=",bad," ms=",Runtime()-st,"\n");
od;
QUIT;
