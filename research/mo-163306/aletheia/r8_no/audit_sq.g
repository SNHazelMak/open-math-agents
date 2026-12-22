SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
n:=0;; ex:=[];;
for i in [1..NrSmallGroups(32)] do
 P:=SmallGroup(32,i);
 if not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then
  n:=n+1; if Length(ex)<4 then Add(ex,i); fi;
 fi;
od;;
Print("ord32 derived not in squares ",n," eg ",ex,"\n");;
n:=0;; ex:=[];;
for i in [1..600] do
 P:=SmallGroup(128,i);
 if not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then
  n:=n+1; if Length(ex)<4 then Add(ex,i); fi;
 fi;
od;;
Print("ord128 first600 derived not in squares ",n," eg ",ex,"\n");;
# rank-2 derived kernel with H' not in H^2, if any at order 32-64
m:=0;;
for n0 in [16,32,64] do
 for i in [1..NrSmallGroups(n0)] do
  P:=SmallGroup(n0,i);
  if RankPGroup(P)=2 and not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then
   m:=m+1; Print("rank2 ",n0," ",i,"\n");
  fi;
 od;
od;;
Print("rank2 with derived outside squares ",m,"\n");;
QUIT;