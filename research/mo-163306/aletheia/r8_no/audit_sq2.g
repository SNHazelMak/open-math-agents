SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
n:=0;; ex:=[];;
for i in [1..NrSmallGroups(128)] do
 P:=SmallGroup(128,i);
 if RankPGroup(P)<>2 then continue; fi;
 if not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then
  n:=n+1; if Length(ex)<6 then Add(ex,i); fi;
 fi;
od;;
Print("ord128 rank2 derived outside squares ",n," eg ",ex,"\n");;
n:=0;; ex:=[];;
for i in [601,1200] do
 P:=SmallGroup(128,i);
 if not IsSubgroup(Agemo(P,2,1),DerivedSubgroup(P)) then
  n:=n+1; if Length(ex)<4 then Add(ex,i); fi;
 fi;
od;;
Print("ord128 ids 601-1200 any derived outside squares ",n," eg ",ex,"\n");;
QUIT;