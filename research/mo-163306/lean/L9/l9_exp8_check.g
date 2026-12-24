cnt:=[0,0];;
for N in [32,64,128] do for n in [1..NrSmallGroups(N)] do
  G:=SmallGroup(N,n); ZG:=Centre(G);
  if IsElementaryAbelian(ZG) and not IsAbelian(G) then
    cnt[1]:=cnt[1]+1;
    Z2:=UpperCentralSeries(G)[Length(UpperCentralSeries(G))-2];
    if not IsSubgroup(Centralizer(G,FrattiniSubgroup(G)),Z2) then cnt[2]:=cnt[2]+1; Print("FAIL ",[N,n],"\n"); fi;
    if not IsSubgroup(FrattiniSubgroup(G),DerivedSubgroup(G)) then Print("DFAIL ",[N,n],"\n"); fi;
  fi;
od; od;
Print("L9 sentence2 check [groups with elem centre, fails] ",cnt,"\n");
QUIT;
