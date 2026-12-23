# Lp5a_rev check1a: reproduce (D) for orders 8-64, the 28 listed order-729 ids,
# and the vacuous odd scans.  Uses the actual AutSucc group throughout.
Read("../screenlib.g");; ScreenSelfTest();;
Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
for b in LPG3_IDS do
  if b[1]<>128 then Lp5aRun(b[1],b[2]); fi;
od;
for nn in [27,81,243,125,625] do
  ids:=Filtered([1..NrSmallGroups(nn)],i->not IsAbelian(SmallGroup(nn,i)) and IsPGroup(AutSucc(SmallGroup(nn,i))));
  Print("IDS ",nn," ",ids,"\n");
  Lp5aRun(nn,ids);
od;
ScreenPass();
