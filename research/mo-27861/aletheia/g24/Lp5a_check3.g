Read("../screenlib.g");; ScreenSelfTest();; Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
# odd primes: all groups of order p^k (k<=5 for p=3, k<=4 for p=5) whose Aut is a p-group
for nn in [27,81,243,125,625] do
  pp:=SmallestRootInt(nn);
  ids:=Filtered([1..NrSmallGroups(nn)],i->not IsAbelian(SmallGroup(nn,i)) and IsPGroup(AutSucc(SmallGroup(nn,i))));
  Print("IDS ",nn," ",ids,"\n");
  Lp5aRun(nn,ids);
od;
ScreenPass();
