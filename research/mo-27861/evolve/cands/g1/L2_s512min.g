LoadPackage("autpgrp");
L2best := fail; L2r := infinity;
for L2i in [1000, 7777, 23456, 100001, 400000, 1000003, 2500000, 5000000, 7500000, 9000000, 10000000, 10400000] do
  L2G := SmallGroup(512, L2i);
  if Size(Centre(L2G)) > 1 and not IsAbelian(L2G) then
    L2a := AutomorphismGroupPGroup(L2G).size;
    if L2a < L2r then L2r := L2a; L2best := L2G; fi;
  fi;
od;
CAND := L2best;
