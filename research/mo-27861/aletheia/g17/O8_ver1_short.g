Read("O8_core.g");;
for m in [3..5] do
  O8Search(3,8,m,[1..NrSmallGroups(3^m)],true);
od;
O8Search(3,8,6,[87,117,178],true);
QUIT_GAP(0);
