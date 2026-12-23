Read("census.g"); Read("G1_lib.g");
for n in [8,16,32,64,128] do
  aut := CensusOrders(n);
  for i in [1..NrSmallGroups(n)] do G1Check(n, i, aut[i]); od;
  Print("DONE ", n, " ", G1Count, "\n");
od;
aut := CensusOrders(256);
for i in [1..28046] do G1Check(256, i, aut[i]); od;
Print("DONE 256 part1 [1..28046] ", G1Count, "\n");
QUIT;
