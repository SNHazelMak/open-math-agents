Read("census.g"); Read("G1_lib.g");
aut := CensusOrders(256);
for i in [28047..56092] do G1Check(256, i, aut[i]); od;
Print("DONE 256 part2 [28047..56092] ", G1Count, "\n");
QUIT;
