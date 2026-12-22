# Benchmark Centre(AutomorphismGroup) on a few order-256 stage-2 groups.
SizeScreen([200, 100]);;
Print("GAP ", GAPInfo.Version, "\n");
ids := [369, 52, 11, 547, 559, 580, 832, 3829, 6743];
for i in ids do
  t0 := Runtime();
  G := SmallGroup(256, i);
  A := AutomorphismGroup(G);
  t1 := Runtime();
  c := Size(Centre(A));
  t2 := Runtime();
  Print(i, " |A|=", Size(A), " c=", c, " aut_ms=", t1 - t0, " cent_ms=", t2 - t1, "\n");
od;
Print("BENCH DONE\n");
QUIT;
