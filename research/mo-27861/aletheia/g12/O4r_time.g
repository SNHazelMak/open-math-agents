SizeScreen([200, 100]);;
LoadPackage("autpgrp");
ids := [8265, 8268, 8271, 8274, 8277, 8280, 8283, 8286, 8289, 8292, 16703, 32273, 39342, 15659, 46413, 56052];
t := Runtime();
for i in ids do
  t0 := Runtime();
  G := SmallGroup(256, i);
  A := AutomorphismGroup(G);
  c := Size(Centre(A));
  Print(i, " s=", Size(A), " c=", c, " ms=", Runtime() - t0, "\n");
  Unbind(A); Unbind(G);
od;
Print("TOTAL ", Runtime() - t, "\n");
QUIT;