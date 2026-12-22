SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Sanity check of Theorem 10: in every Case-2 triple (P,M,N) with M ~ N, the three groups
# H_i = M meet G_i (between D and M) must NOT all be isomorphic, else (N, D, phi(D)) would be a witness
# of order |P|/4, and none exists of order <= 256.  Also report how often two of three agree.
T10 := function(n, ids)
  local i, P, c4, v4, Ms, Ns, M, N, D, Gs, Hs, ids3, stats, k;
  c4 := CyclicGroup(4); v4 := ElementaryAbelianGroup(4);
  stats := rec(triples := 0, all3 := 0, two := 0, none := 0);
  for i in ids do
    P := SmallGroup(n, i);
    if Length(AbelianInvariants(P)) < 3 or Maximum(AbelianInvariants(P)) < 4 then continue; fi;
    Ms := List(GQuotients(P, c4), Kernel);
    Ns := List(GQuotients(P, v4), Kernel);
    for N in Ns do for M in Ms do
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      stats.triples := stats.triples + 1;
      Gs := Filtered(MaximalSubgroups(P), G -> IsSubset(G, N));
      Hs := List(Gs, G -> IdGroup(Intersection(G, M)));
      k := Length(Set(Hs));
      if k = 1 then stats.all3 := stats.all3 + 1; Print("ALL3 at ", [n,i], "\n");
      elif k = 2 then stats.two := stats.two + 1; else stats.none := stats.none + 1; fi;
    od; od;
  od;
  Print("n=", n, " Case-2 triples with M~N: ", stats.triples, "  H_i all iso: ", stats.all3,
        "  2+1: ", stats.two, "  all distinct: ", stats.none, "\n");
end;;
for n in [32, 64, 128] do T10(n, [1..NrSmallGroups(n)]); od;
QUIT;
