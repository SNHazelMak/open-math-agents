# r10_no/coinv_check.g : test Lemma 2 (G^ab = (N/N')_g x C2 for an involution g outside an index-2 N).
SizeScreen([4000,24]);
start := Runtime(); tested := 0; fails := 0;
for n in [16, 32, 64] do
  for i in [1 .. NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    for N in Filtered(MaximalSubgroups(G), x -> Index(G, x) = 2) do
      g := First(Elements(G), x -> not x in N and Order(x) = 2);
      if g = fail then continue; fi;
      F := DerivedSubgroup(N);
      hom := NaturalHomomorphismByNormalSubgroup(N, F);
      Y := Image(hom);
      imgs := List(GeneratorsOfGroup(N), y -> Image(hom, y^-1 * y^g));
      co := AbelianInvariants(Y / Subgroup(Y, imgs));
      tested := tested + 1;
      if AbelianInvariants(G) <> SortedList(Concatenation(co, [2])) then fails := fails + 1; fi;
    od;
  od;
od;
Print("tested ", tested, " failures ", fails, " CPU ms ", Runtime() - start, "\nDONE coinv_check.g\n");
QUIT;
