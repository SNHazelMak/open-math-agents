SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Screen for the generic core of Lemma T (L7 partialOne draft, section 2):
# N a 2-group, C abelian normal in N, y in N with yC central in N/C and
# [C,N] <= C_C(y).  Claim: [C,y] <= C_C(N), c -> [c,y] is a homomorphism
# with kernel C_C(y), and (q-1)(y-1) = (y-1)(q-1) = 0 on C for all q in N.
tests := 0; fails := 0;
for n in [16, 32, 64] do
  for id in [1..NrSmallGroups(n)] do
    N := SmallGroup(n, id);
    if IsAbelian(N) then continue; fi;
    for C in List(NormalSubgroups(N)) do
      if not IsAbelian(C) or Size(C) = 1 or Size(C) = n then continue; fi;
      CN := CommutatorSubgroup(C, N);
      for cl in ConjugacyClasses(N) do
        y := Representative(cl);
        if y in C then continue; fi;
        if not ForAll(GeneratorsOfGroup(N), x -> Comm(y, x) in C) then continue; fi;
        Cy := Centralizer(C, y);
        if not IsSubset(Cy, CN) then continue; fi;
        tests := tests + 1;
        img := Set(List(AsList(C), c -> Comm(c, y)));
        ok := ForAll(img, u -> ForAll(GeneratorsOfGroup(N), x -> u^x = u));
        ok := ok and Size(img) * Size(Cy) = Size(C);
        ok := ok and ForAll(GeneratorsOfGroup(C), c -> ForAll(GeneratorsOfGroup(N),
                q -> Comm(Comm(c, q), y) = One(N) and Comm(Comm(c, y), q) = One(N)));
        if not ok then fails := fails + 1; Print("FAIL ", [n, id], "\n"); fi;
      od;
    od;
  od;
  Print("order ", n, " tests ", tests, " fails ", fails, "\n");
od;
QUIT;
