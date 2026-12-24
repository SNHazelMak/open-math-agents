LoadPackage("smallgrp");
SizeScreen([4000,24]);
sig := function(G)
  return [
    NilpotencyClassOfGroup(G),
    Size(Centre(G)),
    Size(DerivedSubgroup(G)),
    Number(Elements(G), x -> Order(x) = 2),
    Length(ConjugacyClasses(G)),
    Length(NormalSubgroups(G)),
    Exponent(G),
    Collected(List(MaximalSubgroups(G), AbelianInvariants))
  ];
end;
Scan := function(ord)
  local i, nG, P, Ns, N, Ms, M, Gs, g, sigs, eq, names, k, hit;
  names := ["class", "Z", "der", "inv", "cc", "norm", "exp", "maxab"];
  eq := List([1..8], x -> 0);
  hit := 0;
  nG := NrSmallGroups(ord);
  for i in [1..nG] do
    P := SmallGroup(ord, i);
    Ns := Filtered(NormalSubgroups(P), N -> Index(P, N) = 4 and IdSmallGroup(P/N) = [4, 2]);
    Ms := Filtered(NormalSubgroups(P), M -> Index(P, M) = 4 and IdSmallGroup(P/M) = [4, 1]);
    for N in Ns do
      for M in Ms do
        if M = N or Index(P, Intersection(M, N)) <> 16 then continue; fi;
        if IdSmallGroup(M) <> IdSmallGroup(N) then continue; fi;
        Gs := [];
        for g in Elements(P) do
          if g in N then continue; fi;
          if ForAll(Gs, H -> not (g in H)) then Add(Gs, ClosureGroup(N, g)); fi;
          if Length(Gs) = 3 then break; fi;
        od;
        sigs := List(Gs, sig);
        hit := hit + 1;
        for k in [1..8] do
          if sigs[1][k] = sigs[2][k] and sigs[2][k] = sigs[3][k] then eq[k] := eq[k] + 1; fi;
        od;
      od;
    od;
  od;
  Print("ORDER ", ord, " pairs ", hit, "\n");
  for k in [1..8] do Print("  equal ", names[k], " ", eq[k], "\n"); od;
end;
Scan(32);
Scan(64);
