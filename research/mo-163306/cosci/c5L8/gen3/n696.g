LoadPackage("smallgrp");
SizeScreen([4000,24]);
P := SmallGroup(128, 696);
Ns := Filtered(NormalSubgroups(P), N -> Index(P, N) = 4 and IdSmallGroup(P/N) = [4, 2]);
Ms := Filtered(NormalSubgroups(P), M -> Index(P, M) = 4 and IdSmallGroup(P/M) = [4, 1]);
nprint := 0;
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
    counts := List(Gs, G -> Length(NormalSubgroups(G)));
    maxab := List(Gs, G -> Collected(List(MaximalSubgroups(G), AbelianInvariants)));
    Print("norm ", counts, " maxabEqual ", maxab[1] = maxab[2] and maxab[2] = maxab[3], "\n");
    nprint := nprint + 1;
    if nprint >= 4 then break; fi;
  od;
  if nprint >= 4 then break; fi;
od;
