LoadPackage("smallgrp");
SizeScreen([4000,24]);
conj := function(P, N)
  local Gs, autos, A, i, outs, g, a;
  Gs := [];
  for g in Elements(P) do
    if g in N then continue; fi;
    if ForAll(Gs, H -> not (g in H)) then Add(Gs, g); fi;
    if Length(Gs) = 3 then break; fi;
  od;
  A := AutomorphismGroup(N);
  autos := [];
  for g in Gs do
    a := GroupHomomorphismByImages(N, N, GeneratorsOfGroup(N), List(GeneratorsOfGroup(N), x -> x^g));
    if a = fail then return fail; fi;
    Add(autos, a);
  od;
  outs := List(autos, a -> Image(NaturalHomomorphismByNormalSubgroup(A, InnerAutomorphismsAutomorphismGroup(A)), a));
  return Length(Set(outs));
end;
eq := 0; tot := 0; fails := 0;
for id in [1..NrSmallGroups(32)] do
  P := SmallGroup(32, id);
  for N in Filtered(NormalSubgroups(P), N -> Index(P, N) = 4 and IdSmallGroup(P/N) = [4, 2]) do
    for M in Filtered(NormalSubgroups(P), M -> Index(P, M) = 4 and IdSmallGroup(P/M) = [4, 1]) do
      if Index(P, Intersection(M, N)) <> 16 then continue; fi;
      if IdSmallGroup(M) <> IdSmallGroup(N) then continue; fi;
      tot := tot + 1;
      r := conj(P, N);
      if r = fail then fails := fails + 1;
      elif r = 1 then eq := eq + 1; Print("conjugate ", id, "\n"); fi;
    od;
  od;
od;
Print("tot ", tot, " allConjugate ", eq, " fails ", fails, "\n");
