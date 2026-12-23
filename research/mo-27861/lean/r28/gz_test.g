Classify := function(P, p)
  local res, M, A, g, N, C, bad, Z;
  Z := Centre(P);
  res := [];
  for M in MaximalSubgroups(P) do
    C := Centralizer(P, M);
    if not IsSubset(M, C) then Add(res, "cent"); continue; fi;
    A := Centre(M);
    g := First(GeneratorsOfGroup(P), x -> not x in M);
    N := List(GeneratorsOfGroup(A), a -> Product(List([0..p-1], i -> a^(g^i))));
    if ForAll(N, x -> x = One(P)) then Add(res, "good"); else Add(res, "bad"); fi;
  od;
  return res;
end;
RunT := function(p, nmax)
  local n, i, P, r, cnt, allbad, d, z2;
  for n in [3..nmax] do
    cnt := 0; allbad := 0;
    for i in [1..NrSmallGroups(p^n)] do
      P := SmallGroup(p^n, i);
      if IsAbelian(P) or Size(Centre(P)) <> p then continue; fi;
      cnt := cnt + 1;
      r := Classify(P, p);
      if not ("good" in r or "cent" in r) then
        allbad := allbad + 1;
        d := Length(MinimalGeneratingSet(P));
        Print("ALLBAD ", [p,n,i], " d=", d, " |Z2|=", Size(UpperCentralSeriesOfGroup(P)[Length(UpperCentralSeriesOfGroup(P))-2]), " ", StructureDescription(P), "\n");
      fi;
    od;
    Print("p=",p," n=",n," groups=",cnt," allbad=",allbad,"\n");
  od;
end;
RunT(2, 6);
RunT(3, 5);
RunT(5, 4);
QUIT;

