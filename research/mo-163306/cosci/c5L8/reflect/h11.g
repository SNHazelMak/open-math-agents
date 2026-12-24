Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c5L8/reflect/survey.g");
Agemo1 := X -> Subgroup(X, List(AsList(X), x -> x^2));
H11 := function(n, rng)
  local i, P, L, M, N, D, cm, cn, tot, neq, t0;
  tot := 0; neq := 0; t0 := Runtime();
  for i in rng do
    if Runtime() - t0 > 600000 then Print("TIMECAP ", i, "\n"); break; fi;
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) < 3 or not ForAny(AbelianInvariants(P), x -> x >= 4) then continue; fi;
    L := Idx4(P);
    for M in L[1] do for N in L[2] do
      if Size(ClosureGroup(M,N)) <> n or IdGroup(M) <> IdGroup(N) then continue; fi;
      tot := tot + 1; D := Intersection(M,N);
      cm := Intersection(Centralizer(M, Agemo1(M)), D); cn := Intersection(Centralizer(N, Agemo1(N)), D);
      if cm <> cn then neq := neq + 1; if neq <= 3 then Print("H11 K-step fails: P=", [n,i], " IdM=", IdGroup(M), " |C_M(O1M) cap D|=", Size(cm), " |C_N(O1N) cap D|=", Size(cn), "\n"); fi; fi;
    od; od;
  od;
  Print("H11 order ", n, " configs ", tot, " unequal ", neq, "\n");
end;
H11(64,[1..267]); H11(128,[1..2328]);
QUIT;
