SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body2.g");
BuildP := function(hid, uid, cnt)
  local H, U, A, homs, S;
  H := SmallGroup(96, hid); U := SmallGroup(32, uid); A := AutomorphismGroup(U);
  homs := AllHomomorphismClasses(H, A);
  S := Image(IsomorphismPcGroup(SemidirectProduct(H, homs[cnt+1], U)));
  return S;
end;
Analyse := function(S, lab)
  local P, c, maxs, Ns, X, Y, N, M, Ms, ordstat;
  ordstat := G -> Collected(List(G, Order));
  P := SylowSubgroup(S, 2);
  c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), x -> Order(x) = 3);
  maxs := MaximalSubgroupClassReps(P); Ns := [];
  for X in maxs do Y := X^c; if Y <> X then N := Intersection(X, Y);
    if IsSubset(X^(c^2), N) and not ForAny(Ns, n -> n = N) then Add(Ns, N); fi; fi; od;
  Ms := KernelsC4(P);
  for N in Ns do
    if IsAbelian(N) or Size(DerivedSubgroup(N)) >= Size(DerivedSubgroup(P)) then continue; fi;
    for M in Ms do
      if Size(ClosureGroup(M,N)) <> Size(P) then continue; fi;
      if Size(DerivedSubgroup(M)) <> Size(DerivedSubgroup(N)) or AbelianInvariants(M) <> AbelianInvariants(N) then continue; fi;
      Print(lab, " IdP? |P|=", Size(P), " d(P)=", RankPGroup(P), " moved=", M^c<>M, "\n");
      Print("  IdM=", IdGroup(M), " IdN=", IdGroup(N), " cl=", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)],
        " M'=", StructureDescription(DerivedSubgroup(M)), " N'=", StructureDescription(DerivedSubgroup(N)),
        " |M'nN'|=", Size(Intersection(DerivedSubgroup(M), DerivedSubgroup(N))), "\n");
      Print("  ordM=", ordstat(M), " ordN=", ordstat(N), "\n");
      Print("  Z: ", AbelianInvariants(Centre(M)), " ", AbelianInvariants(Centre(N)), " P'=", AbelianInvariants(DerivedSubgroup(P)), " Z(P)=", AbelianInvariants(Centre(P)), "\n");
    od;
  od;
end;
Analyse(BuildP(70, 2, 19), "96_70/2/19");
Analyse(BuildP(71, 2, 1), "96_71/2/1");
QUIT;
