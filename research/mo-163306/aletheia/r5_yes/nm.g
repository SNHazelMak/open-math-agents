# Analyse the stage-5 near pairs of cand_96_71_64_56.g: all invariants of R5Inv plus coset counts.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r5_yes/census.g");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r5_yes/cand_96_71_64_56.g");;
SizeScreen([4000,24]);;
H := SmallGroup(96, 71);; U := SmallGroup(64, 56);; A := AutomorphismGroup(U);;
homs := AllHomomorphismClasses(H, A);;
S := Image(IsomorphismPcGroup(SemidirectProduct(H, homs[2], U)));;
P := SylowSubgroup(S, 2);; c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), XX -> Order(XX) = 3);;
Print("|P|=", Size(P), " |P'|=", Size(DerivedSubgroup(P)), " class=", NilpotencyClassOfGroup(P), " d=", RankPGroup(P),
      " U=", StructureDescription(U), " ab(U)=", AbelianInvariants(U), "\n");
Ns := [];;
for XX in MaximalSubgroupClassReps(P) do
  Y := XX^c;
  if Y <> XX then N := Intersection(XX, Y);
    if IsSubset(XX^(c^2), N) and not ForAny(Ns, n -> n = N) then Add(Ns, N); fi; fi;
od;
Ms := R5KernelsC4(P);;
Prof := function(XX) return List([1..4], k -> Number(XX, XX -> XX^(2^k) = One(XX))); end;;
done := 0;;
for N in Ns do
  if IsAbelian(N) or Size(DerivedSubgroup(N)) < 4 or Size(DerivedSubgroup(N)) >= Size(DerivedSubgroup(P)) then continue; fi;
  for M in Ms do
    if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
    if ForAny([1..4], i -> R5Inv(M, i) <> R5Inv(N, i)) then continue; fi;
    D := Intersection(M, N);
    Print("PAIR moved=", M^c <> M, " tauD=", D^c = D, " |D|=", Size(D), " D=", AbelianInvariants(D), "\n");
    for i in [5..9] do Print("  ", R5NAMES[i], ": M=", R5Inv(M, i), " N=", R5Inv(N, i), "\n"); od;
    Print("  c_k k=1..4: M=", Prof(M), " N=", Prof(N), "\n");
    Print("  M'=", AbelianInvariants(DerivedSubgroup(M)), " N'=", AbelianInvariants(DerivedSubgroup(N)),
          " |Z(P)|=", Size(Centre(P)), " M'=N'? ", DerivedSubgroup(M) = DerivedSubgroup(N), "\n");
    Print("  Phi^ab: M=", AbelianInvariants(FrattiniSubgroup(M)), " N=", AbelianInvariants(FrattiniSubgroup(N)),
          "  Omega1 sizes: M=", Size(Subgroup(M, Filtered(M, XX -> XX^2 = One(M)))),
          " N=", Size(Subgroup(N, Filtered(N, XX -> XX^2 = One(N)))), "\n");
    Print("  Z(M) <= D? ", IsSubset(D, Centre(M)), "  Z(N) <= D? ", IsSubset(D, Centre(N)), "\n");
    done := done + 1;
    if done >= 3 then break; fi;
  od;
  if done >= 3 then break; fi;
od;
QUIT;
