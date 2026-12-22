# Probe the 2+1 phenomenon: for each near-miss candidate locate (N, M) with matching invariants,
# then for each of the three lines v compute data on G_v and on M_v = M cap G_v, and P-intrinsic candidates for v0.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;

Probe := function(name, P)
  local Ms, invMs, tt, maxsub, tr, N, j, M, D, invN, G, Mv, v, i, data, inv, Z, cls, invG, diffs;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Print("=== ", name, " |P|=", Size(P), " class ", NilpotencyClassOfGroup(P), " d=", RankPGroup(P), "\n");
  Ms := EvKernelsToC4(P);
  invMs := List(Ms, EvInv);
  tt := EvTriples(P);
  maxsub := tt[1];
  for tr in tt[2] do
    N := tr[1];
    if IsAbelian(N) then continue; fi;
    invN := EvInv(N);
    for j in [1..Length(Ms)] do
      M := Ms[j];
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      if invMs[j] <> invN then continue; fi;
      D := Intersection(M, N);
      G := List(tr[2], i -> maxsub[i]);
      Mv := List(G, g -> Intersection(g, M));
      invG := List(G, EvInv);
      Print("-- N found: |N|=", Size(N), " M'=", AbelianInvariants(DerivedSubgroup(M)),
            " N'=", AbelianInvariants(DerivedSubgroup(N)), " class(M)=", NilpotencyClassOfGroup(M),
            " |M'N'|=", Size(ClosureGroup(DerivedSubgroup(M), DerivedSubgroup(N))),
            " |M'capN'|=", Size(Intersection(DerivedSubgroup(M), DerivedSubgroup(N))),
            " P'=", AbelianInvariants(DerivedSubgroup(P)), "\n");
      for v in [1..3] do
        diffs := Filtered([1..Length(invG[v])], i -> ForAny([1..3], w -> invG[w][i] <> invG[v][i]));
        Print(" line ", v, ": invol(G_v)=", Size(Filtered(Elements(Omega(G[v],2,1)), x -> Order(x) = 2)),
              " invol(G_v\\N)=", Number(Filtered(Elements(G[v]), x -> Order(x) = 2), x -> not x in N),
              " |Om1(G)|=", Size(Omega(G[v],2,1)),
              " G^ab=", AbelianInvariants(G[v]), " Phi^ab=", AbelianInvariants(FrattiniSubgroup(G[v])),
              " Z(G)=", AbelianInvariants(Centre(G[v])), " G'=", AbelianInvariants(DerivedSubgroup(G[v])),
              " LCS=", List(LowerCentralSeries(G[v]), Size), "\n");
        Print("    Mv: Mv'=", AbelianInvariants(DerivedSubgroup(Mv[v])), " Z(Mv)=", AbelianInvariants(Centre(Mv[v])),
              " Mv^ab=", AbelianInvariants(Mv[v]), " |Om1(Mv)|=", Size(Omega(Mv[v],2,1)),
              " invol(Mv\\D)=", Number(Filtered(Elements(Mv[v]), x -> Order(x) = 2), x -> not x in D),
              " Mv>=C_M(M')?", IsSubset(Mv[v], Centralizer(M, DerivedSubgroup(M))),
              " Mv>=C_M(N')?", IsSubset(Mv[v], Centralizer(M, DerivedSubgroup(N))),
              " Mv>=C_M(Z(N))?", IsSubset(Mv[v], Centralizer(M, Centre(N))),
              " Mv>=C_M(D)?", IsSubset(Mv[v], Centralizer(M, D)),
              " Mv>=McapZ2(P)D?", IsSubset(Mv[v], ClosureGroup(D, Intersection(M, UpperCentralSeries(P)[Length(UpperCentralSeries(P))-2]))),
              " G_v cent N^ab?", IsSubset(DerivedSubgroup(N), CommutatorSubgroup(N, G[v])),
              " G_v cent N'?", IsSubset(Centralizer(P, DerivedSubgroup(N)), G[v]),
              " G_v cent Z(N)?", IsSubset(Centralizer(P, Centre(N)), G[v]),
              " G_v cent D/D'?", IsSubset(DerivedSubgroup(D), CommutatorSubgroup(D, G[v])),
              " |[Mv,N]|=", Size(CommutatorSubgroup(Mv[v], N)),
              " |[Mv,Mv]|=", Size(DerivedSubgroup(Mv[v])),
              " Mv^2=", Size(Agemo(Mv[v],2,1)), "\n");
        Print("    invariant positions differing: ", diffs, "\n");
      od;
    od;
  od;
end;

for f in ["g9_A1", "g9_B1", "g10_B2", "g10_A1"] do
  Read(Concatenation("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/", f, ".g"));
  Probe(f, Candidate());
od;
QUIT;
