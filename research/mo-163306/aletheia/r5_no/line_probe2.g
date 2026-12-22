# For the first matching (N,M) of each near-miss candidate: compare c(P)=C_M(D)D/D, ker(beta), ker(q) with the odd line.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;

Probe2 := function(name, P)
  local Ms, tt, maxsub, tr, N, M, D, G, Mv, invN, R, W, t, v, xs, betaIn, qIn, cIn, done, Pd;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Pd := DerivedSubgroup(P);
  Ms := EvKernelsToC4(P); tt := EvTriples(P); maxsub := tt[1];
  done := false;
  for tr in tt[2] do
    if done then break; fi;
    N := tr[1]; if IsAbelian(N) then continue; fi;
    invN := EvInv(N);
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) or EvInv(M) <> invN then continue; fi;
      D := Intersection(M, N);
      G := List(tr[2], i -> maxsub[i]);
      Mv := List(G, g -> Intersection(g, M));
      t := First(GeneratorsOfGroup(N), g -> not g in ClosureGroup(D, List(GeneratorsOfGroup(N), h -> h^2)));
      if t = fail then t := First(Elements(N), g -> Order(g) > 1 and not g^2 in D); fi;
      R := NormalClosure(P, ClosureGroup(ClosureGroup(DerivedSubgroup(M), DerivedSubgroup(N)), CommutatorSubgroup(D, P)));
      W := ClosureGroup(Agemo(D, 2, 1), DerivedSubgroup(M));
      for v in [1..3] do
        xs := First(Elements(Mv[v]), g -> not g in D);
        betaIn := Comm(xs, t) in R;
        qIn := xs^2 in W;
        cIn := IsSubset(Mv[v], Centralizer(M, D));
        Print(name, " line ", v, ": invol(G_v)=", Number(Elements(G[v]), g -> Order(g) = 2),
              " Phi^ab=", AbelianInvariants(FrattiniSubgroup(G[v])), " c(P)<=v:", cIn,
              " beta(v)=0:", betaIn, " q(v)=0:", qIn, " |P':R|=", Size(Pd)/Size(R),
              " D abelian:", IsAbelian(D), " |Z(D)|=", Size(Centre(D)), " |D|=", Size(D), "\n");
      od;
      done := true; break;
    od;
  od;
end;

for f in ["g9_A1", "g9_B1", "g10_B2", "g10_A1"] do
  Read(Concatenation("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/", f, ".g"));
  Probe2(f, Candidate());
od;
QUIT;
