# O1_check1.g  (GAP 4.16.1)
# Verify the cycle theorem on every KNOWN cycle (period 1 = fixed points G ~ Aut G, the
# theorem applies verbatim with n = 1).  For each G we check:
#   T1  |Aut G / F(Aut G)| = |G / F(G)|           (equivalently Aut G = Inn G * F(Aut G))
#   T1' Out G is nilpotent (computed directly as Aut/Inn)
#   T2  G^infty meets Z(G) trivially
#   T3  |Aut G / R(Aut G)| = |G / R(G)| and every automorphism of G induces an INNER
#       automorphism of G/R(G) (checked generator by generator)
#   T4  |Out G| = |Z G|   (the n = 1 case of prod |Out| = prod |Z|)
OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O1_check1.out";
PrintTo(OUT, "GAP ", GAPInfo.Version, "\n");

Check := function(name, G)
  local A, iso, P, Inn, isfix, gens, R, nat, Q, ok3, a, b, t1, t1b, t2, t3, t4;
  G := Image(IsomorphismPermGroup(G));
  A := AutomorphismGroup(G);
  iso := IsomorphismPermGroup(A);
  P := Image(iso);
  Inn := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  isfix := IsomorphismGroups(G, P) <> fail;
  t1 := Index(P, FittingSubgroup(P)) = Index(G, FittingSubgroup(G));
  t1b := IsNilpotentGroup(FactorGroup(P, Inn));
  t2 := IsTrivial(Intersection(PerfectResiduum(G), Centre(G)));
  R := RadicalGroup(G);
  nat := NaturalHomomorphismByNormalSubgroup(G, R);
  Q := Image(nat);
  gens := GeneratorsOfGroup(G);
  ok3 := Index(P, RadicalGroup(P)) = Index(G, R);
  if not IsTrivial(Q) then
    for a in GeneratorsOfGroup(A) do
      b := GroupHomomorphismByImages(Q, Q, List(gens, g -> Image(nat, g)),
                                     List(gens, g -> Image(nat, Image(a, g))));
      if not IsInnerAutomorphism(b) then ok3 := false; fi;
    od;
  fi;
  t3 := ok3;
  t4 := Index(P, Inn) = Size(Centre(G));
  AppendTo(OUT, name, " |G|=", Size(G), " |Z|=", Size(Centre(G)), " fixed=", isfix,
    " |Out|=", Index(P, Inn), " |G/F|=", Index(G, FittingSubgroup(G)),
    " |G/R|=", Index(G, R), " T1=", t1, " OutNilp=", t1b, " T2=", t2, " T3=", t3, " T4=", t4, "\n");
end;

for id in [[8,3],[12,4],[40,12],[48,48],[84,7],[108,26],[220,7],[240,189],[312,45],
           [432,533],[640,21536],[864,4661],[24,12],[42,1],[120,34],[168,43]] do
  Check(Concatenation("SmallGroup", String(id)), SmallGroup(id[1], id[2]));
od;
Check("S7xC2", DirectProduct(SymmetricGroup(7), CyclicGroup(IsPermGroup, 2)));
Check("S6xC2", DirectProduct(SymmetricGroup(6), CyclicGroup(IsPermGroup, 2)));
AppendTo(OUT, "DONE\n");
QUIT;
