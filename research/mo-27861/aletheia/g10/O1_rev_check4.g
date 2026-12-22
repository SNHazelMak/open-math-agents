# O1_rev_check4.g  (GAP 4.16.1)
# Witness that radical equality does not give the prime-by-prime formula, and that
# radical-index equality is strictly stronger than solubility of Out.
# Corrected Lemma 1(2): at radical equality, Out is soluble and A = Inn * R(A).
# The deleted assertion Out_p ~= O_p(A)/O_p(Inn) is tested and expected to FAIL
# for A4 (p=2) and Q8 (p=3).
OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O1_rev_check4.out";
PrintTo(OUT, "GAP ", GAPInfo.Version, "\n");

Report := function(name, G)
  local A, iso, B, Inn, Z, F, R, FB, RB, O, p, x, y, z, bad, eqF, eqR, sol, closure;
  G := Image(IsomorphismPermGroup(G));
  A := AutomorphismGroup(G);
  iso := IsomorphismPermGroup(A);
  B := Image(iso);
  Inn := Image(iso, InnerAutomorphismsAutomorphismGroup(A));
  Z := Centre(G);
  F := FittingSubgroup(G); R := RadicalGroup(G);
  FB := FittingSubgroup(B); RB := RadicalGroup(B);
  O := FactorGroup(B, Inn);
  eqF := Index(G, F) = Index(B, FB);
  eqR := Index(G, R) = Index(B, RB);
  sol := IsSolvableGroup(O);
  closure := Size(ClosureGroup(Inn, RB)) = Size(B);
  bad := [];
  for p in Filtered(Set(FactorsInt(Size(G) * Size(B) * Size(O))), IsPrimeInt) do
    x := PCore(G, p); y := PCore(B, p); z := PCore(O, p);
    if Index(y, Intersection(Inn, y)) <> Size(z) then Add(bad, p); fi;
  od;
  AppendTo(OUT, name,
    " |G|=", Size(G), " |A|=", Size(B),
    " |G/F|=", Index(G, F), " |A/F|=", Index(B, FB), " eqF=", eqF,
    " |G/R|=", Index(G, R), " |A/R|=", Index(B, RB), " eqR=", eqR,
    " |Out|=", Size(O), " OutSol=", sol, " Inn*R(A)=A=", closure,
    " p-core mismatch=", bad, "\n");
end;

Report("A4", AlternatingGroup(4));
Report("Q8", QuaternionGroup(8));
Report("S3", SymmetricGroup(3));
Report("S6xC2", DirectProduct(SymmetricGroup(6), CyclicGroup(IsPermGroup, 2)));
Report("D8", DihedralGroup(8));
AppendTo(OUT, "DONE\n");
QUIT;
