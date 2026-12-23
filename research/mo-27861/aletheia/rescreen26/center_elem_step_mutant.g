Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CheckCenterStep := function(p, limit)
  local k, n, i, G, e, a, A, Z, z, count, total;
  total := 0;
  for k in [1..limit] do
    n := p^k;
    count := 0;
    for i in [1..NumberSmallGroups(n)] do
      G := SmallGroup(n, i);
      if IsCyclic(G) then continue; fi;
      e := Exponent(Center(G));
      if e > p^2 then continue; fi;
      # Filter by order before converting the automorphism group.
      a := Size(AutomorphismGroup(G));
      if not ForAll(FactorsInt(a), q -> q = p) then continue; fi;
      A := AutSucc(G);
      if Size(A) <> a then ScreenFail("Aut order mismatch"); fi;
      Z := Center(A);
      # The center is abelian, so testing its generators suffices.
      for z in GeneratorsOfGroup(Z) do
        if not IsOne(z^p) then
          ScreenFail(Concatenation("P=", String([n,i]), " exp(Z(P))=", String(e),
            " |Aut(P)|=", String(a), " central automorphism order=", String(Order(z))));
        fi;
      od;
      count := count + 1;
    od;
    Print("order=", n, " instances=", count, "\n");
    total := total + count;
  od;
  Print("p=", p, " instances=", total, "\n");
  return total;
end;;

counts := [CheckCenterStep(2,7), CheckCenterStep(3,6), CheckCenterStep(5,5)];;
Print("Total instances=", Sum(counts), "\n");
if Sum(counts) = 0 then ScreenFail("no qualifying groups"); fi;
ScreenPass();
