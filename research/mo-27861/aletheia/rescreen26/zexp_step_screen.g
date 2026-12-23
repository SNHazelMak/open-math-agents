Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

ZExpScreen := function(strictForAll)
  local range, p, k, n, count, i, G, m, A, a, b, abelian, slot,
        hits, total, equalities, scanned;
  total := [0, 0];
  equalities := 0;
  scanned := 0;
  for range in [[2,7], [3,6], [5,5]] do
    p := range[1];
    for k in [1..range[2]] do
      n := p^k;
      count := NumberSmallGroups(n);
      hits := [0, 0];
      for i in [1..count] do
        G := SmallGroup(n,i);
        scanned := scanned + 1;
        if IsCyclic(G) then continue; fi;
        # Filter by the actual automorphism order before converting to a pc group.
        m := Size(AutomorphismGroup(G));
        if m <> 1 and (m mod p <> 0 or not IsPrimePowerInt(m)) then
          continue;
        fi;
        A := AutSucc(G);
        if Size(A) <> m then ScreenFail("inconsistent Aut order"); fi;
        abelian := IsAbelian(G);
        if abelian then slot := 1; else slot := 2; fi;
        hits[slot] := hits[slot] + 1;
        a := Exponent(Center(A));
        b := Exponent(Center(G));
        if a = b then equalities := equalities + 1; fi;
        if a > b or ((abelian or strictForAll) and a = b) then
          ScreenFail(Concatenation("SmallGroup", String([n,i]),
            " abelian=", String(abelian), " |Aut|=", String(m),
            " exp(Z(Aut))=", String(a), " exp(Z(P))=", String(b)));
        fi;
      od;
      total := total + hits;
      Print("order=", n, " scanned=", count, " abelian=", hits[1],
            " nonabelian=", hits[2], "\n");
    od;
  od;
  Print("total scanned=", scanned, " abelian=", total[1],
        " nonabelian=", total[2], " equalities=", equalities, "\n");
  if 0 in total then ScreenFail("missing hypothesis class"); fi;
end;;

ZExpScreen(false);
ScreenPass();
