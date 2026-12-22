Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

C3Check := function(expectedMinimum)
  local count, ratios, n, i, P, a, ratio;
  count := 0;
  ratios := [];
  for n in [3^6, 3^7] do
    for i in [1..NumberSmallGroups(n)] do
      P := SmallGroup(n, i);
      # Burnside's basis theorem: two generators iff the Frattini quotient
      # has order 9 (cyclic groups cannot meet the class condition).
      if Index(P, FrattiniSubgroup(P)) = 9 and
         NilpotencyClassOfGroup(P) >= 3 and Size(Center(P)) >= 9 then
        count := count + 1;
        a := Size(AutomorphismGroup(P));
        if a = 1 or Set(FactorsInt(a)) = [3] then
          ratio := a / Size(P);
          if ratio <= 1 then
            ScreenFail(Concatenation("No strict growth at ", String([n,i]),
                                     ": ratio ", String(ratio)));
          fi;
          Add(ratios, ratio);
        fi;
      fi;
    od;
    Print("Through order ", n, ": eligible=", count,
          ", 3-group successors=", Length(ratios), "\n");
  od;
  if count <> 318 then ScreenFail("Expected 318 eligible groups"); fi;
  if Length(ratios) <> 49 then ScreenFail("Expected 49 3-group successors"); fi;
  Print("Ratio frequencies: ", Collected(ratios), "\n");
  if Minimum(ratios) <> expectedMinimum then
    ScreenFail(Concatenation("Minimum ratio ", String(Minimum(ratios)),
                             ", expected ", String(expectedMinimum)));
  fi;
  # Every successor remaining in this family is a 3-group, hence strictly
  # larger by the check above. Such edges cannot form a cycle.
  ScreenPass();
end;;

C3Check(3);
