Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

O8RequirePeriod := false;;

O8Search := function()
  local follow, exits, fixed, truncated, starts, pairs, triples,
        n, i, indices, source, parent, h;
  exits := 0; fixed := 0; truncated := 0;
  starts := 0; pairs := 0; triples := 0;

  follow := function(seed, label)
    local orbit, g, m, a, j, orders;
    starts := starts + 1;
    orbit := [seed];
    while Length(orbit) <= 8 do
      g := Last(orbit);
      # Test the full automorphism order before converting to a pc group.
      m := Size(AutomorphismGroup(g));
      if 3^LogInt(m,3) <> m then
        exits := exits + 1;
        return;
      fi;
      if Length(orbit) = 1 then pairs := pairs + 1; fi;
      if Length(orbit) = 2 then
        # A fixed first step would already have stopped the walk.
        triples := triples + 1;
        orders := [Size(seed), Size(g), m];
        if not O8RequirePeriod and Minimum(orders) < 3^9 then
          ScreenFail(Concatenation(label, ": nonconstant two-step segment ",
                                   String(orders)));
        fi;
      fi;
      # A larger successor cannot close a cycle yet. Record a cutoff, not an exit.
      if m > 3^9 then
        truncated := truncated + 1;
        return;
      fi;
      a := AutSucc(g);
      if Size(a) <> m then ScreenFail("inconsistent successor order"); fi;
      for j in [1..Length(orbit)] do
        if Size(orbit[j]) = m and IsomorphismGroups(orbit[j], a) <> fail then
          if j = Length(orbit) then
            fixed := fixed + 1;
          else
            # Only the repeated suffix is periodic; ignore the initial tail.
            orders := List([j..Length(orbit)], k -> Size(orbit[k]));
            if Minimum(orders) < 3^9 then
              ScreenFail(Concatenation(label, ": nonconstant cycle ",
                                       String(orders)));
            fi;
          fi;
          return;
        fi;
      od;
      Add(orbit, a);
    od;
    truncated := truncated + 1;
  end;

  for n in [0..6] do
    for i in [1..NrSmallGroups(3^n)] do
      follow(SmallGroup(3^n,i), String([3^n,i]));
    od;
  od;
  # Concentrate on early 2187 entries with small successors; also sample across
  # the catalog. At 6561 use index-three subgroups, not unavailable SmallGroups.
  indices := Filtered([1..NrSmallGroups(2187)], k -> k <= 400 or k mod 100 = 1);
  for i in indices do
    follow(SmallGroup(2187,i), String([2187,i]));
  od;
  for source in [[729,31],[729,69],[2187,227],[2187,338]] do
    parent := AutSucc(SmallGroup(source[1],source[2]));
    i := 0;
    for h in MaximalSubgroupClassReps(parent) do
      i := i + 1;
      if Size(h) = 3^8 then
        follow(h, Concatenation("maximal ", String(i), " of Aut ", String(source)));
      fi;
    od;
  od;
  Print("starts=", starts, " first 3-steps=", pairs, " two-step segments=",
        triples, " exits=", exits, " fixed=", fixed, " truncated=", truncated, "\n");
  if triples = 0 or fixed = 0 then ScreenFail("missing orbit controls"); fi;
end;;
O8Search();;
ScreenPass();
