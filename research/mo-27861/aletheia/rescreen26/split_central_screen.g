Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CheckCentralSplits := function(p, bound)
  local k, n, i, P, excluded, eligible, candidates, z, C, H, products,
        found, groups, cases;
  groups := 0;
  cases := 0;
  for k in [0..bound] do
    n := p^k;
    for i in [1..NumberSmallGroups(n)] do
      P := SmallGroup(n, i);
      groups := groups + 1;
      excluded := FrattiniSubgroup(P);
      eligible := Filtered(AsList(Center(P)),
                          x -> x^p = One(P) and not x in excluded);
      if IsEmpty(eligible) then continue; fi;
      # Any complement has prime index, so the maximal subgroups suffice.
      candidates := Filtered(MaximalSubgroups(P),
                             M -> Size(M)*p = n and IsNormal(P, M));
      for z in eligible do
        cases := cases + 1;
        C := Subgroup(P, [z]);
        found := false;
        for H in candidates do
          if Size(Intersection(H, C)) <> 1 then continue; fi;
          products := Set(Cartesian(AsList(H), AsList(C)), t -> t[1]*t[2]);
          if products = AsSet(P) then
            found := true;
            break;
          fi;
        od;
        if not found then
          ScreenFail(Concatenation("no normal complement in SmallGroup",
                     String([n,i]), " for z=", String(z)));
        fi;
      od;
    od;
  od;
  Print("p=", p, " groups=", groups, " eligible elements=", cases, "\n");
  if cases = 0 then ScreenFail("no eligible elements"); fi;
end;;

CheckCentralSplits(2, 6);
CheckCentralSplits(3, 5);
CheckCentralSplits(5, 4);
ScreenPass();
