Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

requireReturn := false;;
RunO8 := function()
  local seeds, exits, fixed, cut, segments, boundary, check, n, i, a, h, j;
  seeds := 0; exits := 0; fixed := 0; cut := 0; segments := 0; boundary := 0;
  check := function(g, label)
    local path, m, next, k, step, orders;
    seeds := seeds + 1;
    if Size(g) = 3^8 then boundary := boundary + 1; fi;
    path := [g];
    for step in [1..6] do
      m := Size(AutomorphismGroup(Last(path)));
      if m <> 3^LogInt(m, 3) then
        exits := exits + 1;
        return;
      fi;
      # Larger jumps are inconclusive, not evidence of nonperiodicity.
      if m > 3^10 then break; fi;
      next := AutSucc(Last(path));
      if Size(next) <> m then ScreenFail("successor size mismatch"); fi;
      orders := Concatenation(List(path, Size), [m]);
      if step = 2 then
        segments := segments + 1;
        if not requireReturn and Minimum(orders) < 3^9 then
          ScreenFail(Concatenation(label, " nonconstant segment ", String(orders)));
        fi;
      fi;
      # Only the repeated suffix is periodic; ignore any incoming tail.
      for k in [1..Length(path)] do
        if Size(path[k]) = m and IsomorphismGroups(path[k], next) <> fail then
          if k = Length(path) then
            fixed := fixed + 1;
          elif Minimum(orders{[k..step]}) < 3^9 then
            ScreenFail(Concatenation(label, " cycle from index ", String(k),
                                     " in ", String(orders)));
          fi;
          return;
        fi;
      od;
      Add(path, next);
    od;
    cut := cut + 1;
  end;

  check(SmallGroup(1,1), "trivial fixed point");
  check(SmallGroup(729,92), "729:92");
  for n in List([1..6], e -> 3^e) do
    for i in [1..NumberSmallGroups(n)] do
      if n <> 729 or i <> 92 then
        check(SmallGroup(n,i), String([n,i]));
      fi;
    od;
  od;
  for i in Concatenation([1..140], [150,200..1900], [2000,2250..9000]) do
    check(SmallGroup(2187,i), String([2187,i]));
  od;
  # The installed catalogue stops before 6561. Generate boundary seeds
  # as index-three subgroups of actual order-19683 automorphism groups.
  for i in [31,69,209] do
    a := AutSucc(SmallGroup(729,i));
    j := 0;
    for h in MaximalSubgroups(a) do
      j := j + 1;
      check(h, Concatenation("maximal subgroup ", String(j), " of Aut(729:",
                             String(i), ")"));
    od;
  od;
  Print("seeds=", seeds, " boundary=", boundary, " three-term segments=", segments,
        " exits=", exits, " fixed=", fixed, " inconclusive=", cut, "\n");
  if fixed = 0 or segments = 0 or boundary = 0 then ScreenFail("missing controls"); fi;
end;;
RunO8();
ScreenPass();
