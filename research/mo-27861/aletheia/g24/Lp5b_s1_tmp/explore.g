Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# a(G), q(G) for a p-group G, computed from scratch.
SAQ := function(G, p)
  local Z, Z0, level, next, E, C, xs, x, F, key, keys, found, i, a, q, N, pk;
  Z := Center(G);
  Z0 := Subgroup(G, Filtered(Elements(Z), x -> x^p = One(G)));
  level := [Z0];
  while true do
    next := []; keys := [];
    for E in level do
      C := Centralizer(G, E);
      xs := Filtered(Elements(C), x -> x^p = One(G) and not x in E);
      for x in xs do
        F := ClosureGroup(E, x);
        key := [Size(NormalClosure(G, F)), Size(Normalizer(G, F))];
        found := false;
        for i in [1..Length(next)] do
          if keys[i] = key and IsConjugate(G, next[i], F) then found := true; break; fi;
        od;
        if not found then Add(next, F); Add(keys, key); fi;
      od;
    od;
    if next = [] then break; fi;
    level := next;
  od;
  a := LogInt(Size(level[1]), p);
  q := Minimum(List(level, E -> LogInt(Size(DerivedSubgroup(NormalClosure(G, E))), p)));
  return [a, q, Length(level)];
end;

for pk in [[2,2],[2,3],[2,4],[2,5],[2,6],[3,2],[3,3],[3,4],[3,5]] do
  for i in [1..NrSmallGroups(pk[1]^pk[2])] do
    G := SmallGroup(pk[1]^pk[2], i);
    A := AutSucc(G);
    if Size(A) > 1 and IsPGroup(A) and PrimePGroup(A) = pk[1] then
      sp := SAQ(G, pk[1]);
      if Size(A) <= 2^11 then sa := SAQ(A, pk[1]); else sa := "big"; fi;
      Print(IdGroup(G), " |A|=", Size(A), " P:", sp, " A:", sa, " fix=", Size(A)=Size(G) and IdGroup(A)=IdGroup(G), "\n");
    fi;
  od;
od;
QUIT_GAP(0);
