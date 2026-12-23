Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

IsElementaryAbelianAt := function(H, p)
  return IsAbelian(H)
    and ForAll(GeneratorsOfGroup(H), x -> x^p = One(H));
end;

ElementaryAbelianSubgroupData := function(G, p)
  local involutions, queue, seen, H, x, N, key, j, maxOrder, maxima, normalMaxima;
  involutions := Filtered(Elements(G), x -> x <> One(G) and x^p = One(G));
  queue := [TrivialSubgroup(G)];
  seen := [ [1] ];
  j := 1;
  maxOrder := 1;
  maxima := [];
  while j <= Length(queue) do
    H := queue[j];
    j := j + 1;
    if j mod 100 = 0 then Print("queue ", j, " / ", Length(queue), " max ", maxOrder, "\\n"); fi;
    if Size(H) > maxOrder then
      maxOrder := Size(H);
      maxima := [H];
    elif Size(H) = maxOrder then
      Add(maxima, H);
    fi;
    for x in involutions do
      if not x in H
          and ForAll(GeneratorsOfGroup(H), y -> Comm(x, y) = One(G)) then
        N := ClosureGroup(H, [x]);
        key := List(Elements(N), y -> Position(Elements(G), y));
        if not key in seen then
          AddSet(seen, key);
          Add(queue, N);
        fi;
      fi;
    od;
  od;
  normalMaxima := Filtered(maxima, H -> IsNormal(G, H));
  return rec(rank := LogInt(maxOrder, p), normalMaxima := normalMaxima);
end;

SmallScreenOnce := function(P, p)
  local Z, S, F, PD, A, AD, biting, M;
  if IsAbelian(P) then
    return [0, 0, false];
  fi;
  Z := Center(P);
  S := Subgroup(P, Filtered(Elements(Z), x -> x^p = One(P)));
  F := FrattiniSubgroup(P);
  if not IsSubset(F, S) then
    return [0, 0, false];
  fi;
  PD := ElementaryAbelianSubgroupData(P, p);
  A := AutSucc(P);
  if not IsPGroup(A) or PrimePGroup(A) <> p then
    return [0, 0, false];
  fi;
  AD := ElementaryAbelianSubgroupData(A, p);
  if AD.rank <> PD.rank then
    return [0, 0, false];
  fi;
  biting := [];
  for M in PD.normalMaxima do
    if Size(S) > p or Size(Centralizer(P, M)) > Size(M) then
      Add(biting, M);
    fi;
  od;
  if Length(biting) = 0 then
    return [0, 0, true];
  fi;
  return [1, Length(biting), Length(PD.normalMaxima) <> 1];
end;

groups := 0;
instances := 0;
hypothesisGroups := 0;
ordersByPrime := rec();
ordersByPrime.2 := [64];
ordersByPrime.3 := [];

for p in [2, 3] do
  for n in ordersByPrime.(String(p)) do
    for i in [5] do
      result := SmallScreenOnce(SmallGroup(n, i), p);
      if result[1] = 1 then
        groups := groups + 1;
        instances := instances + result[2];
        if result[3] then
          ScreenFail(Concatenation(
            "normal_max_unique p=", String(p),
            " group=[", String(n), ",", String(i), "]",
            " normal maxima are not unique"));
        fi;
      fi;
      if result[3] then
        hypothesisGroups := hypothesisGroups + 1;
      fi;
    od;
  od;
od;

Print("SCREEN INSTANCES ", groups, " GROUPS ", instances, " MAXIMUM-CHOICES\n");
ScreenPass();
