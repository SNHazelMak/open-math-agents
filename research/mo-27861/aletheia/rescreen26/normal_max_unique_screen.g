Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

IsElementaryAbelianAt := function(H, p)
  return IsAbelian(H)
    and ForAll(GeneratorsOfGroup(H), x -> x^p = One(H));
end;

ElementaryAbelianSubgroupOfRank := function(G, p, target)
  local allElements, candidates, lineKeys, x, L, key, Search, answer;
  allElements := Elements(G);
  candidates := [];
  lineKeys := [];
  for x in allElements do
    if x <> One(G) and x^p = One(G) then
      L := Subgroup(G, [x]);
      key := List(Elements(L), y -> Position(allElements, y));
      if not key in lineKeys then
        Add(lineKeys, key);
        Add(candidates, First(Elements(L), y -> y <> One(G)));
      fi;
    fi;
  od;
  Search := function(H, allowed)
    local need, i, x, N, nextAllowed, later;
    if Size(H) = p^target then
      return H;
    fi;
    need := target - LogInt(Size(H), p);
    if Length(allowed) < need then
      return fail;
    fi;
    for i in [1..Length(allowed)] do
      x := allowed[i];
      N := ClosureGroup(H, [x]);
      later := allowed{[i+1..Length(allowed)]};
      nextAllowed := Filtered(later,
        y -> not y in N
          and ForAll(GeneratorsOfGroup(N), z -> Comm(y, z) = One(G)));
      if Length(nextAllowed) >= need - 1 then
        answer := Search(N, nextAllowed);
        if answer <> fail then
          return answer;
        fi;
      fi;
    od;
    return fail;
  end;
  return Search(TrivialSubgroup(G), candidates);
end;

ElementaryAbelianRank := function(G, p)
  local target;
  for target in Reversed([1..LogInt(Size(G), p)]) do
    if ElementaryAbelianSubgroupOfRank(G, p, target) <> fail then
      return target;
    fi;
  od;
  return 0;
end;

NormalElementaryAbelianMaxima := function(G, p, rank)
  return Filtered(NormalSubgroups(G),
    H -> Size(H) = p^rank and IsElementaryAbelianAt(H, p));
end;

SmallScreenOnce := function(P, p)
  local Z, S, F, PD, A, biting, M;
  if IsAbelian(P) then
    return [0, 0, false];
  fi;
  Z := Center(P);
  S := Subgroup(P, Filtered(Elements(Z), x -> x^p = One(P)));
  F := FrattiniSubgroup(P);
  if not IsSubset(F, S) then
    return [0, 0, false];
  fi;
  PD := rec(
    rank := ElementaryAbelianRank(P, p),
    normalMaxima := []);
  PD.normalMaxima := NormalElementaryAbelianMaxima(P, p, PD.rank);
  A := AutSucc(P);
  if not IsPGroup(A) or PrimePGroup(A) <> p then
    return [0, 0, false];
  fi;
  if ElementaryAbelianSubgroupOfRank(A, p, PD.rank) = fail
      or ElementaryAbelianSubgroupOfRank(A, p, PD.rank + 1) <> fail then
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
ordersByPrime.2 := [8, 16, 32, 64, 128];
ordersByPrime.3 := [27, 81, 243, 729];

for p in [2, 3] do
  for n in ordersByPrime.(String(p)) do
    for i in [1..NumberSmallGroups(n)] do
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
