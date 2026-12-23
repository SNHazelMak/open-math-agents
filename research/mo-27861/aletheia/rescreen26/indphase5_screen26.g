Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

IsElementaryAbelianAt := function(H, p)
  return IsAbelian(H)
    and ForAll(GeneratorsOfGroup(H), x -> x^p = One(H));
end;

ElementaryAbelianRank := function(G, p)
  local allElements, candidates, lineKeys, x, L, key, target, Search, answer;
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
  Search := function(H, start)
    local need, i, x;
    if Size(H) = p^target then
      return H;
    fi;
    need := target - LogInt(Size(H), p);
    if Length(candidates) - start + 1 < need then
      return fail;
    fi;
    for i in [start..Length(candidates)] do
      x := candidates[i];
      if not x in H
          and ForAll(GeneratorsOfGroup(H), y -> Comm(x, y) = One(G)) then
        answer := Search(ClosureGroup(H, [x]), i + 1);
        if answer <> fail then
          return answer;
        fi;
      fi;
    od;
    return fail;
  end;
  for target in Reversed([1..Minimum(LogInt(Size(G), p),
                                    Length(candidates))]) do
    answer := Search(TrivialSubgroup(G), 1);
    if answer <> fail then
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
  Print("P rank start\n");
  PD := rec(
    rank := ElementaryAbelianRank(P, p),
    normalMaxima := []);
  Print("P rank ", PD.rank, " normals start\n");
  PD.normalMaxima := NormalElementaryAbelianMaxima(P, p, PD.rank);
  Print("normals done ", Length(PD.normalMaxima), " aut start\n");
  A := AutSucc(P);
  if not IsPGroup(A) or PrimePGroup(A) <> p then
    return [0, 0, false];
  fi;
  Print("aut rank start ", Size(A), "\n");
  if ElementaryAbelianRank(A, p) <> PD.rank then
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
