Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

includeConstant := false;

IsThisPrimeGroup := function(G, p)
  return IsPGroup(G) and PrimePGroup(G) = p;
end;

OrderExponent := function(n, p)
  local e;
  e := 0;
  while n > 1 do
    if RemInt(n, p) <> 0 then
      return fail;
    fi;
    n := QuoInt(n, p);
    e := e + 1;
  od;
  return e;
end;

IsElementaryAbelianCentre := function(G, p)
  local Z;
  Z := Center(G);
  return IsAbelian(Z)
    and ForAll(Elements(Z), x -> IsOne(x) or Order(x) = p);
end;

CycleFromGraph := function(edges, exponent, number)
  local seen, current, position, successor;
  seen := [];
  current := [exponent, number];
  while true do
    position := Position(seen, current);
    if position <> fail then
      return seen{[position..Length(seen)]};
    fi;
    Add(seen, current);
    successor := edges[current[1]][current[2]];
    if successor = fail then
      return [];
    fi;
    current := successor;
  od;
end;

CheckPeriodicOrbit := function(cycleKeys, p)
  local groups, baseBound, elemBound, H, topOrder, topGroups,
        topCentre, selected, elementary, requiredClass;

  if Length(cycleKeys) = 0
      or (not includeConstant and Length(cycleKeys) = 1) then
    return;
  fi;

  groups := List(cycleKeys,
    x -> SmallGroup(p^x[1], x[2]));
  baseBound := 2^9;
  if p <> 2 then
    baseBound := p^8;
  fi;
  elemBound := p^11;

  for H in groups do
    if Size(H) < baseBound then
      ScreenFail(Concatenation(
        "p", String(p), " periodic member below base bound: ",
        String(IdGroup(H))));
    fi;
    if IsAbelian(H) then
      ScreenFail(Concatenation(
        "abelian periodic member: ", String(IdGroup(H))));
    fi;
  od;

  elementary := ForAny(groups,
    H -> IsElementaryAbelianCentre(H, p));
  if elementary then
    for H in groups do
      if Size(H) < elemBound then
        ScreenFail(Concatenation(
          "elementary-centre orbit member below p^11: ",
          String(IdGroup(H))));
      fi;
    od;
  fi;

  topOrder := Maximum(List(groups, H -> Size(H)));
  topGroups := Filtered(groups, H -> Size(H) = topOrder);
  topCentre := Maximum(List(topGroups, H -> Size(Center(H))));
  selected := Filtered(topGroups,
    H -> Size(Center(H)) = topCentre);
  requiredClass := 3;
  if elementary then
    requiredClass := 5;
  fi;
  if not ForAny(selected,
      H -> NilpotencyClassOfGroup(H) >= requiredClass) then
    ScreenFail(Concatenation(
      "max-order/max-centre class below ", String(requiredClass),
      " for p", String(p)));
  fi;
end;

ScanPrime := function(p, maxExponent)
  local edges, exponent, groups, G, A, successorExponent, successorId,
        number, cycleKeys, d8Cycle, i;

  edges := [];
  for exponent in [1..maxExponent] do
    Add(edges, List([1..NrSmallGroups(p^exponent)], x -> fail));
  od;

  for exponent in [1..maxExponent] do
    groups := AllSmallGroups(Size, p^exponent);
    for i in [1..Length(groups)] do
      G := groups[i];
      number := IdGroup(G)[2];
      A := AutSucc(G);
      if IsThisPrimeGroup(A, p) then
        successorExponent := OrderExponent(Size(A), p);
        if successorExponent <> fail
            and successorExponent <= maxExponent then
          successorId := IdGroup(A)[2];
          edges[exponent][number] := [successorExponent, successorId];
        fi;
      fi;
    od;
  od;

  if p = 2 then
    d8Cycle := CycleFromGraph(edges, 3, 3);
    if Length(d8Cycle) <> 1 or d8Cycle[1] <> [3,3] then
      ScreenFail("D8 fixed-orbit control");
    fi;
  fi;

  for exponent in [1..maxExponent] do
    for number in [1..NrSmallGroups(p^exponent)] do
      cycleKeys := CycleFromGraph(edges, exponent, number);
      CheckPeriodicOrbit(cycleKeys, p);
    od;
  od;
end;

# Exhaustive local screens: the complete 2-group range through 128, the
# complete 3-group range through 243, and the complete 5-group range through
# 125.  Edges leaving these ranges are not claimed to be classified.
ScanPrime(2, 7);
ScanPrime(3, 5);
ScanPrime(5, 3);

ScreenPass();
