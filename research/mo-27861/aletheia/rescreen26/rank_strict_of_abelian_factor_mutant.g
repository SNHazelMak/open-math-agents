Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

ElementaryAbelianPRank := function(G, p)
  local best, C, H;
  best := 0;
  for C in ConjugacyClassesSubgroups(G) do
    H := Representative(C);
    if IsElementaryAbelian(H) then
      best := Maximum(best, LogInt(Size(H), p));
    fi;
  od;
  return best;
end;

HasElementaryAbelianPRankAtLeast := function(G, p, target)
  local elements, vertices, i, x, n, Search;
  elements := Elements(G);
  vertices := [];
  for i in [1..Length(elements)] do
    x := elements[i];
    if Order(x) = p and (p = 2 or i < Position(elements, x^2)) then
      Add(vertices, i);
    fi;
  od;
  n := Length(vertices);
  Sort(vertices, function(i, j)
    return Size(Centralizer(G, elements[i])) >
      Size(Centralizer(G, elements[j]));
  end);
  Search := function(E, start)
    local i, x, H, generators, rank;
    rank := LogInt(Size(E), p);
    if rank >= target then
      return true;
    fi;
    if rank + n - start + 1 < target then
      return false;
    fi;
    generators := GeneratorsOfGroup(E);
    for i in [start..n] do
      x := elements[vertices[i]];
      if x in E then
        continue;
      fi;
      if not ForAll(generators, y -> Comm(x, y) = One(G)) then
        continue;
      fi;
      H := Subgroup(G, Concatenation(generators, [x]));
      if Search(H, i + 1) then
        return true;
      fi;
    od;
    return false;
  end;
  return Search(TrivialSubgroup(G), 1);
end;

CandidateIds := function(p, maxExponent)
  local exponent, h, b, orderH, nH, i, H, abelianGroups, B, product, ids, id,
        eligibleH, eligibleB;
  ids := [];
  eligibleH := [];
  eligibleB := [];
  for h in [3..maxExponent - 1] do
    eligibleH[h] := [];
    orderH := p^h;
    nH := NrSmallGroups(orderH);
    for i in [1..nH] do
      H := SmallGroup(orderH, i);
      if not IsAbelian(H) and
          Set(Factors(Size(AutSucc(H)))) = [p] then
        Add(eligibleH[h], H);
      fi;
    od;
  od;
  for b in [1..maxExponent - 3] do
    eligibleB[b] := Filtered(AllSmallGroups(p^b, IsAbelian, true),
      B -> Set(Factors(Size(AutSucc(B)))) = [p]);
  od;
  for exponent in [4..maxExponent] do
    for h in [3..exponent - 1] do
      b := exponent - h;
      abelianGroups := eligibleB[b];
      for H in eligibleH[h] do
        for B in abelianGroups do
          product := DirectProduct(H, B);
          id := IdGroup(product);
          AddSet(ids, id);
        od;
      od;
    od;
  od;
  return ids;
end;

ScanPrime := function(p, maxExponent)
  local ids, id, P, factors, B, A, rankP, rankA, instanceCount;
  ids := CandidateIds(p, maxExponent);
  Print("CANDIDATE DIRECT-PRODUCT GROUPS p=", p, ": ", Length(ids), "\n");
  instanceCount := 0;
  for id in ids do
    P := SmallGroup(id[1], id[2]);
    if IsAbelian(P) then
      ScreenFail(Concatenation("CANDIDATE ABELIAN ", String(id)));
    fi;
    A := AutSucc(P);
    if not (Set(Factors(Size(A))) = [p]) then
      continue;
    fi;
    factors := DirectFactorsOfGroup(P);
    if not ForAny(factors, B -> Size(B) > 1 and IsAbelian(B)) then
      ScreenFail(Concatenation("MISSING ABELIAN DIRECT FACTOR ", String(id)));
    fi;
    instanceCount := instanceCount + 1;
    rankP := ElementaryAbelianPRank(P, p);
    Print("INSTANCE p=", p, " id=", id,
      " autsize=", Size(A), " a(P)=", rankP, "\n");
    if not HasElementaryAbelianPRankAtLeast(A, p, rankP + 2) then
      ScreenFail(Concatenation("MUTANT OFF-BY-ONE REJECTED ", String(id),
        ": no elementary subgroup of rank ", String(rankP + 2)));
    fi;
  od;
  return instanceCount;
end;

if ElementaryAbelianPRank(SmallGroup(8, 4), 2) <> 1 then
  ScreenFail("RANK CONTROL Q8");
fi;
if ElementaryAbelianPRank(SmallGroup(8, 3), 2) <> 2 then
  ScreenFail("RANK CONTROL D8");
fi;
if ElementaryAbelianPRank(DirectProduct(SmallGroup(8, 3),
    CyclicGroup(2)), 2) <> 3 then
  ScreenFail("RANK CONTROL D8xC2");
fi;
if ElementaryAbelianPRank(ExtraspecialGroup(3^3, '+'), 3) <> 2 then
  ScreenFail("RANK CONTROL extraspecial 27");
fi;

count2 := ScanPrime(2, 7);
count3 := ScanPrime(3, 6);
if count2 + count3 = 0 then
  ScreenFail("NO INSTANCES: MUTANT NOT TESTED");
fi;
Print("MUTANT SURVIVED INSTANCES: ", count2 + count3, "\n");
ScreenPass();
