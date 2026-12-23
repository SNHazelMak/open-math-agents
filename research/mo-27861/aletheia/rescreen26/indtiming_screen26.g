Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

IsElementaryAbelianAt := function(H, p)
  return IsAbelian(H)
    and ForAll(GeneratorsOfGroup(H), x -> x^p = One(H));
end;

ElementaryAbelianSubgroupData := function(G, p)
  local classes, C, H, rank, maxOrder, normalMaxima;
  classes := ConjugacyClassesSubgroups(G);
  maxOrder := 1;
  for C in classes do
    H := Representative(C);
    if IsElementaryAbelianAt(H, p) and Size(H) > maxOrder then
      maxOrder := Size(H);
    fi;
  od;
  rank := LogInt(maxOrder, p);
  normalMaxima := [];
  for C in classes do
    H := Representative(C);
    if Size(H) = maxOrder
        and IsElementaryAbelianAt(H, p)
        and IsNormal(G, H) then
      Add(normalMaxima, H);
    fi;
  od;
  return rec(rank := rank, normalMaxima := normalMaxima);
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
ordersByPrime.2 := [8, 16, 32, 64, 128];
ordersByPrime.3 := [27, 81, 243, 729];

for p in [2, 3] do
  for n in ordersByPrime.(String(p)) do
    Print("START p=", p, " n=", n, " groups=", NumberSmallGroups(n), "\n");
    for i in [1..NumberSmallGroups(n)] do
      if i mod 25 = 0 then Print("AT ", p, ":", n, " ", i, "\n"); fi;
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
