Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

EAExtend := function(E, C, p, needed)
  local cl, x;
  if needed = 0 then
    return true;
  fi;
  for cl in ConjugacyClasses(C) do
    x := Representative(cl);
    if Order(x) = p and not (x in E) then
      if EAExtend(ClosureGroup(E, x), Centralizer(C, x), p, needed - 1) then
        return true;
      fi;
    fi;
  od;
  return false;
end;

HasElementaryAbelianRank := function(G, p, k)
  if k = 0 then
    return true;
  fi;
  return EAExtend(TrivialSubgroup(G), G, p, k);
end;

ElementaryAbelianRank := function(G, p)
  local k;
  k := LogInt(Size(G), p);
  while k > 0 do
    if HasElementaryAbelianRank(G, p, k) then
      return k;
    fi;
    k := k - 1;
  od;
  return 0;
end;

instances := 0;
checked := 0;
fallbacks := 0;
for bound in [[2, 7], [3, 6], [5, 5]] do
  p := bound[1];
  maxexp := bound[2];
  for e in [3..maxexp] do
    for P in AllSmallGroups(Size, p^e, IsAbelian, false) do
      A := AutSucc(P);
      checked := checked + 1;
      if IsPGroup(A) and FactorsInt(Size(A))[1] = p then
        instances := instances + 1;
        rankP := ElementaryAbelianRank(P, p);
        centralRank := LogInt(Size(Omega(Center(A), p)), p);
        if centralRank < rankP then
          fallbacks := fallbacks + 1;
        fi;
        if centralRank < rankP and
           not HasElementaryAbelianRank(A, p, rankP) then
          ScreenFail(Concatenation("rank_mono ", String(IdGroup(P))));
        fi;
      fi;
    od;
  od;
od;

Print("rank_mono checked=", checked, " instances=", instances,
      " fallbacks=", fallbacks, "\n");
ScreenPass();
