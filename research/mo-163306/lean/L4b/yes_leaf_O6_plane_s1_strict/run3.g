Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L4b/yes_leaf_O6_plane_s1_strict/amY.g");
LYRun3 := function(Q, total, tcap)
  local subs, pieces, H, k, out, rec2, c, fam, yb, cnt, t0, isoPairs, Las, Lbs, Da, Db, Y, E, np, ni;
  subs := List(ConjugacyClassesSubgroups(Q), Representative);
  pieces := [];
  for H in [1..Length(subs)] do for k in [1,2,3] do
    if k * Index(Q, subs[H]) <= total then Add(pieces, [k, H, k * Index(Q, subs[H])]); fi;
  od; od;
  out := [];
  rec2 := function(start, rem, acc)
    local i;
    if rem = 0 then Add(out, ShallowCopy(acc)); return; fi;
    for i in [start..Length(pieces)] do
      if pieces[i][3] <= rem then Add(acc, i); rec2(i, rem - pieces[i][3], acc); Remove(acc); fi;
    od;
  end;
  rec2(1, total, []);
  Print("# families ", Length(out), "\n");
  t0 := Runtime(); cnt := 0;
  for c in out do
    if Size(Intersection(List(c, i -> Core(Q, subs[pieces[i][2]])))) > 1 then continue; fi;
    yb := LYBuild(Q, MinimalGeneratingSet(Q), List(c, i -> [pieces[i][1], subs[pieces[i][2]]]));
    Y := yb.Y; E := yb.E;
    if IsAbelian(Y) then continue; fi;
    Las := Filtered(AmC4Kernels(Y), Da -> Index(Y, ClosureGroup(Da, E)) = 2);
    Lbs := Filtered(AmV4Kernels(Y), Db -> ClosureGroup(Db, E) = Y);
    np := 0; ni := 0;
    for Da in Las do for Db in Lbs do
      if AbelianInvariants(Da) = AbelianInvariants(Db) and Size(Centre(Da)) = Size(Centre(Db)) and Size(DerivedSubgroup(Da)) = Size(DerivedSubgroup(Db)) then
        np := np + 1;
        if IsomorphismGroups(Da, Db) <> fail then ni := ni + 1; fi;
      fi;
    od; od;
    cnt := cnt + 1;
    Print("# fam ", List(c, i -> pieces[i]{[1,2]}), " |Y|=", Size(Y), " d=", RankPGroup(Y), " |Y'|=", Size(DerivedSubgroup(Y)), " #Da=", Length(Las), " #Db=", Length(Lbs), " invpairs=", np, " iso=", ni, "\n");
    if ni > 0 then LYSearch(Concatenation("C22_", String(cnt)), Y, E, 3, 3, 6); fi;
    if Runtime() - t0 > tcap then Print("# time cap\n"); break; fi;
  od;
end;
LYRun3(SmallGroup(4,2), 9, 900000);
SortBy(LYBest, r -> -r.sc);
for i in [1..Minimum(3, Length(LYBest))] do
  Print("BEST ", LYBest[i].tag, " ", LYBest[i].sc, " ", LYShape(LYBest[i].r), "\n");
  LYSave(LYBest[i], Concatenation("best3_", String(i), ".g"), LYBest[i].tag);
od;
QUIT;
