Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L4b/yes_leaf_O6_plane_s1_strict/amY.g");
LYRun2 := function(qorder, total, tcap)
  local LYFams, qi, Q, subs, pieces, H, k, rec2, out, fam, yb, cnt, t0, c;
  LYFams := [];
  for qi in [1..NrSmallGroups(qorder)] do
    Q := SmallGroup(qorder, qi);
    subs := List(ConjugacyClassesSubgroups(Q), Representative);
    pieces := [];
    for H in [1..Length(subs)] do for k in [1,2] do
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
    for c in out do
      if Size(Intersection(List(c, i -> Core(Q, subs[pieces[i][2]])))) > 1 then continue; fi;
      Add(LYFams, [qi, List(c, i -> [pieces[i][1], pieces[i][2]])]);
    od;
  od;
  Print("# families: ", Length(LYFams), "\n");
  t0 := Runtime(); cnt := 0;
  for fam in LYFams do
    Q := SmallGroup(qorder, fam[1]);
    subs := List(ConjugacyClassesSubgroups(Q), Representative);
    yb := LYBuild(Q, MinimalGeneratingSet(Q), List(fam[2], p -> [p[1], subs[p[2]]]));
    if RankPGroup(yb.Y) < 4 or Size(DerivedSubgroup(yb.Y)) < 16 then continue; fi;
    cnt := cnt + 1;
    LYSearch(Concatenation("Q", String(qorder), "_", String(fam[1]), "_", String(fam[2])), yb.Y, yb.E, 2, 2, 4);
    if Runtime() - t0 > tcap then Print("# time cap\n"); break; fi;
  od;
  Print("# searched ", cnt, " ms ", Runtime() - t0, "\n");
end;
LYRun2(8, 8, 600000);
SortBy(LYBest, r -> -r.sc);
for i in [1..Minimum(3, Length(LYBest))] do
  Print("BEST ", LYBest[i].tag, " ", LYBest[i].sc, " ", LYShape(LYBest[i].r), "\n");
  LYSave(LYBest[i], Concatenation("best2_", String(i), ".g"), LYBest[i].tag);
od;
QUIT;
