Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L4b/yes_leaf_O6_plane_s1_strict/amY.g");
Q := CyclicGroup(IsPcGroup, 4);; x := Q.1;; Q2 := Subgroup(Q, [x^2]);; T1 := TrivialSubgroup(Q);;
fam := rec(
  A := [[1,T1],[1,T1],[1,Q]],
  B := [[2,T1],[1,Q]],
  E5 := [[1,T1],[2,Q2],[1,Q]] );;
for nm in RecNames(fam) do
  t0 := Runtime();
  yb := LYBuild(Q, [x], fam.(nm));
  Print("## family ", nm, " build ms ", Runtime()-t0, "\n");
  LYSearch(nm, yb.Y, yb.E, 3, 3, 6);
  Print("## family ", nm, " total ms ", Runtime()-t0, "\n");
od;
SortBy(LYBest, r -> -r.sc);
if Length(LYBest) > 0 then Print("BEST ", LYBest[1].tag, " ", LYBest[1].sc, " ", LYShape(LYBest[1].r), "\n"); fi;
QUIT;
