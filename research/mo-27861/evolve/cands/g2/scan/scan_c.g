res := [];
OUTF := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g2/scan/c.txt";
PrintTo(OUTF, "");
for n in [600,648,1320] do
 for i in [1..NumberSmallGroups(n)] do
  G := SmallGroup(n,i);
  if IsAbelian(G) or IsTrivial(Centre(G)) or IsNilpotentGroup(G) then continue; fi;
  A := AutomorphismGroup(G);
  a := Size(A);
  if a = n then
    P := Image(IsomorphismPermGroup(A));
    z := Size(Centre(P));
    id := IdGroup(P);
    b := -1;
    if z > 1 then b := Size(AutomorphismGroup(P)); fi;
    AppendTo(OUTF, [n, i, Size(Centre(G)), a, id, z, b], "\n");
  fi;
 od;
 AppendTo(OUTF, "done ", n, "\n");
od;
QUIT;
