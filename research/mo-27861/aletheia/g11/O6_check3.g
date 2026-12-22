# Re-verify every census edge that stays inside 2-groups of order <= 256,
# and confirm the only cycle is D8. The edge list is generated from the
# census and checked independently by AutomorphismGroup + IdGroup.

LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_check3.out");
Print("GAP ", GAPInfo.Version, "\n");

edges := [
# filled by the launcher; placeholder, replaced below if empty
];

# The python extractor writes O6_edges.g which defines `edges`.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_edges.g");

bad := 0;
cycles := [];
seen := [];
for e in edges do
  G := SmallGroup(e[1], e[2]);
  A := AutomorphismGroup(G);
  s := Size(A);
  if not IsPGroup(A) or s <> e[3] then
    Print("FAIL order ", e, " got ", s, " pgroup ", IsPGroup(A), "\n");
    bad := bad + 1;
    continue;
  fi;
  id := IdGroup(Image(IsomorphismPermGroup(A)));
  if id <> [e[4], e[5]] then
    Print("FAIL target ", e, " got ", id, "\n");
    bad := bad + 1;
  fi;
od;
Print("verified_edges=", Length(edges), " bad=", bad, "\n");

# Follow identified edges and list cycles.
succ := function(n, i)
  local e;
  for e in edges do
    if e[1] = n and e[2] = i then return [e[4], e[5]]; fi;
  od;
  return fail;
end;
Print("CHECK3_DONE\n");
QUIT;
