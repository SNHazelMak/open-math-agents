# Cycles in the edge list re-verified by O6_check3.g.
LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_cycles.out");
Print("GAP ", GAPInfo.Version, "\n");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_edges.g");
succ := function(n, i)
  local e;
  for e in edges do
    if e[1] = n and e[2] = i then
      return [e[4], e[5]];
    fi;
  od;
  return fail;
end;
seen := [];
cycles := [];
for e in edges do
  start := [e[1], e[2]];
  if start in seen then continue; fi;
  path := [];
  cur := start;
  while cur <> fail and not (cur in seen) and not (cur in path) do
    Add(path, cur);
    cur := succ(cur[1], cur[2]);
  od;
  if cur <> fail and cur in path then
    cyc := path{[Position(path, cur) .. Length(path)]};
    Add(cycles, cyc);
  fi;
  Append(seen, path);
od;
Print("edges=", Length(edges), " cycles=", cycles, "\n");
Print("CYCLES_DONE\n");
QUIT;
