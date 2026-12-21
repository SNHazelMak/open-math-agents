# Aut-graph worker for mo-27861 (periodic automorphism towers).
# For every SmallGroup(n,i) with n in a given list, record the edge G -> Aut(G):
#   n i flag sizeAut idAut_n idAut_i zAut
# flag: "cyc" (cyclic, cannot be in a cycle), "zl" (centreless, cannot be in a cycle),
#       "ok" (Aut computed; id given when IdGroupsAvailable), "big" (|Aut| > LIMIT or no IdGroup)
# zAut = 1 if Z(Aut G) is nontrivial, 0 if trivial (-1 if not computed).
# Usage: set TASKS, LIMIT, OUTDIR before Read()ing this file.

AGOne := function(n, i)
  local G, A, s, P, z, id;
  G := SmallGroup(n, i);
  if IsCyclic(G) then return [n, i, "cyc", 0, 0, 0, -1]; fi;
  if IsTrivial(Centre(G)) then return [n, i, "zl", 0, 0, 0, -1]; fi;
  A := AutomorphismGroup(G);
  s := Size(A);
  if s > LIMIT or not IdGroupsAvailable(s) then
    return [n, i, "big", s, 0, 0, -1];
  fi;
  P := Image(IsomorphismPermGroup(A));
  if IsTrivial(Centre(P)) then z := 0; else z := 1; fi;
  id := IdGroup(P);
  return [n, i, "ok", s, id[1], id[2], z];
end;

# TASKS: list of [n, lo, hi]; writes OUTDIR/ag_<n>_<lo>.txt plus .done; OUTDIR/nr_<n>.txt = NrSmallGroups(n).
AGChunk := function(n, lo, hi)
  local f, k, r, t0;
  f := Concatenation(OUTDIR, "/ag_", String(n), "_", String(lo), ".txt");
  if IsExistingFile(Concatenation(f, ".done")) then return; fi;
  PrintTo(Concatenation(OUTDIR, "/nr_", String(n), ".txt"), NrSmallGroups(n), "\n");
  PrintTo(f, "");
  t0 := Runtime();
  for k in [lo .. Minimum(hi, NrSmallGroups(n))] do
    r := AGOne(n, k);
    AppendTo(f, r[1], " ", r[2], " ", r[3], " ", r[4], " ", r[5], " ", r[6], " ", r[7], "\n");
  od;
  PrintTo(Concatenation(f, ".done"), n, " ", lo, " ", Minimum(hi, NrSmallGroups(n)), " ", Runtime() - t0, "\n");
end;

for tt in TASKS do AGChunk(tt[1], tt[2], tt[3]); od;
QUIT;