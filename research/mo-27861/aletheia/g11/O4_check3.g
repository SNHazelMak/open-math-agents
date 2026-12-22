# O4_check3.g -- record invariants of the stage-1 survivors (O4_check1_p*.out):
# output rows "n i s inv(Z) inv(G^ab) nilpotent" for the Python stage-2 filter O4_filter.py.
# Usage: set PART, NPARTS, OUTFILE, then Read this file.
rows := [];
for f in ["O4_check1_p0.out", "O4_check1_p1.out", "O4_check1_p2.out", "O4_check1_p3.out"] do
  for l in SplitString(StringFile(f), "\n") do
    if l <> "" and l[1] <> '#' then Add(rows, List(SplitString(l, " "), Int)); fi;
  od;
od;
Sort(rows);
Inv := function(H)
  local a;
  a := AbelianInvariants(H);
  if a = [] then return "1"; fi;
  return JoinStringsWithSeparator(List(a, String), ",");
end;
PrintTo(OUTFILE, "");
k := 0;
for r in rows do
  k := k + 1;
  if k mod NPARTS = PART then
    G := SmallGroup(r[1], r[2]);
    AppendTo(OUTFILE, r[1], " ", r[2], " ", r[3], " ", Inv(Centre(G)), " ", Inv(G), " ",
      IsNilpotentGroup(G), "\n");
  fi;
od;
AppendTo(OUTFILE, "# part ", PART, " DONE\n");
QUIT;
