Print("GAP ", GAPInfo.Version, "\n");
for n in [3 .. 8] do
  G := DihedralGroup(2^n);
  A := AutomorphismGroup(G);
  Print("D ", 2^n, " |Aut|=", Size(A), " class=", NilpotencyClassOfGroup(G),
        " pgroup=", IsPGroup(A), "\n");
od;
for n in [3 .. 7] do
  G := QuaternionGroup(2^n);
  A := AutomorphismGroup(G);
  Print("Q ", 2^n, " |Aut|=", Size(A), " class=", NilpotencyClassOfGroup(G),
        " pgroup=", IsPGroup(A), "\n");
od;
if IsBound(SemidihedralGroup) then
  for n in [4 .. 8] do
    G := SemidihedralGroup(2^n);
    A := AutomorphismGroup(G);
    Print("SD ", 2^n, " |Aut|=", Size(A), " class=", NilpotencyClassOfGroup(G),
          " pgroup=", IsPGroup(A), "\n");
  od;
else
  Print("SemidihedralGroup unbound\n");
fi;
Print("FAMILIES_DONE\n");
QUIT;
