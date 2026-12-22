LogTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/O6_families2.out");
Print("GAP ", GAPInfo.Version, "\n");

ReportAut := function(name, G)
  local A, s, clA, zA, maxA;
  A := AutomorphismGroup(G);
  s := Size(A);
  if IsPGroup(A) and s > 1 then
    clA := NilpotencyClassOfGroup(A);
    zA := Size(Centre(A));
    maxA := clA = LogInt(s, 2) - 1;
  else
    clA := "NA";
    zA := "NA";
    maxA := false;
  fi;
  Print(name, " |G|=", Size(G), " classG=", NilpotencyClassOfGroup(G),
        " |Z|=", Size(Centre(G)), " |Aut|=", s,
        " classAut=", clA, " |ZAut|=", zA, " maxclassAut=", maxA, "\n");
end;

for n in [3 .. 8] do
  ReportAut(Concatenation("D", String(2^n)), DihedralGroup(2^n));
od;
for n in [3 .. 7] do
  ReportAut(Concatenation("Q", String(2^n)), QuaternionGroup(2^n));
od;

# Semidihedral of order 2^n, n >= 4: <x,y | x^{2^{n-1}}=y^2=1, yxy=x^{-1+2^{n-2}}>
SemidihedralPc := function(n)
  local F, x, y, G;
  F := FreeGroup("x", "y");
  x := F.1;
  y := F.2;
  G := F / [x^(2^(n-1)), y^2, y*x*y*x^(1-2^(n-2))];
  return Image(IsomorphismPcGroup(G));
end;

for n in [4 .. 7] do
  ReportAut(Concatenation("SD", String(2^n)), SemidihedralPc(n));
od;

# Odd maximal class of order p^3 and p^4
for p in [3, 5, 7] do
  for i in [1 .. NrSmallGroups(p^3)] do
    G := SmallGroup(p^3, i);
    if NilpotencyClassOfGroup(G) = 2 and not IsAbelian(G) then
      ReportAut(Concatenation("p3-", String(p), "-", String(i)), G);
    fi;
  od;
od;
for p in [3, 5] do
  N := NrSmallGroups(p^4);
  for i in [1 .. N] do
    G := SmallGroup(p^4, i);
    if NilpotencyClassOfGroup(G) = 3 then
      ReportAut(Concatenation("p4-", String(p), "-", String(i)), G);
    fi;
  od;
od;
Print("FAMILIES2_DONE\n");
QUIT;
