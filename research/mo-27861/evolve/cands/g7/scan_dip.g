OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan_dip.out";
PrintTo(OUT, "");
W := function(s)
  AppendTo(OUT, s, "\n");
end;

S3 := SymmetricGroup(3);
S4 := SymmetricGroup(4);
D8 := DihedralGroup(8);
Q8 := QuaternionGroup(8);

F := function(n)
  local G, A, s;
  G := DirectProduct(S3, CyclicGroup(IsPermGroup, n));
  A := AutomorphismGroup(G);
  s := Size(A);
  W(Concatenation("F ", String(n), " ", String(6 * n), " ", String(s), " ", String(Size(Centre(G)))));
  return s;
end;

# Priority n: phi(3^k) and powers of 2 and a few L0 hits
W("BEGIN priority F");
for n in [2, 6, 18, 54, 162, 486, 1458, 4, 8, 16, 32, 64, 128, 256, 512, 100, 102, 110, 12, 24, 36, 48, 72, 96, 108, 144, 216, 324] do
  F(n);
od;
W("END priority F");

# 2-group family C_{2^k} x C2: |Aut| should equal |G|; record |Aut^2|
W("BEGIN 2grp");
for k in [3, 4, 5, 6, 7, 8, 9, 10, 11] do
  G := DirectProduct(CyclicGroup(IsPermGroup, 2 ^ k), CyclicGroup(IsPermGroup, 2));
  A := AutomorphismGroup(G);
  P := Image(IsomorphismPermGroup(A));
  B := AutomorphismGroup(P);
  W(Concatenation("C2k ", String(k), " ", String(Size(G)), " ", String(Size(A)), " ", String(Size(B)), " ", String(Size(Centre(P))), " ", String(Exponent(P))));
od;
W("END 2grp");

# D8 x C_n and S4 x C_n samples
W("BEGIN D8");
for n in [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 22, 24, 28, 30, 36, 42, 48, 52, 60, 66, 70, 78, 84, 90, 100, 102, 108, 120, 126, 150, 156, 180, 210] do
  G := DirectProduct(D8, CyclicGroup(IsPermGroup, n));
  A := AutomorphismGroup(G);
  W(Concatenation("D8 ", String(n), " ", String(Size(G)), " ", String(Size(A))));
od;
W("END D8");

W("BEGIN S4");
for n in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 36, 42, 48, 54, 60] do
  G := DirectProduct(S4, CyclicGroup(IsPermGroup, n));
  A := AutomorphismGroup(G);
  W(Concatenation("S4 ", String(n), " ", String(Size(G)), " ", String(Size(A))));
od;
W("END S4");

# Q8 x C_n
W("BEGIN Q8");
for n in [1, 3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 33, 35, 39, 45, 49, 55, 63, 75, 81] do
  G := DirectProduct(Q8, CyclicGroup(IsPermGroup, n));
  A := AutomorphismGroup(G);
  W(Concatenation("Q8 ", String(n), " ", String(Size(G)), " ", String(Size(A))));
od;
W("END Q8");

# Broader F scan
W("BEGIN broad F");
for n in [2, 4 .. 240] do
  F(n);
od;
W("END broad F");
W("DONE");
QUIT;
