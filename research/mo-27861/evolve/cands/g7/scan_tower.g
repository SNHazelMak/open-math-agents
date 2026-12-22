OUT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/evolve/cands/g7/scan_tower.out";
PrintTo(OUT, "");
W := function(s)
  AppendTo(OUT, s, "\n");
end;

TInv := function(G)
  local id, ab;
  if Size(G) <= 2000 and IdGroupsAvailable(Size(G)) then
    id := IdGroup(G);
  else
    id := [0, 0];
  fi;
  ab := AbelianInvariants(G / DerivedSubgroup(G));
  return Concatenation(String(Size(G)), " z", String(Size(Centre(G))),
    " d", String(Size(DerivedSubgroup(G))), " e", String(Exponent(G)),
    " nil", String(IsNilpotentGroup(G)), " ab", String(ab),
    " id", String(id));
end;

# Tower of S3 x C_n, a few steps, stop if order exceeds LIM.
Tower := function(name, G0, steps, lim)
  local G, A, i, s;
  G := Image(IsomorphismPermGroup(G0));
  W(Concatenation(name, " L0 ", TInv(G)));
  for i in [1 .. steps] do
    A := AutomorphismGroup(G);
    s := Size(A);
    if s > lim then
      W(Concatenation(name, " L", String(i), " CAP ", String(s)));
      return;
    fi;
    G := Image(IsomorphismPermGroup(A));
    G := Image(SmallerDegreePermutationRepresentation(G));
    W(Concatenation(name, " L", String(i), " ", TInv(G)));
  od;
end;

S3 := SymmetricGroup(3);
for n in [2, 4, 8, 16, 32, 64, 128, 256, 512] do
  Tower(Concatenation("S3C", String(n)), DirectProduct(S3, CyclicGroup(IsPermGroup, n)), 4, 200000);
od;

# S4 x C_{2^k}: complete group sharing the prime 2
S4 := SymmetricGroup(4);
for k in [1, 2, 3, 4, 5, 6] do
  Tower(Concatenation("S4C", String(2 ^ k)), DirectProduct(S4, CyclicGroup(IsPermGroup, 2 ^ k)), 2, 200000);
od;

# Hol(C7) = SmallGroup(42,1), complete of order 42
H7 := SmallGroup(42, 1);
for k in [1, 2, 3, 4, 5] do
  Tower(Concatenation("H7C", String(2 ^ k)), DirectProduct(H7, CyclicGroup(IsPermGroup, 2 ^ k)), 2, 200000);
od;

W("DONE");
QUIT;
