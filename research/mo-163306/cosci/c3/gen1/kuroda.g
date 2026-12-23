SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Kuroda-type quantity for V4-quotients: q = log|N^ab| + 2 log|P^ab| - sum_v log|G_v^ab|
L := X -> Log(Product(AbelianInvariants(X), 1), 2);
tally := rec();
for n in [32,64,128] do
 for id in [1..NumberSmallGroups(n)] do
  P := SmallGroup(n,id);
  if IsAbelian(P) then continue; fi;
  FrP := FrattiniSubgroup(P);
  NS := NormalSubgroups(P);
  for N in Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,FrP)) do
    Gs := Filtered(NS, U -> Index(P,U)=2 and IsSubset(U,N));
    gab := List(Gs, L);
    q := L(N) + 2*L(P) - Sum(gab);
    # Tate-like invariant: rank of N^ab coinvariants vs invariants
    k := String([q, Length(Set(gab))=1]);
    if not IsBound(tally.(k)) then tally.(k) := 0; fi;
    tally.(k) := tally.(k)+1;
  od;
 od;
 Print(n, " ", tally, "\n");
od;
QUIT;
