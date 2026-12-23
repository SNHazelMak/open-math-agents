SizeScreen([4000, 24]);;
# Unitriangular 5x5 over GF(2): order 2^10 = 1024, too small.
# 6x6: order 2^15. Quotient by a central order-2 subgroup -> 2^14.
n := 6;;
F := GF(2);;
one := One(F);;
gens := [];
for i in [1..n-1] do
  for j in [i+1..n] do
    m := IdentityMat(n, F);
    m[i][j] := one;
    Add(gens, m);
  od;
od;
G := Group(gens);
Print("|UT| ", Size(G), "\n");
pc := Image(IsomorphismPcGroup(G));
Print("ab ", AbelianInvariants(pc), " class ", NilpotencyClassOfGroup(pc),
      " exp ", Exponent(pc), " |P'| ", Size(DerivedSubgroup(pc)),
      " |Z| ", Size(Centre(pc)), "\n");
# quotient by Omega of the last lower central factor if it is central of order >= 2
lcs := LowerCentralSeries(pc);
Print("lcs ", List(lcs, Size), "\n");
last := lcs[Length(lcs)-1];
genZ := MinimalGeneratingSet(last)[1];
R := pc / Subgroup(pc, [genZ]);
Print("|R| ", Size(R), " ab ", AbelianInvariants(R), " class ", NilpotencyClassOfGroup(R),
      " |R'| ", Size(DerivedSubgroup(R)), " dR ", Length(AbelianInvariants(R)), "\n");
QUIT;
