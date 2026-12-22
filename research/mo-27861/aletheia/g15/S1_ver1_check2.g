# Tail of the independent check. Avoid single-letter X,Z which are read-only here.
SizeScreen([80, 40]);;
shear_bad := [];
for pair in [[8, 3], [8, 4], [16, 3], [16, 4], [32, 6]] do
  H := SmallGroup(pair[1], pair[2]);
  prod := DirectProduct(H, CyclicGroup(2));
  cen := Centre(H);
  homHC := 2 ^ Length(MinimalGeneratingSet(H));
  homCZ := Number(AsList(cen), x -> IsOne(x ^ 2));
  lo := Size(AutomorphismGroup(H)) * homHC * homCZ;
  if Size(AutomorphismGroup(prod)) < lo then Add(shear_bad, pair); fi;
od;
Print("SHEAR bad=", shear_bad, "\n");
odd_bad := [];
for n in [9, 27, 81, 25, 49, 121, 169] do
  p := Factors(n)[1];
  for i in [1..NrSmallGroups(n)] do
    grp := SmallGroup(n, i);
    if IsCyclic(grp) then continue; fi;
    A := AutomorphismGroup(grp);
    if Size(A) = p ^ PValuation(Size(A), p) then Add(odd_bad, [n, i]); fi;
  od;
od;
Print("ODD bad=", odd_bad, "\n");
Print("VER1 CHECK2 DONE\n");
QUIT;
