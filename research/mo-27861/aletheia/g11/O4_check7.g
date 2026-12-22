# O4_check7.g -- sanity check of test (I) used in O4_check6.g: for every group P of
# order 2..150 except 128, |P| |Hom(P/P'Z(P), Z(P))| / |Z_2(P)|
# (= |Inn(P) A0|) divides |Aut P|.
OUT := "O4_check7.out";; PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
cnt := 0;; bad := [];;
for n in Filtered([2 .. 150], m -> m <> 128) do
  for i in [1 .. NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    zp := Centre(P);
    nat := NaturalHomomorphismByNormalSubgroup(P, zp);
    z2 := PreImage(nat, Centre(Image(nat)));
    hh := HomOrd(AbelianInvariants(P / ClosureGroup(DerivedSubgroup(P), zp)),
                 AbelianInvariants(zp));
    ia := n * hh / Size(z2);
    a := Size(AutomorphismGroup(P));
    cnt := cnt + 1;
    if not (IsInt(ia) and a mod ia = 0) then Add(bad, [n, i]); fi;
  od;
od;
AppendTo(OUT, "test (I): groups checked ", cnt, " failures ", bad, "\nDONE\n");
QUIT;
