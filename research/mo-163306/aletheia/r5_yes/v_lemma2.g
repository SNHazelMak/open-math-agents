# Check Lemma 2 (coset power counts are 0 or powers of 2 when D is abelian) on all groups of order 64,
# for every abelian normal D with P/D = C4 x C2^2, every coset and k = 1,2,3.
LoadPackage("smallgrp");
SizeScreen([4000,24]);;
bad := 0;; tests := 0;;
for i in [1..NrSmallGroups(64)] do
  P := SmallGroup(64, i);
  for D in NormalSubgroups(P) do
    if Index(P, D) <> 16 or not IsAbelian(D) then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, D);
    if AbelianInvariants(Image(hom)) <> [2,2,4] or not IsAbelian(Image(hom)) then continue; fi;
    for t in RightTransversal(P, D) do
      for k in [1..3] do
        c := Number(List(D, d -> d*t), x -> x^(2^k) = One(P));
        tests := tests + 1;
        if c <> 0 and c <> 2^LogInt(c, 2) then bad := bad + 1; Print("BAD ", [i, k, c], "\n"); fi;
      od;
    od;
  od;
od;
Print("tests=", tests, " bad=", bad, "\n");
QUIT;

