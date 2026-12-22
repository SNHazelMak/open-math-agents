SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Family forced by Theorem 9 (sigma centralises D): P = N o_u Q8, M = D o_u Q8.
# Search: D of order n, central involution u of D, M := D o_u Q8.  Since N ~ M we may take N := M.
# For every normal K of M with M/K ~ C4 and K ~ D, and every involution u2 in Z(M) meet K with u2 not in M',
# test whether K o_{u2} Q8 ~ M.  A hit gives a witness P := M o_{u2} Q8 (G1~G2~G3 automatic).
Q8 := SmallGroup(8,4);;
ZQ := First(Elements(Center(Q8)), x -> Order(x) = 2);;
CPQ := function(D, u)
  local iso, Dp, dp, e1, e2, hom;
  iso := IsomorphismPcGroup(D); Dp := Image(iso);
  dp := DirectProduct(Dp, Q8); e1 := Embedding(dp,1); e2 := Embedding(dp,2);
  hom := NaturalHomomorphismByNormalSubgroup(dp, Subgroup(dp, [Image(e1, Image(iso,u)) * Image(e2, ZQ)]));
  return [Image(hom), Image(hom, Image(e1, Dp))];
end;;
Q8Search := function(n, ids, useid)
  local i, D, idD, us, u, M, K, ks, us2, u2, M2, stats, c4, dM, ZM, hit, eq;
  c4 := CyclicGroup(4);
  stats := rec(D := 0, Du := 0, kernels := 0, isoK := 0, tests := 0, hits := 0, fails := []);
  for i in ids do
    D := SmallGroup(n, i);
    if IsAbelian(D) then continue; fi;
    stats.D := stats.D + 1;
    idD := [n, i];
    us := Filtered(Elements(Center(D)), x -> Order(x) = 2);
    for u in us do
      stats.Du := stats.Du + 1;
      M := CPQ(D, u)[1];
      dM := DerivedSubgroup(M); ZM := Center(M);
      ks := List(GQuotients(M, c4), Kernel);
      for K in ks do
        stats.kernels := stats.kernels + 1;
        if IdGroup(K) <> idD then continue; fi;
        stats.isoK := stats.isoK + 1;
        us2 := Filtered(Elements(Intersection(ZM, K)), x -> Order(x) = 2 and not x in dM);
        for u2 in us2 do
          stats.tests := stats.tests + 1;
          M2 := CPQ(K, u2)[1];
          if useid then eq := IdGroup(M2) = IdGroup(M);
          else eq := IsomorphismGroups(M2, M) <> fail; fi;
          if eq then
            stats.hits := stats.hits + 1;
            Print("HIT D=", idD, " u=", u, " K-gens=", GeneratorsOfGroup(K), " u2=", u2, "\n");
          else
            Add(stats.fails, [i, AbelianInvariants(M2) = AbelianInvariants(M),
                 Size(DerivedSubgroup(M2)) = Size(dM), IdGroup(Center(M2)) = IdGroup(ZM)]);
          fi;
        od;
      od;
    od;
  od;
  Print("n=", n, " nonabelian D=", stats.D, " (D,u)=", stats.Du, " C4-kernels=", stats.kernels,
        " kernels~D=", stats.isoK, " (K,u2) tests=", stats.tests, " hits=", stats.hits, "\n");
  Print("  fail profile [D id, ab equal, |M'| equal, centre equal] collected: ",
        Collected(List(stats.fails, x -> x{[2..4]})), "\n");
  Print("  D ids with tests: ", Set(List(stats.fails, x -> x[1])), "\n");
end;;
