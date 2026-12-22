SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Does the outer-square-set split lift to an isomorphism invariant of G_v?
# Invariants: number of distinct squares, NrConjugacyClasses, AbelianInvariants of Phi(G),
# size of Omega1, exponent.

Inv := function(G)
  local sq, x;
  sq := Set(List(AsList(G), x -> x^2));
  return [Length(sq), NrConjugacyClasses(G), AbelianInvariants(FrattiniSubgroup(G)),
          Collected(List(AsList(G), Order))];
end;;

Probe := function(n)
  local id, P, Phi, Ns, Ms, N, M, D, K, hN, Gs, G, hPhi, u, ssets, sets, nId,
        invs, differ, same, cpnDiffer, cpnSame, cpn, shown;
  differ := 0; same := 0; cpnDiffer := 0; cpnSame := 0; cpn := 0; shown := 0;
  for id in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, id);
    Phi := FrattiniSubgroup(P);
    Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
    if Ms = [] then continue; fi;
    Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
    for N in Ns do
      if not IsSubgroup(N, Phi) then continue; fi;
      nId := IdGroup(N);
      hN := NaturalHomomorphismByNormalSubgroup(P, N);
      Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
      for M in Ms do
        if M = N or Size(M) <> Size(N) or IdGroup(M) <> nId then continue; fi;
        D := Intersection(M, N);
        K := ClosureGroup(M, Phi);
        if IsSubgroup(K, N) or ClosureGroup(M, N) <> P then continue; fi;
        hPhi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(N));
        ssets := [];
        for G in Gs do
          u := First(AsList(G), x -> not x in N);
          Add(ssets, Set(List(AsList(N), nn -> Image(hPhi, (u*nn)^2))));
        od;
        sets := Set(ssets);
        if Length(sets) = 1 then continue; fi; # no split to explain
        invs := List(Gs, Inv);
        if Length(Set(invs)) > 1 then
          differ := differ + 1;
          if Centralizer(P, N) = Centre(N) then cpnDiffer := cpnDiffer + 1; fi;
        else
          same := same + 1;
          if Centralizer(P, N) = Centre(N) then
            cpnSame := cpnSame + 1;
            if shown < 8 then
              shown := shown + 1;
              Print("SAMEINV ", [n,id], " sqset#=", Length(sets),
                    " |Sigma|=", List(ssets, Length),
                    " sqcount=", List(invs, x -> x[1]),
                    " kG=", List(invs, x -> x[2]), "\n");
            fi;
          elif shown < 4 then
            shown := shown + 1;
            Print("SAMEINV-weak ", [n,id], " sqset#=", Length(sets),
                  " |Sigma|=", List(ssets, Length),
                  " sqcount=", List(invs, x -> x[1]), "\n");
          fi;
        fi;
        if Centralizer(P, N) = Centre(N) then cpn := cpn + 1; fi;
      od;
    od;
  od;
  Print("ORDER ", n, " split-configs differ=", differ, " sameInv=", same,
        " CpN slice ", cpn, " differ=", cpnDiffer, " same=", cpnSame, "\n");
end;;

Probe(32);
Probe(64);
QUIT;
