SizeScreen([4000,24]);
LoadPackage("smallgrp");

Om1 := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) <= 2));
end;

# Cheap isomorphism invariants. Return a list that can be compared.
Inv := function(G)
  local z, z2, ucs, phi, abphi, ninv, r, A, omz, els, lcs;
  z := Centre(G);
  ucs := UpperCentralSeries(G);
  if Length(ucs) >= 3 then z2 := ucs[3]; else z2 := z; fi;
  phi := FrattiniSubgroup(G);
  abphi := AbelianInvariants(phi);
  els := Elements(G);
  ninv := Number(els, x -> Order(x) <= 2);
  omz := Om1(z);
  r := RankPGroup(omz);
  A := Intersection(omz, Subgroup(G, List(Elements(z2), x -> x^2)));
  lcs := LowerCentralSeries(G);
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(z),
          NilpotencyClassOfGroup(G), ninv, r, Size(A), abphi,
          Size(lcs[Minimum(4, Length(lcs))]),
          Collected(List(MaximalSubgroups(G), H -> AbelianInvariants(H)))];
end;

Sep := function(a, b, c)
  return not (a = b and b = c);
end;

RunOrd := function(n, idlo, idhi)
  local id, P, Phi, NS, Ns, Ms, N, M, D, Gs, invs, sep, i, recs, hit, mn, gsplit, keys, k, tally, invG, seen;
  tally := rec();
  mn := 0; gsplit := 0;
  for id in [idlo..idhi] do
    P := SmallGroup(n, id);
    if IsAbelian(P) then continue; fi;
    Phi := FrattiniSubgroup(P);
    NS := NormalSubgroups(P);
    Ns := Filtered(NS, U -> Index(P, U) = 4 and IsSubset(U, Phi) and not IsAbelian(U));
    Ms := Filtered(NS, U -> Index(P, U) = 4 and IsCyclic(P/U) and not IsAbelian(U));
    for N in Ns do
      for M in Ms do
        if Size(ClosureGroup(M, N)) <> n then continue; fi;
        if IdGroup(M) <> IdGroup(N) then continue; fi;
        mn := mn + 1;
        D := Intersection(M, N);
        if Index(P, D) <> 16 then continue; fi; # Case 2
        Gs := Filtered(NS, U -> Index(P, U) = 2 and IsSubset(U, N));
        if Length(Gs) <> 3 then continue; fi;
        invG := List(Gs, Inv);
        # which coordinates separate the triple?
        sep := [];
        for i in [1..Length(invG[1])] do
          if Sep(invG[1][i], invG[2][i], invG[3][i]) then Add(sep, i); fi;
        od;
        if sep = [] then
          Print("ALLAGREE ", n, " ", id, "\n");
        else
          gsplit := gsplit + 1;
        fi;
        k := String(sep);
        if not IsBound(tally.(k)) then tally.(k) := 0; fi;
        tally.(k) := tally.(k) + 1;
        # exterior central involution of N?
        if ForAny(Elements(Centre(N)), x -> Order(x) = 2 and not x in D) then
          Print("ESCAPE ", n, " ", id, " sep=", sep, "\n");
        fi;
      od;
    od;
  od;
  Print("ORD ", n, " ids ", idlo, "-", idhi, " MNcase2=", mn, " separated=", gsplit, " tally=", tally, "\n");
end;

RunOrd(32, 1, NumberSmallGroups(32));
RunOrd(64, 1, NumberSmallGroups(64));
QUIT;
