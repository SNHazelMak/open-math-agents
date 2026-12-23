SizeScreen([4000,24]);
LoadPackage("smallgrp");

Om1 := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) <= 2));
end;

# Coordinates:
# 1 ab, 2 |G'|, 3 |Z|, 4 class, 5 involution count, 6 rank Om1 Z,
# 7 |Om1(Z) cap (Z2)^2|, 8 Phi^ab, 9 |gamma_3|, 10 maximal-subgroup ab multiset,
Inv := function(G)
  local z, z2, ucs, phi, els, omz, A, lcs;
  z := Centre(G);
  ucs := UpperCentralSeries(G);
  if Length(ucs) >= 3 then z2 := ucs[3]; else z2 := z; fi;
  phi := FrattiniSubgroup(G);
  els := Elements(G);
  omz := Om1(z);
  A := Intersection(omz, Subgroup(G, List(Elements(z2), x -> x^2)));
  lcs := LowerCentralSeries(G);
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(z),
          NilpotencyClassOfGroup(G), Number(els, x -> Order(x) <= 2),
          RankPGroup(omz), Size(A), AbelianInvariants(phi),
          Size(lcs[Minimum(4, Length(lcs))]),
          Collected(List(MaximalSubgroups(G), X -> AbelianInvariants(X)))];
end;

SepIdx := function(a, b, c)
  local i, sep;
  sep := [];
  for i in [1..Length(a)] do
    if not (a[i] = b[i] and b[i] = c[i]) then Add(sep, i); fi;
  od;
  return sep;
end;

tally := rec();
mn := 0;
esc := 0;
agree10 := 0;
for id in [1..NumberSmallGroups(128)] do
  P := SmallGroup(128, id);
  if IsAbelian(P) then continue; fi;
  Fr := FrattiniSubgroup(P);
  NS := NormalSubgroups(P);
  Ns := Filtered(NS, U -> Index(P, U) = 4 and IsSubset(U, Fr) and not IsAbelian(U));
  Ms := Filtered(NS, U -> Index(P, U) = 4 and IsCyclic(P/U) and not IsAbelian(U));
  for N in Ns do
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> 128 then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      Gs := Filtered(NS, U -> Index(P, U) = 2 and IsSubset(U, N));
      if Length(Gs) <> 3 then continue; fi;
      mn := mn + 1;
      invG := List(Gs, Inv);
      sep := SepIdx(invG[1], invG[2], invG[3]);
      k := String(sep);
      if not IsBound(tally.(k)) then tally.(k) := 0; fi;
      tally.(k) := tally.(k) + 1;
      if not (10 in sep) then
        agree10 := agree10 + 1;
        Print("NOMAXAB ", id, " sep=", sep, "\n");
      fi;
      if sep = [] then Print("ALLAGREE ", id, "\n"); fi;
      if ForAny(Elements(Centre(N)), x -> Order(x) = 2 and not x in D) then
        esc := esc + 1;
        Print("ESCAPE ", id, " sep=", sep, "\n");
      fi;
    od;
  od;
  if id mod 400 = 0 then Print("progress ", id, " mn=", mn, "\n"); fi;
od;
Print("ORD128 MNcase2=", mn, " nomaxab=", agree10, " esc=", esc, "\n");
Print("TALLY ", tally, "\n");
QUIT;
