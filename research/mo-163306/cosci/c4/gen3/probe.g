SizeScreen([4000,24]);
LoadPackage("smallgrp");

Om1 := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) <= 2));
end;
Tgen := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) = 2));
end;
RadDim := function(X)
  local T, A, rad;
  T := Tgen(X);
  A := Om1(Centre(T));
  rad := Intersection(A, Centre(X));
  return [Size(A), Size(rad), LogInt(Size(A)/Size(rad), 2)];
end;

ProbeId := function(n, id)
  local P, Fr, NS, Ns, Ms, N, M, D, Gs, cp, esc, rdM, rdN, maxab;
  P := SmallGroup(n, id);
  Fr := FrattiniSubgroup(P);
  NS := NormalSubgroups(P);
  Ns := Filtered(NS, U -> Index(P, U) = 4 and IsSubset(U, Fr));
  Ms := Filtered(NS, U -> Index(P, U) = 4 and IsCyclic(P/U));
  for N in Ns do
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      esc := ForAny(Elements(Centre(N)), x -> Order(x) = 2 and not x in D);
      if not esc then continue; fi;
      cp := Centralizer(P, N);
      Gs := Filtered(NS, U -> Index(P, U) = 2 and IsSubset(U, N));
      rdM := RadDim(M); rdN := RadDim(N);
      maxab := List(Gs, g -> Collected(List(MaximalSubgroups(g), X -> AbelianInvariants(X))));
      Print("HIT ", n, " ", id,
            " CP=Z ", cp = Centre(N),
            " |CP/Z|=", Size(cp)/Size(Centre(N)),
            " radM ", rdM, " radN ", rdN,
            " maxabEqual ", maxab[1]=maxab[2] and maxab[2]=maxab[3],
            " inv ", List(Gs, g -> Number(Elements(g), x -> Order(x)<=2)),
            "\n");
      return;
    od;
  od;
  Print("NONE ", n, " ", id, "\n");
end;

ProbeId(128, 462);
ProbeId(128, 463);
ProbeId(128, 696);
ProbeId(64, 111);
QUIT;
