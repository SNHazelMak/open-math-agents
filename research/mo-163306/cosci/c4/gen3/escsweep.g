SizeScreen([4000,24]);
LoadPackage("smallgrp");
Om1 := function(G)
  return Subgroup(G, Filtered(Elements(Centre(G)), x -> Order(x) <= 2));
end;
n := 128;
equal := 0; total := 0; patterns := rec();
for id in [1..NumberSmallGroups(n)] do
  P := SmallGroup(n, id);
  if IsAbelian(P) then continue; fi;
  Fr := FrattiniSubgroup(P);
  NS := NormalSubgroups(P);
  Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U, Fr) and not IsAbelian(U));
  Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U) and not IsAbelian(U));
  for N in Ns do
    if Centralizer(P, N) <> Centre(N) then continue; fi;
    # exterior central involution?
    Dcand := false;
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      if not ForAny(Elements(Centre(N)), x -> Order(x)=2 and not x in D) then continue; fi;
      Gs := Filtered(NS, U -> Index(P,U)=2 and IsSubset(U, N));
      pat := SortedList(List(Gs, g -> Size(Intersection(Om1(g), DerivedSubgroup(g)))));
      total := total + 1;
      k := String(pat);
      if not IsBound(patterns.(k)) then patterns.(k) := 0; fi;
      patterns.(k) := patterns.(k) + 1;
      if pat[1] = pat[3] then
        equal := equal + 1;
        Print("EQUAL ", id, " ", pat, "\n");
      fi;
    od;
  od;
od;
Print("total ", total, " equal ", equal, " patterns ", patterns, "\n");
QUIT;
