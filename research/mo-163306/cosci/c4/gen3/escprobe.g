SizeScreen([4000,24]);
LoadPackage("smallgrp");
Om1 := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) <= 2));
end;
Probe := function(n, id)
  local P, Fr, NS, Ns, Ms, N, M, D, Gs, L, g, hit;
  P := SmallGroup(n, id);
  Fr := FrattiniSubgroup(P);
  NS := NormalSubgroups(P);
  Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U, Fr));
  Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));
  hit := 0;
  for N in Ns do
    for M in Ms do
      if Size(ClosureGroup(M,N)) <> n then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      if Centralizer(P, N) <> Centre(N) then continue; fi;
      if not ForAny(Elements(Centre(N)), x -> Order(x)=2 and not x in D) then continue; fi;
      hit := hit + 1;
      if hit > 2 then return; fi;
      L := CommutatorSubgroup(Centre(N), M);
      Gs := Filtered(NS, U -> Index(P,U)=2 and IsSubset(U, N));
      Print("id ", id, " |L| ", Size(L), " L<=D ", IsSubset(D, L),
            " L=Om1ZcapG' ", List(Gs, g -> L = Intersection(Om1(Centre(g)), DerivedSubgroup(g))),
            " |Om1Z cap G'| ", List(Gs, g -> Size(Intersection(Om1(Centre(g)), DerivedSubgroup(g)))),
            " |Om1Z(M) cap M'| ", Size(Intersection(Om1(Centre(M)), DerivedSubgroup(M))),
            " |Om1Z(N) cap N'| ", Size(Intersection(Om1(Centre(N)), DerivedSubgroup(N))),
            "\n");
    od;
  od;
  Print("hits ", id, " ", hit, "\n");
end;
Probe(128, 696);
Probe(128, 1614);
Probe(128, 1615);
QUIT;
