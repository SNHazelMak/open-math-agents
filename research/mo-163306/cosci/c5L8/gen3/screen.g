LoadPackage("smallgrp");
SizeScreen([4000,24]);

n4 := function(G)
  local n, L, q;
  n := 0;
  for L in NormalSubgroups(G) do
    if Index(G, L) = 4 then
      q := G/L;
      if IsCyclic(q) then n := n + 1; fi;
    fi;
  od;
  return n;
end;

fibreMultiset := function(G, coset)
  local counts, x, z, pos;
  counts := [];
  for z in coset do
    Add(counts, Number(Elements(G), x -> x^2 = z));
  od;
  Sort(counts);
  return counts;
end;

TestOrder := function(ord, limit)
  local i, nG, P, Ns, N, Ms, M, D, K, t, cos, Gs, gens, g, gv, counts, fibres, hit, eq4, eqF, badSq, checked, k;
  nG := NrSmallGroups(ord);
  if limit < nG then nG := limit; fi;
  hit := 0; eq4 := 0; eqF := 0; badSq := 0; checked := 0;
  for i in [1..nG] do
    if Runtime() > 8*60*1000 then
      Print("TIME_CAP ", ord, " at ", i, " hit ", hit, " eq4 ", eq4, " eqF ", eqF, " badSq ", badSq, "\n");
      break;
    fi;
    if i mod 200 = 0 then Print("progress ", ord, " ", i, " hit ", hit, " eq4 ", eq4, " eqF ", eqF, " badSq ", badSq, "\n"); fi;
    P := SmallGroup(ord, i);
    Ns := Filtered(NormalSubgroups(P), N -> Index(P, N) = 4 and IdSmallGroup(P/N) = [4, 2]);
    if Ns = [] then continue; fi;
    Ms := Filtered(NormalSubgroups(P), M -> Index(P, M) = 4 and IdSmallGroup(P/M) = [4, 1]);
    for N in Ns do
      for M in Ms do
        if M = N then continue; fi;
        if Index(P, Intersection(M, N)) <> 16 then continue; fi;
        if IdSmallGroup(M) <> IdSmallGroup(N) then continue; fi;
        checked := checked + 1;
        D := Intersection(M, N);
        K := ClosureGroup(M, FrattiniSubgroup(P));
        homD := NaturalHomomorphismByNormalSubgroup(N, D);
        t := First(Elements(N), x -> Order(Image(homD, x)) = 4);
        if t = fail then
          Print("NO_T ", ord, " ", i, "\n");
          continue;
        fi;
        cos := AsList(RightCoset(D, t^2));
        # geometric claim: squares outside K land in cos
        for g in Elements(P) do
          if not (g in K) then
            if not (g^2 in cos) then badSq := badSq + 1; break; fi;
          fi;
        od;
        # P/N is elementary, so every element outside N lies on one of the three lines
        Gs := [];
        for g in Elements(P) do
          if g in N then continue; fi;
          if ForAll(Gs, H -> not (g in H)) then
            Add(Gs, ClosureGroup(N, g));
          fi;
          if Length(Gs) = 3 then break; fi;
        od;
        if Length(Gs) <> 3 then
          Print("BAD_LINES ", ord, " ", i, "\n");
          continue;
        fi;
        counts := List(Gs, n4);
        Sort(counts);
        if counts[1] = counts[3] then
          eq4 := eq4 + 1;
          if eq4 <= 8 then
            Print("EQ4 ", ord, ".", i, " counts ", counts, " idMN ", IdSmallGroup(M), "\n");
          fi;
        fi;
        fibres := List(Gs, G -> fibreMultiset(G, cos));
        if fibres[1] = fibres[2] and fibres[2] = fibres[3] then
          eqF := eqF + 1;
          if eqF <= 5 then
            Print("EQF ", ord, ".", i, " fibre ", fibres[1], "\n");
          fi;
        fi;
        hit := hit + 1;
      od;
    od;
  od;
  Print("ORDER ", ord, " checked ", checked, " pairs ", hit, " eq4 ", eq4, " eqF ", eqF, " badSq ", badSq, "\n");
end;

TestOrder(32, 9999);
TestOrder(64, 9999);
TestOrder(128, 9999);
