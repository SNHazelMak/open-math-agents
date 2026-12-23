# A5: on known equality edges, does an extending character have h0=1?
# If not, the L2p4 repair of the section-2 claim fails on the locus where it is used.
SetPrintFormattingStatus("*stdout*", false);;
LoadPackage("autpgrp");;

LogP := function(n, p)
  if n <= 1 then return 0; fi;
  return LogInt(n, p);
end;

RankAt := function(G, p, target)
  local best, visit;
  best := 0;
  visit := function(C)
    local E, cc, c, D;
    if LogP(Size(C), p) <= best then return; fi;
    E := Omega(Centre(C), p, 1);
    best := Maximum(best, LogP(Size(E), p));
    if best >= target or IsAbelian(C) then return; fi;
    cc := Filtered(ConjugacyClasses(C),
            c -> Size(c) > 1 and Order(Representative(c)) = p);
    for c in cc do
      if best >= target then return; fi;
      D := Centralizer(C, Representative(c));
      if LogP(Size(D), p) > best then visit(D); fi;
    od;
  end;
  visit(G);
  return best;
end;

H1dim := function(Q, L0, p)
  local pc, gens, mats, gm, h;
  if Size(L0) = 1 then return 0; fi;
  pc := Pcgs(L0);
  gens := GeneratorsOfGroup(Q);
  mats := List(gens, g ->
    List(pc, x -> ExponentsOfPcElement(pc, g * x * g ^ -1) * One(GF(p))));
  gm := GModuleByMats(mats, GF(p));
  h := GroupCohomology(Q, gm, 1);
  if IsList(h) then return Length(h); fi;
  return h;
end;

Check := function(n, i)
  local p, P, Cen, S, F, a, A, Y, b, M, L0, hom, Q, ext, h, dQ, trivial;
  p := SmallestRootInt(n);
  P := SmallGroup(n, i);
  Cen := Centre(P); S := Omega(Cen, p, 1); F := FrattiniSubgroup(P);
  a := RankAt(P, p, 20);
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
  else
    Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p)));
  fi;
  b := RankAt(Y, p, a + 2);
  Print("GROUP ", [n, i], " ", StructureDescription(P),
        " d=", LogP(Index(P, F), p), " r=", LogP(Size(S), p),
        " a=", a, " sylRank=", b, " |Aut|=", A.size,
        " class=", NilpotencyClassOfGroup(P), "\n");
  for M in NormalSubgroups(P) do
    if Size(M) <> p ^ a or not IsElementaryAbelian(M) then continue; fi;
    if not IsSubgroup(M, S) then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, M);
    Q := Image(hom);
    dQ := LogP(Index(Q, FrattiniSubgroup(Q)), p);
    for L0 in MaximalSubgroups(M) do
      if not IsSubgroup(L0, S) or not IsNormal(P, L0) then continue; fi;
      ext := false;
      for K in MaximalSubgroups(P) do
        if IsSubgroup(K, L0) and not IsSubgroup(K, M) then ext := true; fi;
      od;
      trivial := ForAll(GeneratorsOfGroup(P), g -> ForAll(GeneratorsOfGroup(L0),
                   x -> Comm(g, x) = One(P)));
      if trivial then
        h := dQ * LogP(Size(L0), p);
      else
        # action of Q on L0 via lifts
        h := H1dim(Q, L0, p);
      fi;
      Print("  |M|=", Size(M), " |L0|=", Size(L0), " extends=", ext,
            " trivial=", trivial, " dQ=", dQ, " h0=", h, "\n");
      if ext and h <> 1 and b = a then
        Print("  REPAIR-FAIL extending h0<>1 on equality edge\n");
      fi;
    od;
  od;
end;

Print("BEGIN EQH0\n");
Check(8, 4);
Check(8, 5);
Check(256, 328);
Check(256, 330);
Print("END EQH0\n");
QUIT;
