SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Lift-invariant outer-square sets in N/Phi(N), for Case-2 M isomorphic to N.
# sset(G) = { (un)^2 Phi(N) : n in N } for any u in G\N.
# Also record whether those three sets coincide, and the C_P(N)=Z(N) slice.

Probe := function(n, maxid)
  local id, P, Phi, Ns, Ms, N, M, D, K, hN, Gs, G, hPhi, u, ssets, sets, k,
        case2, allEq, twoEq, allDiff, cpn, cpnAllEq, cpnTwo, zInD, zNot, cpnN,
        sizes, key, hist, nId, gIds, pair, triple;
  if maxid = fail then maxid := NumberSmallGroups(n); fi;
  case2 := 0; allEq := 0; twoEq := 0; allDiff := 0;
  cpnN := 0; cpnAllEq := 0; cpnTwo := 0; zInD := 0; zNot := 0;
  pair := 0; triple := 0; hist := rec();
  for id in [1..maxid] do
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
        case2 := case2 + 1;
        if IsSubgroup(D, Centre(P)) then zInD := zInD + 1; else zNot := zNot + 1; fi;
        hPhi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(N));
        ssets := [];
        for G in Gs do
          u := First(AsList(G), x -> not x in N);
          Add(ssets, Set(List(AsList(N), nn -> Image(hPhi, (u*nn)^2))));
        od;
        sets := Set(ssets, s -> s);
        # compare as sets of sets: how many distinct square-sets
        if Length(sets) = 1 then allEq := allEq + 1;
        elif Length(sets) = 2 then twoEq := twoEq + 1;
        else allDiff := allDiff + 1; fi;
        sizes := List(ssets, Length);
        key := Concatenation("L", String(Length(sets)), "sz", String(sizes));
        if IsBound(hist.(key)) then hist.(key) := hist.(key)+1; else hist.(key) := 1; fi;
        if Centralizer(P, N) = Centre(N) then
          cpnN := cpnN + 1;
          if Length(sets) = 1 then cpnAllEq := cpnAllEq + 1;
          elif Length(sets) = 2 then cpnTwo := cpnTwo + 1; fi;
        fi;
        gIds := Set(List(Gs, IdGroup));
        if Length(gIds) = 1 then triple := triple + 1;
        elif Length(gIds) = 2 then pair := pair + 1; fi;
      od;
    od;
    if id mod 50 = 0 then Print("..", n, ":", id, "\n"); fi;
  od;
  Print("ORDER ", n, " case2=", case2, " Z<=D ", zInD, " Znot ", zNot,
        " sqsets 1/2/3=", allEq, "/", twoEq, "/", allDiff,
        " CpN=ZN ", cpnN, " of-which-sq-1/2=", cpnAllEq, "/", cpnTwo,
        " Gid pair/triple=", pair, "/", triple, "\n");
  Print("  hist ");
  for k in RecNames(hist) do Print(k, "=", hist.(k), " "); od;
  Print("\n");
end;;

Probe(32, fail);
Probe(64, fail);
QUIT;
