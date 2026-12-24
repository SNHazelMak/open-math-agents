SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c5L8/test4/pk.g");;
Idx4 := function(P)
  local hom, A, subs, S, cyc, ele, X;
  hom := MaximalAbelianQuotient(P); A := Image(hom);
  subs := [];
  for S in MaximalSubgroups(A) do
    for X in MaximalSubgroups(S) do
      if not ForAny(subs, Y -> Y = X) then Add(subs, X); fi;
    od;
  od;
  cyc := []; ele := [];
  for S in subs do
    if IsCyclic(A/S) then Add(cyc, PreImage(hom, S)); else Add(ele, PreImage(hom, S)); fi;
  od;
  return [cyc, ele];
end;
ST := rec(RnotN:=0, cfg:=0, s11:=0, cliffBad:=0, vanishBad:=0, isoAll:=0, pkAll:=0, pkNotIso:=0,
          pkRelAll:=0, pkRelNotIso:=0, abEqNotIso:=0, abEqPkSep:=0, rz:=0, rzNoSwitch:=0, rzSwitchEq:=0, rzBad:=0);
Run := function(n, rng)
  local i, P, L, M, N, R, W, G, x, ids, iso, rb, pfN, pfG, k, j, lam, A, z, w, s11, pkI, pkR, ab, t0, Bv, Cv, B, C, v;
  t0 := Runtime();
  for i in rng do
    if Runtime() - t0 > 700000 then Print("TIMECAP at ", i, "\n"); break; fi;
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) < 3 then continue; fi;
    if not ForAny(AbelianInvariants(P), x -> x >= 4) then continue; fi;
    L := Idx4(P);
    for M in L[1] do for N in L[2] do
      if Size(ClosureGroup(M,N)) <> n then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      ST.cfg := ST.cfg + 1;
      x := List(MaximalSubgroups(P/N), H -> PreImage(NaturalHomomorphismByNormalSubgroup(P,N), H));
      G := x;
      ids := List(G, IdGroup);
      iso := ids[1] = ids[2] and ids[2] = ids[3];
      if iso then ST.isoAll := ST.isoAll + 1; fi;
      R := Omega(Centre(P),2,1); W := Omega(Centre(N),2,1);
      if not IsSubset(N,R) then ST.RnotN := ST.RnotN + 1; continue; fi;
      s11 := IsSubset(W,R) and Size(W) = 2*Size(R) and ForAll(G, g -> Intersection(W, Centre(g)) = R);
      rb := EBasis(R); k := Length(rb);
      pfN := PacketFn(N, R, rb);
      pfG := List(G, g -> PacketFn(g, R, rb));
      # Clifford identity
      for j in [1..3] do
        for lam in [1..Length(pfN.pts)] do
          A := SwitchA(pfG[j].pts[lam][2], pfN.pts[lam][2]);
          if A = fail then ST.cliffBad := ST.cliffBad + 1; fi;
        od;
      od;
      if s11 then
        ST.s11 := ST.s11 + 1;
        w := First(AsList(W), y -> not y in R);
        z := List(G, g -> Comm(w, First(GeneratorsOfGroup(g), y -> not y in N)));
        for j in [1..3] do for lam in [1..Length(pfN.pts)] do
          v := pfN.pts[lam][1];
          if not z[j] in KerL(R, rb, v) then
            A := SwitchA(pfG[j].pts[lam][2], pfN.pts[lam][2]);
            if A = fail or ForAny(A, a -> a <> 0) then ST.vanishBad := ST.vanishBad + 1; fi;
          fi;
        od; od;
        if k = 2 then
          ST.rz := ST.rz + 1;
          # lambda_i: unique nonzero point killing z_i
          Bv := []; Cv := [];
          for j in [1..3] do
            lam := First([1..3], l -> z[j] in KerL(R, rb, pfN.pts[l][1]));
            Add(Bv, Concatenation([0], pfN.pts[lam][2]{[1..PKLEN-1]}));
            Add(Cv, 2*pfG[j].pts[lam][2]);
          od;
          if Bv = Cv then ST.rzNoSwitch := ST.rzNoSwitch + 1;
          elif Bv[1]=Bv[2] and Bv[2]=Bv[3] and Cv[1]=Cv[2] and Cv[2]=Cv[3] then ST.rzSwitchEq := ST.rzSwitchEq + 1;
          else
            if iso then ST.rzBad := ST.rzBad + 1; Print("RZ lemma violated with iso lines! ", [n,i], "\n"); fi;
          fi;
        fi;
      fi;
      # relative packet equivalence (R = Omega1 Z(P))
      pkR := ForAll([2,3], j -> Length(PacketMatches(pfG[1], pfG[j], k, 1)) > 0);
      pkI := PacketEquiv(G[1], G[2]) and PacketEquiv(G[1], G[3]);
      ab := ForAll(G, g -> AbelianInvariants(g) = AbelianInvariants(G[1]));
      if pkI then ST.pkAll := ST.pkAll + 1; if not iso then ST.pkNotIso := ST.pkNotIso + 1;
          if ST.pkNotIso <= 6 then Print("PK-EQUIV NOT ISO ", [n,i], " ids ", ids, " s11 ", s11, " rankR ", k, "\n"); fi; fi; fi;
      if pkR then ST.pkRelAll := ST.pkRelAll + 1; if not iso then ST.pkRelNotIso := ST.pkRelNotIso + 1; fi; fi;
      if ab and not iso then ST.abEqNotIso := ST.abEqNotIso + 1; if not pkI then ST.abEqPkSep := ST.abEqPkSep + 1; fi; fi;
      if iso and not pkI then Print("ERROR: iso but packet-inequivalent ", [n,i], "\n"); fi;
    od; od;
  od;
  Print("STATS ", n, " ", ST, "\n");
end;
