SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("pk.g");;
Read("survey_idx4.g");;
S2 := rec(pn:=0, isoG:=0, s11:=0, withR_le_N:=0, mcfg:=0, mIsoN:=0, mPkEqN:=0, rz:=0, rzNoSw:=0, rzSwEq:=0, rzBad:=0, ranks:=[]);
Run2 := function(n, rng)
  local i, P, L, M, N, R, W, G, ids, rb, k, pfN, pfG, w, z, Bv, Cv, j, lam, t0, s11, pe;
  t0 := Runtime();
  for i in rng do
    if Runtime() - t0 > 720000 then Print("TIMECAP at ", i, "\n"); break; fi;
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) < 3 then continue; fi;
    if not ForAny(AbelianInvariants(P), x -> x >= 4) then continue; fi;
    L := Idx4(P);
    if L[1] = [] then continue; fi;
    for N in L[2] do
      if not ForAny(L[1], M -> Size(ClosureGroup(M,N)) = n) then continue; fi;
      S2.pn := S2.pn + 1;
      G := List(MaximalSubgroups(P/N), H -> PreImage(NaturalHomomorphismByNormalSubgroup(P,N), H));
      ids := List(G, IdGroup);
      if not (ids[1] = ids[2] and ids[2] = ids[3]) then continue; fi;
      S2.isoG := S2.isoG + 1;
      R := Omega(Centre(P),2,1); W := Omega(Centre(N),2,1);
      if not IsSubset(N,R) then continue; fi;
      S2.withR_le_N := S2.withR_le_N + 1;
      s11 := IsSubset(W,R) and Size(W) = 2*Size(R) and ForAll(G, g -> Intersection(W, Centre(g)) = R);
      if not s11 then continue; fi;
      S2.s11 := S2.s11 + 1;
      rb := EBasis(R); k := Length(rb); Add(S2.ranks, k);
      if k = 2 then
        S2.rz := S2.rz + 1;
        pfN := PacketFn(N, R, rb); pfG := List(G, g -> PacketFn(g, R, rb));
        w := First(AsList(W), y -> not y in R);
        z := List(G, g -> Comm(w, First(GeneratorsOfGroup(g), y -> not y in N)));
        Bv := []; Cv := [];
        for j in [1..3] do
          lam := First([1..3], l -> z[j] in KerL(R, rb, pfN.pts[l][1]));
          Add(Bv, Concatenation([0], pfN.pts[lam][2]{[1..PKLEN-1]}));
          Add(Cv, 2*pfG[j].pts[lam][2]);
        od;
        if Bv = Cv then S2.rzNoSw := S2.rzNoSw + 1;
        elif Bv[1]=Bv[2] and Bv[2]=Bv[3] and Cv[1]=Cv[2] and Cv[2]=Cv[3] then S2.rzSwEq := S2.rzSwEq + 1;
        else S2.rzBad := S2.rzBad + 1; Print("RZ LEMMA FAILS ", [n,i], "\n"); fi;
      fi;
      for M in L[1] do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        S2.mcfg := S2.mcfg + 1;
        if IdGroup(M) = IdGroup(N) then S2.mIsoN := S2.mIsoN + 1; Print("WITNESS?? ", [n,i], "\n"); fi;
        pe := PacketEquiv(M, N);
        if pe then S2.mPkEqN := S2.mPkEqN + 1;
          if S2.mPkEqN <= 10 then Print("PACKET-ONLY SURVIVOR P=", [n,i], " M=", IdGroup(M), " N=", IdGroup(N), " G=", ids[1], " rankR=", k, "\n"); fi;
        fi;
      od;
    od;
  od;
  S2.ranks := Collected(S2.ranks);
  Print("S2 ", n, " ", S2, "\n");
end;
