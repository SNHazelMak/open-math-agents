H6NM := function(P)
  local Ms, tt, maxsub, tr, N, Gs, M, D, K, L, ok, cnt, res, Tp;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Ms := EvKernelsToC4(P); tt := EvTriples(P); maxsub := tt[1]; cnt := 0;
  Print("NM |P|=", Size(P), " d=", Length(AbelianInvariants(P/FrattiniSubgroup(P))), " kernels=", Length(Ms), " triples=", Length(tt[2]), "\n");
  Tp := H6T(P);
  for tr in tt[2] do
    N := tr[1]; Gs := maxsub{tr[2]};
    for M in Filtered(Ms, M -> ClosureGroup(M, N) = P) do
      if AbelianInvariants(M) <> AbelianInvariants(N) or Size(Centre(M)) <> Size(Centre(N)) then continue; fi;
      if Length(Set(Gs, AbelianInvariants)) > 1 then continue; fi;
      D := Intersection(M, N); K := ClosureGroup(M, FrattiniSubgroup(P)); L := Intersection(N, K);
      cnt := cnt + 1;
      Print("  mk aN=", H6a(N), " aM=", H6a(M), " aG=", List(Gs, H6a), " ext=", List(Gs, G -> H6ExtInv(G, N)),
        " iT2D=", H6ExtInv(L, D), " iMvD=", List(Gs, G -> H6ExtInv(Intersection(G, M), D)),
        " invK-M=", H6ExtInv(K, M) > 0, " TPD=K ", ClosureGroup(Tp, D) = K, " invN=", H6Inv(N), " invM=", H6Inv(M), "\n");
      if cnt >= 6 then return; fi;
    od;
  od;
end;;
