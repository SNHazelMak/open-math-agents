H6Q := function(P)
  local Ms, tt, maxsub, tr, N, Gs, M, D, K, L, E, Js, J, cand, t0;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Ms := EvKernelsToC4(P); tt := EvTriples(P); maxsub := tt[1];
  for tr in tt[2] do
    N := tr[1]; Gs := maxsub{tr[2]};
    if Length(Set(Gs, AbelianInvariants)) > 1 then continue; fi;
    M := First(Ms, M -> ClosureGroup(M, N) = P and AbelianInvariants(M) = AbelianInvariants(N) and Size(Centre(M)) = Size(Centre(N)));
    if M = fail then continue; fi;
    K := ClosureGroup(M, FrattiniSubgroup(P)); L := Intersection(N, K);
    E := List(Gs, G -> Intersection(G, K));
    Print("E invariants ", List(E, e -> [AbelianInvariants(e), Size(Centre(e)), Size(DerivedSubgroup(e)), H6Inv(e)]), "\n");
    Js := EvKernelsToC4(K);
    cand := Filtered(Js, J -> AbelianInvariants(J) = AbelianInvariants(L) and Size(Centre(J)) = Size(Centre(L)) and Size(DerivedSubgroup(J)) = Size(DerivedSubgroup(L)));
    Print("K C4-kernels ", Length(Js), " invariant-matching L: ", Length(cand), " Linv ", AbelianInvariants(L), " Jinv ", Set(Js, AbelianInvariants), "\n");
    for J in cand do t0 := Runtime(); Print(" iso? ", IsomorphismGroups(J, L) <> fail, " ", Runtime() - t0, "ms\n"); od;
    return;
  od;
end;;
