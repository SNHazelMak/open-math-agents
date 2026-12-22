# H10 / H5 on candidate files. Global: files (list of paths relative to mo-163306).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Cand := function(path)
  local P, Ms, tt, tr, N, M, G, D, ZM, CM, idx, out, ok, hom, A, Us, others, k, j, ex, opp, fl, op, nm;
  Read(path); P := Candidate();
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Ms := EvKernelsToC4(P); tt := EvTriples(P); nm := 0;
  for tr in tt[2] do
    N := tr[1]; if IsAbelian(N) then continue; fi;
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) or EvInv(M) <> EvInv(N) then continue; fi;
      if not EvIso(M, N) then continue; fi;
      nm := nm + 1; if nm > 2 then return; fi;
      G := tt[1]{tr[2]}; D := Intersection(M, N);
      ZM := Centre(M); CM := Centralizer(P, M);
      idx := Size(CM) / Size(ZM);
      out := Filtered(AsList(RightTransversal(CM, ZM)), g -> not g in M);
      ok := ForAll(out, g -> g in N and not g in D and g^2 in D);
      Print(path, " |P|=", Size(P), " CPN=ZN ", Centralizer(P, N) = Centre(N), " |C_P(M):Z(M)|=", idx, " cell20 ", ok, "\n");
      hom := NaturalHomomorphismByNormalSubgroup(P, D); A := Image(hom);
      Us := Set(List(Filtered(Elements(A), a -> Order(a) = 4), a -> PreImage(hom, Subgroup(A, [a]))));
      others := Filtered(Us, u -> u <> N); fl := []; op := [];
      for k in [1..3] do
        j := First(others, u -> IsSubgroup(G[k], u)); ex := Difference(others, [j]);
        opp := ClosureGroup(ex[1], ex[2]);
        Add(fl, EvInv(j) = EvInv(N) and EvIso(j, N));
        Add(op, EvInv(opp) = EvInv(G[k]));
      od;
      Print("   H5 flags ", fl, " oppInvEqual ", op, " Ginv-equal-pairs ", List([[1,2],[1,3],[2,3]], p -> EvInv(G[p[1]]) = EvInv(G[p[2]])), "\n");
    od;
  od;
end;;
for f in files do Cand(f); od;
Print("CANDDONE\n");
QUIT;
