SizeScreen([4000,24]);
LoadPackage("smallgrp");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c5L8/reflect/survey.g");
# H8 Lemma T(b): is there a Case-2 config with M~N, an automorphism fixing M and mapping N to some C_w,
# and two isomorphic star edges G_v ~ G_u?
actP := function(pr, a) return [Image(a, pr[1]), Image(a, pr[2])]; end;
T8 := function(n, rng)
  local i, P, L, M, N, D, t, a, b, mv, C, G, idG, A, orb, ntr, cnt, seeds, t0, harm;
  cnt := 0; seeds := 0; harm := 0; t0 := Runtime();
  for i in rng do
    if Runtime() - t0 > 780000 then Print("TIMECAP at ", i, "\n"); break; fi;
    P := SmallGroup(n,i);
    if IsAbelian(P) or RankPGroup(P) < 3 then continue; fi;
    if not ForAny(AbelianInvariants(P), x -> x >= 4) then continue; fi;
    L := Idx4(P);
    if L[1] = [] then continue; fi;
    A := fail;
    for M in L[1] do
      for N in L[2] do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        if IdGroup(N) <> IdGroup(M) then continue; fi;
        cnt := cnt + 1;
        D := Intersection(M,N);
        t := First(N, y -> not y^2 in D);
        a := First(M, y -> not y in D);
        b := First(M, y -> not y in ClosureGroup(D,a));
        mv := [a,b,a*b];
        C := List(mv, m -> ClosureGroup(D, t*m));
        G := List(mv, m -> ClosureGroup(N, m));
        idG := List(G, IdGroup);
        if A = fail then A := AutomorphismGroup(P); fi;
        orb := Orbit(A, [M,N], actP);
        ntr := Number(C, X -> [M,X] in orb);
        if ntr > 0 then
          seeds := seeds + 1;
          if Length(Set(idG)) < 3 then harm := harm + 1;
            if harm <= 5 then Print("SEED P=", [n,i], " translations ", ntr, " idG=", idG, " idC=", List(C,IdGroup), "\n"); fi;
          fi;
        fi;
      od;
    od;
  od;
  Print("T8 order ", n, " configs ", cnt, " translation-symmetric ", seeds, " with isomorphic star pair ", harm, "\n");
end;
T8(64, [1..NumberSmallGroups(64)]);
T8(128, [1..NumberSmallGroups(128)]);
QUIT;
