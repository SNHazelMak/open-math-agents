SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Norm lemma behind Prop T1: G abelian 2-group, a a 2-element of Aut(G),
# X_j = [G, a^j]. Claim: X_j <> 1 => |X_{2j}| <= |X_j|/2; hence |X_j| <= |X_1|/j.
fails := 0; tested := 0;
for n in [1..6] do
  for i in [1..NumberSmallGroups(2^n)] do
    G := SmallGroup(2^n, i);
    if not IsAbelian(G) then continue; fi;
    els := AsList(G);
    Au := AutomorphismGroup(G);
    S := SylowSubgroup(Au, 2);
    for cl in ConjugacyClasses(S) do
      a := Representative(cl);
      j := 1; prev := fail; X1 := fail;
      while true do
        b := a^j;
        Xs := Group(Concatenation([One(G)], List(els, x -> x^-1 * Image(b, x))));
        if X1 = fail then X1 := Size(Xs); fi;
        tested := tested + 1;
        if Size(Xs) > X1 / j then fails := fails + 1; Print("FAIL ", [2^n, i], " j=", j, "\n"); fi;
        if prev <> fail and prev > 1 and Size(Xs) > prev/2 then fails := fails + 1; Print("FAILstep ", [2^n,i], "\n"); fi;
        if Size(Xs) = 1 then break; fi;
        prev := Size(Xs); j := 2*j;
      od;
    od;
  od;
od;
Print("norm lemma: tested ", tested, " fails ", fails, "\n");
QUIT;

