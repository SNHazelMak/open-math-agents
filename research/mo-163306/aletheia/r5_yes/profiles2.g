# Round 5 YES, draft 2: coset-count tests for tau-symmetric markings.
# For P, normal D with P/D = C4 x C2^2 (abelian quotient), compute i_k(q) for every D-coset and k>=1.
# A marking = (cyclic C = <abar> of order 4 = N/D, complement W0 to <e> in Omega_1(P/D), e = abar^2).
# FIXED test: equal i_k-profiles on W0^#, and 3x_k = y_k + 2z_k for all k  (c_k(M0) = c_k(N)).
# MOVED test: equal profiles on W0^#, equal on e+W0^#, and x_k + 2x'_k = y_k + 2z_k for all k (c_k(M_f) = c_k(N)).
# Passing markings are then tested for M = N (IdGroup).  Separate tallies for abelian / nonabelian D.
LoadPackage("smallgrp");
SizeScreen([4000,24]);;

PR := rec();;
PRInit := function()
  PR.Dab := [0,0,0,0,0,0,0]; PR.Dnab := [0,0,0,0,0,0,0];
  # [D, markings, fixed-count-pass, fixed-iso, moved-count-pass, moved-iso, moved-iso with M0 also iso]
  PR.ex := [];
end;;

PRProfile := function(P, D, hom, Q)
  local prof, x, q, o, e, k, L;
  e := Log(Exponent(P), 2);
  prof := NewDictionary(One(Q), true);
  for q in Q do AddDictionary(prof, q, List([1..e], k -> 0)); od;
  for x in P do
    q := Image(hom, x); o := Log(Order(x), 2);
    L := LookupDictionary(prof, q);
    for k in [Maximum(o,1)..e] do L[k] := L[k] + 1; od;
  od;
  return prof;
end;;

PRTest := function(P, lab)
  local D, hom, Q, prof, Cs, C, a, eQ, Om, W0s, W0, ws, x, xp, y, z, k, e, T, M0, N, f, Mf, okF, okM, w1, MF,
        Nq, idN, ms;
  for D in NormalSubgroups(P) do
    if Index(P, D) <> 16 then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, D); Q := Image(hom);
    if not IsAbelian(Q) or AbelianInvariants(Q) <> [2,2,4] then continue; fi;
    if IsAbelian(D) then T := PR.Dab; else T := PR.Dnab; fi;
    T[1] := T[1] + 1;
    prof := PRProfile(P, D, hom, Q);
    e := Length(LookupDictionary(prof, One(Q)));
    Cs := Filtered(List(Filtered(Q, q -> Order(q) = 4), q -> Subgroup(Q, [q])), c -> true);
    Cs := DuplicateFreeList(Cs);
    Om := Subgroup(Q, Filtered(Q, q -> q^2 = One(Q)));
    for C in Cs do
      a := MinimalGeneratingSet(C)[1]; eQ := a^2;
      N := PreImage(hom, C); idN := fail;
      W0s := Filtered(List(Combinations(Filtered(Om, q -> q <> One(Q) and q <> eQ), 2), p -> Subgroup(Q, p)),
                      W -> Size(W) = 4 and not eQ in W);
      W0s := DuplicateFreeList(W0s);
      for W0 in W0s do
        T[2] := T[2] + 1;
        ws := Filtered(W0, q -> q <> One(Q));
        if ForAny(ws, w -> LookupDictionary(prof, w) <> LookupDictionary(prof, ws[1])) then continue; fi;
        x := LookupDictionary(prof, ws[1]);
        y := LookupDictionary(prof, eQ); z := LookupDictionary(prof, a);
        okF := ForAll([1..e], k -> 3*x[k] = y[k] + 2*z[k]);
        M0 := PreImage(hom, W0);
        if okF then
          T[3] := T[3] + 1;
          if idN = fail then idN := IdGroup(N); fi;
          if IdGroup(M0) = idN then T[4] := T[4] + 1; Add(PR.ex, ["fixed", lab, IsAbelian(D)]); fi;
        fi;
        if ForAny(ws, w -> LookupDictionary(prof, w*eQ) <> LookupDictionary(prof, ws[1]*eQ)) then continue; fi;
        xp := LookupDictionary(prof, ws[1]*eQ);
        okM := ForAll([1..e], k -> x[k] + 2*xp[k] = y[k] + 2*z[k]);
        if okM then
          T[5] := T[5] + 1;
          if idN = fail then idN := IdGroup(N); fi;
          ms := List(ws, w1 -> PreImage(hom, Subgroup(Q, [w1, First(ws, w -> w <> w1)*eQ])));
          ms := Filtered(ms, MF -> IdGroup(MF) = idN);
          if Length(ms) > 0 then
            T[6] := T[6] + 1;
            if IdGroup(M0) = idN then T[7] := T[7] + 1; fi;
            if Length(PR.ex) < 400 then Add(PR.ex, ["moved", lab, IsAbelian(D), Length(ms), IdGroup(M0) = idN]); fi;
          fi;
        fi;
      od;
    od;
  od;
end;;

for n in [32, 64] do
  PRInit();
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if RankPGroup(P) >= 3 then PRTest(P, [n, i]); fi;
  od;
  Print(n, " abelianD=", PR.Dab, " nonabelianD=", PR.Dnab, "\n");
  Print("  fixed-iso examples: ", Filtered(PR.ex, r -> r[1] = "fixed"), "\n");
  Print("  moved-iso examples (first 12): ", Filtered(PR.ex, r -> r[1] = "moved"){[1..Minimum(12, Number(PR.ex, r -> r[1] = "moved"))]}, "\n");
od;
DL := Runtime() + 360000;;
PRInit();; done := 0;;
for i in [1..NrSmallGroups(128)] do
  if Runtime() > DL then break; fi;
  P := SmallGroup(128, i);
  if RankPGroup(P) >= 3 then PRTest(P, [128, i]); fi;
  done := i;
od;
Print("128 ids 1..", done, " abelianD=", PR.Dab, " nonabelianD=", PR.Dnab, "\n");
Print("  fixed-iso examples: ", Filtered(PR.ex, r -> r[1] = "fixed"), "\n");
Print("  moved-iso examples (first 12): ", Filtered(PR.ex, r -> r[1] = "moved"){[1..Minimum(12, Number(PR.ex, r -> r[1] = "moved"))]}, "\n");
QUIT;
