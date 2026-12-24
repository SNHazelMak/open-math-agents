# L7(b) screen for the Double-row lemma (leaf_O4_equalMixed_b_draft.md, Lemma D).
# Local hypotheses only (no witness).  N-side: D normal in N, N/D ~ C4, a1(N)=2a1(D).
# M-side: D normal in M, M/D ~ C2^2, w in Omega1 Z(D) with C_M(w)=D, a1(M)=2a1(D).
SizeScreen([4000,24]);
LoadPackage("smallgrp");
MaxEl := function(G)
  local cl, el, m;
  cl := List(ConjugacyClassesSubgroups(G), Representative);
  el := Filtered(cl, IsElementaryAbelian);
  m := Maximum(List(el, Size));
  return [m, Filtered(el, A -> Size(A) = m)];
end;
QInt := function(G, reps)
  local Q, A;
  Q := G;
  for A in reps do Q := Intersection(Q, Core(G, A)); od;
  return Q;
end;
cntN := [0,0]; cntM := [0,0,0];
for n in [16, 32, 64] do
  ids := [1..NrSmallGroups(n)];
  if n = 64 then ids := Filtered(ids, i -> i mod 7 = 0); fi;
  for i in ids do
    G := SmallGroup(n, i);
    for D in NormalSubgroups(G) do
      if Index(G, D) <> 4 then continue; fi;
      Q := G / D;
      eD := MaxEl(D);
      eG := MaxEl(G);
      if eG[1] <> 2 * eD[1] then continue; fi;
      QD := QInt(D, eD[2]);
      QG := QInt(G, eG[2]);
      if IsCyclic(Q) then
        cntN[1] := cntN[1] + 1;
        for A in eG[2] do
          if not Size(Intersection(A, D)) = eD[1] then Assert(0, false); fi;
          if not IsSubset(A, QD) then Assert(0, false); fi;
        od;
        if not IsSubset(QG, QD) then Assert(0, false); fi;
        # centralizer of Q_N meets the order-two coset class of N/D
        if Index(ClosureGroup(D, Centralizer(G, QG)), D) < 2 then Assert(0, false); fi;
        cntN[2] := cntN[2] + 1;
      else
        # M-side: need w in Omega1 Z(D) with C_G(w) = D
        Z1 := Filtered(Elements(Centre(D)), x -> x^2 = One(G));
        ws := Filtered(Z1, x -> Centralizer(G, x) = D);
        if ws = [] then continue; fi;
        cntM[1] := cntM[1] + 1;
        for A in eG[2] do
          if Size(ClosureGroup(D, A)) <> Size(G) then Assert(0, false); fi;
          if Size(Intersection(A, D)) <> eD[1] / 2 then Assert(0, false); fi;
          for w in ws do
            T := ClosureGroup(Intersection(A, D), w);
            if not (IsElementaryAbelian(T) and Size(T) = eD[1]) then Assert(0, false); fi;
            if not IsSubset(T, QD) then Assert(0, false); fi;
            for h in Filtered(Elements(A), x -> not x in D) do
              if not IsSubset(Group(Comm(w, h)), Group(List(GeneratorsOfGroup(QD), q -> Comm(q, h)))) then
                Assert(0, false);
              fi;
            od;
          od;
          cntM[3] := cntM[3] + 1;
        od;
        if Size(ClosureGroup(D, Centralizer(G, QG))) <> Size(G) then Assert(0, false); fi;
        cntM[2] := cntM[2] + 1;
      fi;
    od;
  od;
od;
Print("N-side markings, passed: ", cntN, "\n");
Print("M-side markings, passed, maximizers: ", cntM, "\n");
QUIT;
