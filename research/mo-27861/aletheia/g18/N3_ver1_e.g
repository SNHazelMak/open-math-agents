Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# (1) Lemma of N3 section 6: centreless K whose nilpotent quotient has nonabelian
# Sylow 2-subgroup Q2 satisfies |K| >= 9 |Q2|.  Test all orders |Q2|*k, k in {3,5,6,7}.
t0 := Runtime(); cnt := 0; hits := [];
for n in [24,40,48,56,80,96,112,160,192,224,320,448,384] do
  for i in [1..NrSmallGroups(n)] do
    K := SmallGroup(n, i);
    if not IsTrivial(Centre(K)) then continue; fi;
    cnt := cnt + 1;
    Q := K / Last(LowerCentralSeries(K));
    S := SylowSubgroup(Q, 2);
    if not IsAbelian(S) and n < 9 * Size(S) then Add(hits, [n, i]); fi;
  od;
od;
Print("lemma |K|>=9|Q2|: centreless tested=", cnt, " violations=", hits, " time=", Runtime()-t0, "\n");
# (2) complete groups of non-prime-power order <= 127 with odd abelianization
comp := [];
for n in [2..127] do
  if IsPrimePowerInt(n) then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    K := SmallGroup(n, i);
    if IsOddInt(Size(K) / Size(DerivedSubgroup(K))) and IsTrivial(Centre(K)) then
      if Size(AutomorphismGroup(K)) = n then Add(comp, [n, i]); fi;
    fi;
  od;
od;
Print("complete, odd abelianization, order<=127: ", comp, "\n");
# smallest such complete group, for orientation (search up to 200 excluding 128,192)
comp2 := [];
for n in [128..200] do
  if IsPrimePowerInt(n) or n = 192 then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    K := SmallGroup(n, i);
    if IsOddInt(Size(K) / Size(DerivedSubgroup(K))) and IsTrivial(Centre(K)) then
      if Size(AutomorphismGroup(K)) = n then Add(comp2, [n, i]); fi;
    fi;
  od;
od;
Print("complete, odd abelianization, 128..200 (no 192): ", comp2, "\n");
# (3) Row A linear algebra.  U = F2^3 (rows), kernel line e3; S = F2^2.
f := GF(2); o := One(f); z := Zero(f);
Ugrp := Group([[o,z,o],[z,o,z],[z,z,o]], [[o,z,z],[z,o,o],[z,z,o]]);
GS := GL(2, 2);
Act := function(MU, MS)
  local M, i, j, Eij;
  M := [];
  for i in [1..3] do for j in [1..2] do
    Eij := NullMat(3, 2, f); Eij[i][j] := o;
    Add(M, Concatenation(MU^-1 * Eij * MS));
  od; od;
  return M;
end;
DP := DirectProduct(Ugrp, GS);
I6 := IdentityMat(6, f);
FixDim := function(mats)
  if Length(mats) = 0 then return 6; fi;
  return Length(NullspaceMat(List([1..6], r -> Concatenation(List(mats, M -> (M - I6)[r])))));
end;
rows := []; bad := [];
for c in ConjugacyClassesSubgroups(DP) do
  for H in AsList(c) do
    if not IsPGroup(H) then continue; fi;
    els := AsList(H);
    mats := List(els, h -> Act(Image(Projection(DP,1), h), Image(Projection(DP,2), h)));
    Hm := Group(Concatenation(mats, [I6]));
    g := LogInt(Size(Hm), 2); t := FixDim(mats);
    Add(rows, [g, t]);
    if t <= 2 and g <= 2 then
      # Row A predictions
      sTriv := ForAll(els, h -> IsOne(Image(Projection(DP,2), h)));
      fixsp := NullspaceMat(List([1..6], r -> Concatenation(List(mats, M -> (M - I6)[r]))));
      z2 := Filtered(mats, M -> not IsOne(M) and
             RankMat(Concatenation(List(IdentityMat(6,f), v -> v*(M - I6)), fixsp)) <= Length(fixsp));
      someOut := ForAny(mats, M -> RankMat(Concatenation(List(IdentityMat(6,f), v -> v*(M - I6)), fixsp)) > Length(fixsp));
      if sTriv or Length(z2) > 0 or not someOut or not IsElementaryAbelian(Hm) or 6 > t * 2^g then
        Add(bad, [g, t, sTriv, Length(z2), someOut]);
      fi;
    fi;
  od;
od;
Print("row A tensor subgroups: [g,t] collected=", Collected(rows), " bad=", bad, "\n");
Print("N3 VER1 RUN E DONE\n");
QUIT_GAP(0);
