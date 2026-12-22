Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim S1.
# MUTANT: periodicity index shifted by one -- the tower need only return to G_1 (G_{1+k} ~ G_1), not to G_0.
START := 1;

# ---------------- claimed numbers ----------------
CL := rec(overall := 512, two := 2^9, oddp := p -> p^8,
          nilp := 52488, nonnilDirect := 39366, nondirect := 18432,
          pq_threshold := 18432);

# ---------------- helpers ----------------
AutMemo := rec();
KeyOf := function(G)
  local id;
  id := SafeId(G);
  if id = fail then return fail; fi;
  return Concatenation("k", String(id[1]), "_", String(id[2]));
end;
Iso := function(A, B)
  local a, b;
  if Size(A) <> Size(B) then return false; fi;
  a := SafeId(A); b := SafeId(B);
  if a <> fail and b <> fail then return a = b; fi;
  return IsomorphismGroups(A, B) <> fail;
end;
MemoAut := function(G)
  local k, A;
  k := KeyOf(G);
  if k <> fail and IsBound(AutMemo.(k)) then return AutMemo.(k); fi;
  A := AutSucc(G);
  if k <> fail then AutMemo.(k) := A; fi;
  return A;
end;

CAP := 1500;   # only compute Aut of members of order <= CAP
DEPTH := 7;
Tower := function(G)
  local T, j, H;
  T := [G];
  for j in [1..DEPTH] do
    H := T[j];
    if Size(H) > CAP then break; fi;
    if SafeId(H) = fail then break; fi;
    Add(T, MemoAut(H));
    if Iso(T[j+1], T[j]) then break; fi;   # stable from here on
  od;
  return T;
end;

# Detect a nonconstant periodic tower among the computed members.
# Returns fail or the list of cycle members.
nDecided := 0; nCycleChecks := 0;
CheckTower := function(T)
  local k, j, noncon;
  if Length(T) >= 2 and Iso(T[Length(T)], T[Length(T)-1]) then
    nDecided := nDecided + 1;
  fi;
  for k in [START+2 .. Length(T)] do
    nCycleChecks := nCycleChecks + 1;
    if Iso(T[k], T[START+1]) then
      noncon := ForAny([1..k-1], j -> not Iso(T[j+1], T[j]));
      if noncon then return T{[1..k]}; fi;
    fi;
  od;
  return fail;
end;

ClassifyBad := function(cyc)
  local H, msg;
  for H in cyc do
    if Size(H) < CL.overall then
      return Concatenation("member of order ", String(Size(H)), " < 512, id ", String(SafeId(H)));
    fi;
    if Size(H) < CL.pq_threshold and not (IsPGroup(H) and PrimePGroup(H) in [2,3]) then
      return Concatenation("member of order ", String(Size(H)), " < 18432 not a 2/3-group");
    fi;
  od;
  return fail;
end;

# ---------------- T1: towers of all groups of order < 128, plus 3-groups of order 243 ----------
t0 := Runtime();
orders := [1..127];
for n in orders do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    T := Tower(G);
    c := CheckTower(T);
    if c <> fail then
      r := ClassifyBad(c);
      if r <> fail then ScreenFail(Concatenation("T1 periodic nonconstant tower from ", String([n,i]), ": ", r)); fi;
    fi;
  od;
od;
Print("T1a time=", Runtime()-t0, "\n");
for i in [1..NrSmallGroups(243)] do
  G := SmallGroup(243, i);
  T := Tower(G);
  c := CheckTower(T);
  if c <> fail then
    r := ClassifyBad(c);
    if r <> fail then ScreenFail(Concatenation("T1 periodic nonconstant tower from 243-group: ", r)); fi;
  fi;
od;
Print("T1 decided(stable-reached)=", nDecided, " cycleChecks=", nCycleChecks, " time=", Runtime()-t0, "\n");
if nDecided < 300 or nCycleChecks < 1000 then ScreenFail("T1 too few decided towers (harness weak)"); fi;

# ---------------- T2: near-misses where the hypotheses bite ----------------
# Groups with |Aut G| = |G| but Aut G not iso to G: the periodicity must fail.
nNear := 0;
for n in [8, 12, 24, 40, 42, 48, 84, 108, 110, 120] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    A := MemoAut(G);
    if Size(A) = n and not Iso(A, G) then
      nNear := nNear + 1;
      T := Tower(G);
      c := CheckTower(T);
      if c <> fail and ClassifyBad(c) <> fail then
        ScreenFail(Concatenation("T2 near-miss ", String([n,i]), " is on a nonconstant periodic tower"));
      fi;
    fi;
  od;
od;
# The 2-group near miss SmallGroup(64,31) -> SmallGroup(64,196): Aut^2 must not return.
A := MemoAut(SmallGroup(64,31));
if SafeId(A) <> [64,196] then ScreenFail("T2 control 64,31"); fi;
if Size(MemoAut(A)) = 64 and Iso(MemoAut(A), SmallGroup(64,31)) then
  ScreenFail("T2 64,31 is on a 2-cycle of order 64 < 512");
fi;
Print("T2 near-misses checked=", nNear, "\n");
if nNear < 10 then ScreenFail("T2 too few near misses"); fi;

# ---------------- T3: library facts behind the per-class numbers ----------------
IsStable := G -> Size(MemoAut(G)) = Size(G) and Iso(MemoAut(G), G);
# smallest nontrivial stable 2-group
min2 := fail;
for k in [1..6] do
  if min2 = fail and ForAny(AllSmallGroups(2^k), IsStable) then min2 := 2^k; fi;
od;
if min2 <> 8 then ScreenFail(Concatenation("T3 smallest stable 2-group = ", String(min2))); fi;
# no nontrivial odd-order nilpotent stable group of order <= 102 (so 512*Q >= 512*103 > 52488)
for n in Filtered([3..102], IsOddInt) do
  for G in AllSmallGroups(n) do
    if IsNilpotentGroup(G) and IsStable(G) then
      ScreenFail(Concatenation("T3 odd stable nilpotent group of order ", String(n)));
    fi;
  od;
od;
# derived nilpotent non-p-group bound from the claimed p-group bounds
derivedNil := Minimum(min2 * CL.oddp(3), CL.two * 103, CL.oddp(3) * 103, CL.two * CL.oddp(3), min2 * CL.oddp(5));
if CL.nilp <> derivedNil then
  ScreenFail(Concatenation("T3 nilpotent bound ", String(CL.nilp), " <> derived ", String(derivedNil)));
fi;
# complete groups: smallest, smallest with 3 not dividing |K/K'|, none of order <= 76 with odd |K/K'|
complete := [];
for n in [2..76] do
  for G in AllSmallGroups(n) do
    if Size(Center(G)) = 1 and Size(MemoAut(G)) = n then Add(complete, G); fi;
  od;
od;
if List(complete, IdGroup) <> [[6,1],[20,3],[24,12],[42,1],[54,6]] then
  ScreenFail(Concatenation("T3 complete groups <= 76: ", String(List(complete, IdGroup))));
fi;
if ForAny(complete, K -> IsOddInt(Size(K) / Size(DerivedSubgroup(K)))) then
  ScreenFail("T3 complete group of order <= 76 with odd abelianisation");
fi;
K3 := First(complete, K -> (Size(K) / Size(DerivedSubgroup(K))) mod 3 <> 0);
derivedDirect := Minimum(Size(K3) * CL.oddp(3), 77 * CL.two);
if CL.nonnilDirect <> derivedDirect then
  ScreenFail(Concatenation("T3 direct bound ", String(CL.nonnilDirect), " <> derived ", String(derivedDirect)));
fi;
# Aut(S3 x C3) is the direct product of the Auts (coprime abelianisation/centre), sanity of 'direct'
if Size(MemoAut(DirectProduct(SymmetricGroup(3), CyclicGroup(3)))) <> 6*2 then
  ScreenFail("T3 Aut(S3 x C3) not direct");
fi;
# Aut(S3 x C2) is NOT the direct product (Hom(S3, C2) nontrivial): nondirect case is real
if Size(MemoAut(DirectProduct(SymmetricGroup(3), CyclicGroup(2)))) = 6*1 then
  ScreenFail("T3 Aut(S3 x C2) unexpectedly direct");
fi;

# ---------------- T4: arithmetic consistency of the class bounds ----------------
if Minimum(CL.two, CL.oddp(3), CL.oddp(5), CL.nilp, CL.nonnilDirect, CL.nondirect) <> CL.overall then
  ScreenFail("T4 overall bound is not the minimum of the class bounds");
fi;
if Minimum(CL.oddp(5), CL.nilp, CL.nonnilDirect, CL.nondirect) <> CL.pq_threshold then
  ScreenFail("T4 2/3-group threshold inconsistent");
fi;
if not (CL.two < CL.pq_threshold and CL.oddp(3) < CL.pq_threshold) then
  ScreenFail("T4 2- and 3-group bounds should lie below the threshold");
fi;
Print("all tests done time=", Runtime()-t0, "\n");
ScreenPass();
