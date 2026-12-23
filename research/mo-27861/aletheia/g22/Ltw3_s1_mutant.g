Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# Independent screen for claim Ltw3.
# F_A(XX) = Hom(A,Z(XX)) x| Aut(XX)  (postcomposition action), built from scratch:
# Hom(A,Z) = prod_i Omega_{n_i}(Z) for A = prod_i C_{n_i}, Aut(XX) acting diagonally.
# a(XX) = 2-rank (max rank of an elementary abelian 2-subgroup), computed exactly by DFS.

# MUTANT: false variant drops the 'nonabelian' hypothesis in the a(F_A(Y)) >= a(Y)+1 step:
#   'If P and Y=F_A(P) are both 2-groups, then a(F_A(Y)) >= a(Y)+1.'
MUTANT := true;
WW := 0;
T0 := Runtime();

OmegaN := function(Z, n)
  return Subgroup(Z, Filtered(AsList(Z), z -> IsOne(z^n)));
end;

ToNice := function(S)
  if IsSolvableGroup(S) then return Image(IsomorphismPcGroup(S)); fi;
  return Image(IsomorphismPermGroup(S));
end;

FA := function(A, XX)
  local Z, Ws, aut, iso, P, pgens, N, ngens, srcs, i, w, autsN, AN, hom, S, homsize;
  Z := Centre(XX);
  Ws := Filtered(List(AbelianInvariants(A), n -> OmegaN(Z, n)), W -> Size(W) > 1);
  homsize := Product(List(Ws, Size));
  aut := AutomorphismGroup(XX);
  iso := IsomorphismPermGroup(aut);
  P := Image(iso);
  if Length(Ws) = 0 then
    S := P;
  else
    N := DirectProduct(Ws);
    ngens := []; srcs := [];
    for i in [1..Length(Ws)] do
      for w in GeneratorsOfGroup(Ws[i]) do
        Add(ngens, Image(Embedding(N, i), w)); Add(srcs, [i, w]);
      od;
    od;
    if Size(P) = 1 then
      S := N;
    else
      pgens := GeneratorsOfGroup(P);
      autsN := List(pgens, function(p)
        local alpha;
        alpha := PreImagesRepresentative(iso, p);
        return GroupHomomorphismByImages(N, N, ngens,
                 List(srcs, s -> Image(Embedding(N, s[1]), Image(alpha, s[2]))));
      end);
      if ForAny(autsN, f -> f = fail) then ScreenFail("FA: automorphism construction failed"); fi;
      AN := Group(autsN, IdentityMapping(N));
      hom := GroupHomomorphismByImages(P, AN, pgens, autsN);
      if hom = fail then ScreenFail("FA: action not a homomorphism"); fi;
      S := SemidirectProduct(P, hom, N);
    fi;
  fi;
  if Size(S) <> homsize * Size(aut) then ScreenFail("FA: wrong order"); fi;
  return ToNice(S);
end;

IsoQ := function(G, H)
  if Size(G) <> Size(H) then return false; fi;
  if IdGroupsAvailable(Size(G)) then return IdGroup(G) = IdGroup(H); fi;
  return IsomorphismGroups(G, H) <> fail;
end;

# 2-rank via DFS over elementary abelian subgroups E of a Sylow 2-subgroup S.
# Every maximal elementary abelian E' >= E contains Omega_1(Z(C_S(E))), so E is saturated
# by that before branching. Returns the exact 2-rank, or stops early once >= target.
TwoRankAtLeast := function(G, target)
  local S, best, visited, dfs, sat;
  if Size(G) mod 2 = 1 then return 0; fi;
  S := SylowSubgroup(G, 2);
  S := Image(IsomorphismPcGroup(S));
  best := 0; visited := [];
  sat := function(E)
    local C, E2;
    while true do
      C := Centralizer(S, E);
      E2 := ClosureGroup(E, Filtered(AsList(Centre(C)), z -> IsOne(z^2)));
      if Size(E2) = Size(E) then return [E, C]; fi;
      E := E2;
    od;
  end;
  dfs := function(E)
    local C, lc, r, cl, t, E2, key, ec;
    ec := sat(E); E := ec[1]; C := ec[2];
    if not IsElementaryAbelian(E) and Size(E) > 1 then ScreenFail("TwoRank: internal error"); fi;
    r := Log(Size(E), 2);
    if r > best then best := r; fi;
    lc := Log(Size(C), 2);
    if best >= target or lc <= best then return; fi;
    for cl in ConjugacyClasses(C) do
      t := Representative(cl);
      if Order(t) = 2 and not t in E then
        E2 := ClosureGroup(E, t);
        key := AsSSortedList(E2);
        if not key in visited then
          AddSet(visited, key);
          dfs(E2);
          if best >= target or best >= lc then return; fi;
        fi;
      fi;
    od;
  end;
  dfs(TrivialSubgroup(S));
  return best;
end;
TwoRank := G -> TwoRankAtLeast(G, infinity);

Is2Group := G -> Size(G) = 1 or (IsPrimePowerInt(Size(G)) and Size(G) mod 2 = 0);
C := n -> CyclicGroup(IsPcGroup, n);
DP := function(a, b) return DirectProduct(a, b); end;
Anames := ["C2", "C4", "C2xC2", "C6", "C2xC4", "C12"];
Alist := [C(2), C(4), DP(C(2), C(2)), C(6), DP(C(2), C(4)), C(12)];
Sylow2Cyclic := A -> IsCyclic(SylowSubgroup(A, 2));

# known-answer controls for the 2-rank routine
for pr in [[SmallGroup(8,3),2],[SmallGroup(8,4),1],[SmallGroup(8,5),3],[SymmetricGroup(4),2],
           [PSL(3,2),2],[SmallGroup(16,14),4],[SmallGroup(32,49),3],[SmallGroup(32,50),2],
           [SymmetricGroup(6),3],[SmallGroup(64,267),6],[GL(4,2),4]] do
  if TwoRank(pr[1]) <> pr[2] then ScreenFail(Concatenation("CONTROL TwoRank ", String(Size(pr[1])))); fi;
od;
Print("TwoRank controls ok\n");

# ---------- Test 0: construction sanity -- Aut(K x N) = Aut(K) x F_{K/K'}(N) for complete K
for K in [SymmetricGroup(3), SymmetricGroup(4)] do
  Kab := Image(IsomorphismPcGroup(K / DerivedSubgroup(K)));
  for N in [C(2), C(4), DP(C(2), C(2)), SmallGroup(8, 3), SmallGroup(8, 4), SmallGroup(8, 2), C(3), C(6)] do
    if Size(K) * Size(N) <= 200 then
      lhs := AutSucc(DirectProduct(K, N));
      rhs := DirectProduct(K, FA(Kab, N));
      if not IsoQ(lhs, rhs) then ScreenFail(Concatenation("T0 Aut(KxN) mismatch ", String(IdGroup(K)), String(IdGroup(N)))); fi;
    fi;
  od;
od;
# F_A(1) = 1 and F_A(C2) = C2^{2-rank of A}
for i in [1..Length(Alist)] do
  if Size(FA(Alist[i], TrivialGroup(IsPcGroup))) <> 1 then ScreenFail("T0 F_A(1)"); fi;
  F := FA(Alist[i], C(2));
  if IsoQ(F, C(2)) <> Sylow2Cyclic(Alist[i]) then ScreenFail(Concatenation("T0/T3 fixed point C2 vs Sylow2(A) cyclic, A=", Anames[i])); fi;
od;
Print("T0 ok ", Runtime() - T0, "\n");

# ---------- Test 1: a(F_A(XX)) >= a(XX) for all groups of order <= 24 (and some order 32)
cnt := 0;
Xs := [];
for n in [2..24] do Append(Xs, AllSmallGroups(n)); od;
Append(Xs, List([2, 18, 22, 27, 43, 44, 49, 50], k -> SmallGroup(32, k)));
for XX in Xs do
  aX := TwoRank(XX);
  for i in [1..Length(Alist)] do
    if Size(AutomorphismGroup(XX)) * Size(Centre(XX))^Length(AbelianInvariants(Alist[i])) <= 3000000 then
      F := FA(Alist[i], XX);
      aF := TwoRank(F);
      cnt := cnt + 1;
      if aF < aX then ScreenFail(Concatenation("T1 a(F_A(XX))<a(XX) X=", String(IdGroup(XX)), " A=", Anames[i])); fi;
    fi;
  od;
od;
Print("T1 ok cases=", cnt, " t=", Runtime() - T0, "\n");

# ---------- Test 2: P, Y=F_A(P) nonabelian 2-groups => a(F_A(Y)) >= a(Y)+1
#            (F_A(Y) itself need not be a 2-group; such cases are included)
Hyp2 := function(PP, Y)
  if MUTANT then return Is2Group(PP) and Is2Group(Y); fi;
  return Is2Group(PP) and Is2Group(Y) and not IsAbelian(PP) and not IsAbelian(Y);
end;
cnt := 0; non2 := 0; skipped := 0; CY := 0;
Ps := Concatenation(AllSmallGroups(2), AllSmallGroups(4), AllSmallGroups(8), AllSmallGroups(16),
                    List([2, 4, 5, 6, 7, 18, 22, 27, 43, 49, 50], k -> SmallGroup(32, k)));
for PP in Ps do
  for i in [1..Length(Alist)] do
    Y := FA(Alist[i], PP);
    if Hyp2(PP, Y) then
      CY := Centre(Y);
      cost := Size(AutomorphismGroup(Y)) * Product(List(AbelianInvariants(Alist[i]), n -> Size(OmegaN(CY, n))));
      if cost > 3000000 then
        skipped := skipped + 1;
      else
        aY := TwoRank(Y);
        F := FA(Alist[i], Y);
        t1 := Runtime(); aF := TwoRankAtLeast(F, aY + 1);
        if Runtime() - t1 > 5000 then Print("  slow T2 ", IdGroup(PP), " ", Anames[i], " ", Runtime() - t1, "\n"); fi;
        cnt := cnt + 1;
        if not Is2Group(F) then non2 := non2 + 1; fi;
        if aF < aY + 1 then ScreenFail(Concatenation("T2 a(F_A(Y))<a(Y)+1 P=", String(IdGroup(PP)), " A=", Anames[i], " |Y|=", String(Size(Y)))); fi;
      fi;
    fi;
  od;
od;
if cnt < 15 or non2 < 2 then ScreenFail("T2 too few cases where hypotheses bite"); fi;
Print("T2 ok cases=", cnt, " (F_A(Y) not a 2-group: ", non2, ", skipped ", skipped, ") t=", Runtime() - T0, "\n");

# ---------- Test 3: no periodic F_A-orbit of 2-groups except 1 and (A Sylow-2 cyclic) C2
t3cnt := 0;
for XX in Filtered(Concatenation(Concatenation(List([2..16], n -> AllSmallGroups(n))), List([2, 18, 27, 49], k -> SmallGroup(32, k))), Is2Group) do
  for i in [1..Length(Alist)] do
    orbit := [XX]; WW := XX;
    for step in [1..3] do
      if not Is2Group(WW) or Size(WW) > 256 then break; fi;
      WW := FA(Alist[i], WW); t3cnt := t3cnt + 1;
      if ForAny(orbit, W -> IsoQ(W, WW)) then
        if not (IsoQ(WW, C(2)) and IsoQ(XX, C(2)) and Sylow2Cyclic(Alist[i])) then
          ScreenFail(Concatenation("T3 unexpected periodic 2-group orbit from ", String(IdGroup(XX)), " A=", Anames[i]));
        fi;
        break;
      fi;
      Add(orbit, WW);
    od;
  od;
od;
if t3cnt < 100 then ScreenFail("T3 too few orbit cases"); fi;
Print("T3 ok orbit steps=", t3cnt, " t=", Runtime() - T0, "\n");

# ---------- Test 4: G = K x N, K complete with |K/K'| even, N a 2-group of order >= 4:
#             Aut^n(G) is never G (n = 1..3); with |N| = 2 and cyclic A, Aut(G) = G (excluded case).
for K in [SymmetricGroup(3)] do
  for N in [C(4), DP(C(2), C(2)), SmallGroup(8, 3), SmallGroup(8, 4), C(8), SmallGroup(8, 2)] do
    GG := DirectProduct(K, N); WW := GG;
    for step in [1..3] do
      if Size(WW) > 20000 then break; fi;
      WW := AutSucc(WW);
      if IsoQ(WW, GG) then ScreenFail(Concatenation("T4 Aut^n(S3 x N) = S3 x N for |N|>=4, N=", String(IdGroup(N)))); fi;
    od;
  od;
od;
if not IsoQ(AutSucc(DirectProduct(SymmetricGroup(3), C(2))), DirectProduct(SymmetricGroup(3), C(2))) then
  ScreenFail("T4 control: Aut(S3 x C2) should be S3 x C2");
fi;
Print("T4 ok t=", Runtime() - T0, "\n");

ScreenPass();
