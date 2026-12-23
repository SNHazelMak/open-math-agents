Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# ---------------------------------------------------------------------------
# Lp5b screen (independent).  Tested statements:
#  (L)  if P is a p-group, A = Aut(P) is a p-group and HYP(a(P), a(A)) holds,
#       then q(A) <= max(0, q(P)-1);
#  (F)  consequence: a p-group P with Aut(P) ~ P has q(P) = 0;
#  (T)  Aut^n(P) ~ P (P a p-group, n >= 1) implies Aut(P) ~ P; applied to every
#       p-group occurring in computed automorphism towers (cycles must be constant).
# a(G) = max rank of an elementary abelian subgroup; q(G) = min over rank-a(G)
# elementary abelian E of log_p |N'|, N = normal closure of E in G.
# ---------------------------------------------------------------------------

HYP := function(aP, aA) return aP = aA; end;          # claimed hypothesis
CONCL := function(qP, qA) return qA <= Maximum(0, qP - 1); end;

Omega1Z := function(G, p)
  return Subgroup(G, Filtered(Elements(Center(G)), x -> x^p = One(G)));
end;

# Exact a(G), q(G): every elementary abelian subgroup of maximal rank contains
# Omega_1(Z(G)); enumerate G-classes of elementary abelian overgroups level by level.
AQ := function(G, p)
  local level, next, keys, E, C, x, F, key, found, i;
  if Size(G) = 1 then return [0, 0]; fi;
  level := [Omega1Z(G, p)];
  while true do
    next := []; keys := [];
    for E in level do
      C := Centralizer(G, E);
      for x in Elements(C) do
        if x^p = One(G) and not x in E then
          F := ClosureGroup(E, x);
          key := [Size(NormalClosure(G, F)), Size(Normalizer(G, F))];
          found := false;
          for i in [1..Length(next)] do
            if keys[i] = key and (next[i] = F or IsConjugate(G, next[i], F)) then
              found := true; break;
            fi;
          od;
          if not found then Add(next, F); Add(keys, key); fi;
        fi;
      od;
    od;
    if next = [] then break; fi;
    level := next;
  od;
  return [LogInt(Size(level[1]), p),
          Minimum(List(level, E -> LogInt(Size(DerivedSubgroup(NormalClosure(G, E))), p)))];
end;

# Certified lower bound for a(G) (random greedy extension of Omega_1(Z(G))).
GreedyRank := function(G, p, target)
  local E, C, x, ok, t;
  E := Omega1Z(G, p);
  while LogInt(Size(E), p) <= target do
    C := Centralizer(G, E); ok := false;
    for t in [1..60] do
      x := Random(C);
      if Order(x) > 1 then
        x := x^(Order(x)/p);
        if not x in E then ok := true; break; fi;
      fi;
    od;
    if not ok then break; fi;
    E := ClosureGroup(E, x);
  od;
  return LogInt(Size(E), p);
end;

Iso := function(G, H)
  if Size(G) <> Size(H) then return false; fi;
  if IdGroupsAvailable(Size(G)) then return IdGroup(G) = IdGroup(H); fi;
  return IsomorphismGroups(G, H) <> fail;
end;

IsPG := function(G, p) return Size(G) > 1 and IsPGroup(G) and PrimePGroup(G) = p; end;

# ---- 1. hand-checkable controls for a, q -----------------------------------
# D8: E=C2^2 normal -> [2,0];  D16: N=<r^2,s>=D8, N'=<r^4> -> [2,1];
# D32 (32,18): N=<r^2,s>=D16, N'=<r^4> of order 4 -> [2,2];  Q16 -> [1,0];
# C2^3 -> [3,0];  C3 x C3 -> [2,0];  Heisenberg 27 -> [2,0] (E normal).
for c in [[[8,3],[2,0]], [[16,7],[2,1]], [[32,18],[2,2]], [[16,9],[1,0]],
          [[8,5],[3,0]], [[9,2],[2,0]], [[27,3],[2,0]], [[16,3],[3,0]]] do
  if AQ(SmallGroup(c[1]), Factors(c[1][1])[1]) <> c[2] then
    ScreenFail(Concatenation("control a,q of ", String(c[1])));
  fi;
od;
Print("controls OK  t=", Runtime(), "\n");

# ---- lemma check for one pair (P, A = Aut P), both p-groups -------------------
nBite := 0; nSkip := 0; nUntested := 0; nPos := 0;
LemmaCheck := function(P, A, p, tag)
  local aqP, aqA, lb;
  aqP := AQ(P, p);
  lb := GreedyRank(A, p, aqP[1]);
  # a(A) >= lb is certified; dismiss only if HYP fails for every possible a(A) >= lb
  if ForAll([lb..LogInt(Size(A), p)], x -> not HYP(aqP[1], x)) then
    nSkip := nSkip + 1; return;
  fi;
  if Size(A) > 2048 then nUntested := nUntested + 1; return; fi;
  aqA := AQ(A, p);
  if HYP(aqP[1], aqA[1]) then
    nBite := nBite + 1;
    if aqP[2] > 0 then nPos := nPos + 1; fi;
    if not CONCL(aqP[2], aqA[2]) then
      ScreenFail(Concatenation("q-descent violated at ", tag, " |P|=", String(Size(P)),
                 " a,q(P)=", String(aqP), " a,q(Aut P)=", String(aqA)));
    fi;
  fi;
end;

# ---- 2. the q-descent lemma over all 2-groups of order <= 64, 3-groups <= 81 ---
nAut := 0;
for N in [4, 8, 16, 32, 64, 9, 27, 81] do
  p := Factors(N)[1];
  for i in [1..NrSmallGroups(N)] do
    P := SmallGroup(N, i);
    A := AutSucc(P);
    if IsPG(A, p) then
      nAut := nAut + 1;
      LemmaCheck(P, A, p, String([N, i]));
    fi;
  od;
od;
Print("lemma: ", nAut, " p-group Aut's, ", nBite, " hypothesis cases (", nPos,
      " with q(P)>0), ", nSkip, " certified-skip, ", nUntested, " untested  t=", Runtime(), "\n");
if nBite < 3 then ScreenFail("lemma hypothesis never exercised"); fi;

# ---- 3. automorphism towers: cycles through p-groups must be constant;
#         the lemma is also applied to consecutive p-group levels (orders up to 512)
nT := 0; nTowerPG := 0; nB0 := nBite;
for N in [4, 8, 16, 32, 9, 27, 25] do
  for P in AllSmallGroups(N) do
    T := [P];
    for n in [1..4] do
      if Size(T[n]) > 512 then break; fi;
      Add(T, AutSucc(T[n]));
    od;
    nT := nT + 1;
    for i in [1..Length(T)] do
      if IsPGroup(T[i]) and Size(T[i]) > 1 then
        p := PrimePGroup(T[i]);
        nTowerPG := nTowerPG + 1;
        for j in [i+1..Length(T)] do
          if Iso(T[i], T[j]) and not Iso(T[i+1], T[i]) then
            ScreenFail(Concatenation("nonconstant Aut-cycle through p-group from ", String(IdGroup(P)),
                                     " at levels ", String([i-1, j-1])));
          fi;
        od;
        if Length(T) > i then
          if Iso(T[i+1], T[i]) and AQ(T[i], p)[2] <> 0 then
            ScreenFail(Concatenation("p-group fixed point with q>0 from ", String(IdGroup(P))));
          fi;
          if i > 1 and IsPG(T[i+1], p) then
            LemmaCheck(T[i], T[i+1], p, Concatenation("tower of ", String(IdGroup(P)), " level ", String(i-1)));
          fi;
        fi;
      fi;
    od;
  od;
od;
Print("towers OK: ", nT, " towers, ", nTowerPG, " p-group positions, ", nBite - nB0,
      " extra lemma cases, ", nUntested, " untested  t=", Runtime(), "\n");
if nUntested > 0 then ScreenFail("untested lemma cases (|Aut| too large)"); fi;
ScreenPass();
