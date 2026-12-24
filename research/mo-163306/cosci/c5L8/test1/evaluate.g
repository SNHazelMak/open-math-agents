# Evaluator for mo-163306 candidates. A candidate file must define a function `Candidate()` that returns a finite
# 2-group P (pc, permutation or matrix group; converted to a pc group).
# Every N with Phi(P) <= N and P/N = C2^2 is examined (d(P) <= 5).
# Score (max 100):
#   10  P is a 2-group with d(P) >= 2 and a C4 quotient
#   + max over N of [ 45 * invmatch(best C4-kernel M, N) + 45 * mean pairwise invmatch(G1, G2, G3) ]
#   capped at 99 unless exact isomorphism tests confirm M ~= N and G1 ~= G2 ~= G3 (then 100, a full witness).
# Prints one line: EVAL {"score":..,"max":100,"valid":..,"summary":"..","size":..}

LoadPackage("smallgrp");

EvInv := function(G)
  local Z, D;
  Z := Centre(G);
  D := DerivedSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z), List(LowerCentralSeries(G), Size),
          List(DerivedSeries(G), Size), Exponent(G), RankPGroup(G), AbelianInvariants(D),
          AbelianInvariants(FrattiniSubgroup(G)), List(UpperCentralSeries(G), Size),
          Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)), AbelianInvariants(Centralizer(G, D)),
          Collected(List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]))];
end;

EvMatch := function(a, b)
  return Number([1..Length(a)], i -> a[i] = b[i]) / Length(a);
end;

EvIso := function(A, B)
  if Size(A) <> Size(B) then return false; fi;
  if Size(A) <= 256 then return IdGroup(A) = IdGroup(B); fi;
  return IsomorphismGroups(A, B) <> fail;
end;

EvKernelsToC4 := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4);
  c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
  res := []; seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      Add(res, PreImage(hab, Kernel(hom)));
    fi;
  od;
  return res;
end;

# All [N, [G1, G2, G3]] with Phi(P) <= N, P/N = C2^2; the Gi are the maximal subgroups containing N.
EvTriples := function(P)
  local phi, V, pc, d, funcs, maxsub, f, kerbasis, K, res, i1, i2, i3;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  pc := Pcgs(V);
  d := Length(pc);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  maxsub := [];
  for f in funcs do
    kerbasis := NullspaceMat(TransposedMat([f]));
    K := Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
    Add(maxsub, PreImage(phi, K));
  od;
  res := [];
  for i1 in [1..Length(funcs)] do
    for i2 in [i1 + 1..Length(funcs)] do
      i3 := Position(funcs, funcs[i1] + funcs[i2]);
      if i3 > i2 then
        Add(res, [Intersection(maxsub[i1], maxsub[i2]), [i1, i2, i3]]);
      fi;
    od;
  od;
  return [maxsub, res];
end;

EvEvaluate := function(P)
  local ab, Ms, invMs, tt, maxsub, invMax, best, bestsum, tr, invN, mN, invG, mG, s, exact, G, c2, j;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  if not IsPGroup(P) or PrimePGroup(P) <> 2 then return [0, false, "not a 2-group"]; fi;
  ab := AbelianInvariants(P);
  if Length(ab) < 2 or not ForAny(ab, x -> x mod 4 = 0) then return [0, false, "d(P)<2 or no C4 quotient"]; fi;
  if Length(ab) > 5 then return [10, false, "d(P)>5 too many N"]; fi;
  if IsAbelian(P) then return [10, false, "abelian P is impossible (LR argument)"]; fi;
  if Size(P) <= 256 then return [20, false, "|P|<=256 is excluded by the exhaustive SmallGroups search; need |P|>=512"]; fi;
  if Length(ab) < 3 then return [20, false, "d(P)=2 forces N=Phi(P) inside K=M*Phi(P) (Case 1), impossible by Theorem 4; need d(P)>=3"]; fi;
  if Length(ab) = 3 and NilpotencyClassOfGroup(P) <= 2 then return [20, false, "class<=2 with d(P)=3 is impossible (obstruction C); need class>=3 or d>=4"]; fi;
  # Aletheia r9 Theorem 12: every witness has |P| >= 4096; r11 Theorem 18 (review + grok audit,
  # conditional on r9 Thm 12, r9 Lemmas 3-4, r10 Thm 8): |P| >= 8192.
  if Size(P) < 8192 then return [20, false, "|P| < 8192 is impossible (Aletheia r9 Thm 12 + r11 Thm 18)"]; fi;
  Ms := EvKernelsToC4(P);
  invMs := List(Ms, EvInv);
  tt := EvTriples(P);
  maxsub := tt[1];
  invMax := [];
  best := 15; bestsum := "no Case-2 pair (M*N=P) with any C4-kernel M";
  for tr in tt[2] do
    # Theorem 4: only Case 2 (M*N = P) can give a witness, so only those M count.
    c2 := Filtered([1..Length(Ms)], j -> Size(ClosureGroup(Ms[j], tr[1])) = Size(P));
    if c2 = [] then continue; fi;
    # Obstruction B (Aletheia r1): in Case 2, N (hence M) must be non-abelian.
    if IsAbelian(tr[1]) then
      if best <= 15 then best := 16; bestsum := "only Case-2 pairs with abelian N (impossible by obstruction B)"; fi;
      continue;
    fi;
    # Theorem B (Aletheia r1 YES track): M' = P' forces distinct G_i^ab, so a witness needs |N'| = |M'| < |P'|.
    if Size(DerivedSubgroup(tr[1])) = Size(DerivedSubgroup(P)) then
      if best <= 17 then best := 18; bestsum := "only Case-2 pairs with |N'| = |P'| (impossible by Theorem B)"; fi;
      continue;
    fi;
    # Theorem 11 (Aletheia r2 NO track): no witness has |N'| = 2, so |N'| >= 4 and |P'| >= 8.
    if Size(DerivedSubgroup(tr[1])) < 4 then
      if best <= 18 then best := 19; bestsum := "only Case-2 pairs with |N'| = 2 (impossible by Theorem 11)"; fi;
      continue;
    fi;
    # Aletheia r3 (sub-cases i and ii closed): every witness has |P'| >= 16.
    if Size(DerivedSubgroup(P)) < 16 then
      if best <= 18 then best := 19; bestsum := "Case-2 pair but |P'| < 16 (impossible by Aletheia r3: sub-cases i and ii closed)"; fi;
      continue;
    fi;
    # Aletheia r4: no witness with class(N) <= 2 and N' elementary abelian (M ~ N, so this applies to N).
    if NilpotencyClassOfGroup(tr[1]) <= 2 and IsElementaryAbelian(DerivedSubgroup(tr[1])) then
      if best <= 18 then best := 19; bestsum := "Case-2 pair with class(N)<=2 and N' elementary abelian (impossible by Aletheia r4)"; fi;
      continue;
    fi;
    # Aletheia r5 Theorem 10 / r6: every witness has |M'| = |N'| >= 16 (C8, C4xC2, C2^3, D8, Q8 excluded).
    if Size(DerivedSubgroup(tr[1])) < 16 then
      if best <= 18 then best := 19; bestsum := "Case-2 pair with |N'| <= 8 (impossible by Aletheia r5 Thm 10 + r6)"; fi;
      continue;
    fi;
    # Aletheia r6 (review/audit): every Case-2 witness has C_P(N) = Z(N).
    # cosci c1 H4.2 (accepted): |N/N'| >= 32. H4.4 (accepted, minor): class(N) >= 3. H1.1/H1.2 (accepted): N has no abelian maximal subgroup.
    if Index(tr[1], DerivedSubgroup(tr[1])) < 32 then
      if best <= 18 then best := 19; bestsum := "|N/N'| < 32 (impossible by cosci c1 H4.2)"; fi;
      continue;
    fi;
    if NilpotencyClassOfGroup(tr[1]) <= 2 then
      if best <= 18 then best := 19; bestsum := "class(N) <= 2 (impossible by cosci c1 H4.4)"; fi;
      continue;
    fi;
    if ForAny(MaximalSubgroupClassReps(tr[1]), IsAbelian) then
      if best <= 18 then best := 19; bestsum := "N has an abelian maximal subgroup (impossible by cosci c1 H1.1)"; fi;
      continue;
    fi;
    # Aletheia r9 Theorem 2 / Lemma 3: d(N) >= 4 and d(P) <= d(N).
    if Length(AbelianInvariants(tr[1])) < 4 or Length(ab) > Length(AbelianInvariants(tr[1])) then
      if best <= 18 then best := 19; bestsum := "d(N) < 4 or d(P) > d(N) (impossible by Aletheia r9 Thm 2/Lemma 3)"; fi;
      continue;
    fi;
    # Aletheia r9 Theorem 16: N' elementary => |N/N'| >= 64; |P| = 4096 => |N'| = 16, |N/N'| = 64, d(N') >= 3.
    if (IsElementaryAbelian(DerivedSubgroup(tr[1])) and Index(tr[1], DerivedSubgroup(tr[1])) < 64) or
       (Size(P) = 4096 and (Size(DerivedSubgroup(tr[1])) <> 16 or Index(tr[1], DerivedSubgroup(tr[1])) <> 64
                            or Length(MinimalGeneratingSet(DerivedSubgroup(tr[1]))) < 3)) then
      if best <= 18 then best := 19; bestsum := "violates Aletheia r9 Thm 16 (elementary N' needs |N/N'|>=64; |P|=4096 needs |N'|=16, |N/N'|=64, d(N')>=3)"; fi;
      continue;
    fi;
    # Aletheia r10 Theorem 8 (review + grok audit): at |P| = 4096, N/N' is not C8xC2^3.
    if Size(P) = 4096 and AbelianInvariants(tr[1]) = [2, 2, 2, 8] then
      if best <= 18 then best := 19; bestsum := "|P|=4096 with N/N' ~ C8xC2^3 (impossible by Aletheia r10 Thm 8)"; fi;
      continue;
    fi;
    if Size(Centralizer(P, tr[1])) <> Size(Centre(tr[1])) then
      if best <= 18 then best := 19; bestsum := "C_P(N) <> Z(N) (impossible by Aletheia r6)"; fi;
      continue;
    fi;
    # Aletheia r5 review/audit: no witness with d(M') <= 2 and (P')^2 cyclic (e.g. P' = C_{2^k} x C2^2).
    if Length(MinimalGeneratingSet(DerivedSubgroup(tr[1]))) <= 2 and IsCyclic(Agemo(DerivedSubgroup(P), 2)) then
      if best <= 18 then best := 19; bestsum := "d(N') <= 2 with (P')^2 cyclic (impossible by Aletheia r5)"; fi;
      continue;
    fi;
    # Aletheia r5: every witness has M' meet N' nontrivial.
    c2 := Filtered(c2, j -> Size(Intersection(DerivedSubgroup(Ms[j]), DerivedSubgroup(tr[1]))) > 1);
    # Aletheia r6 audit: no Case-2 witness has a central involution of P outside M.
    c2 := Filtered(c2, j -> IsSubset(Ms[j], Omega(Centre(P), 2, 1)));
    if c2 = [] then
      if best <= 18 then best := 19; bestsum := "Case-2 pairs only with M' meet N' = 1 or Omega_1(Z(P)) not in M (impossible by Aletheia r5/r6)"; fi;
      continue;
    fi;
    # Obstruction D (Aletheia r1): P/N acts on N^ab trivially or faithfully (never with image of order 2).
    if Number(tr[2], i -> IsSubset(DerivedSubgroup(tr[1]), CommutatorSubgroup(tr[1], tt[1][i]))) = 1 then
      if best <= 16 then best := 17; bestsum := "only Case-2 pairs where P/N acts on N^ab with image of order 2 (impossible by obstruction D)"; fi;
      continue;
    fi;
    # Aletheia r8 Theorem 6 (review + grok audit): trivial action of P/N on N^ab is impossible (supersedes r7 filter).
    if IsSubset(DerivedSubgroup(tr[1]), CommutatorSubgroup(tr[1], P)) then
      if best <= 18 then best := 19; bestsum := "trivial action of P/N on N^ab (impossible by Aletheia r8 Thm 6)"; fi;
      continue;
    fi;
    # Aletheia r8 Theorem 21: every witness has class >= 3.
    if NilpotencyClassOfGroup(P) <= 2 then
      if best <= 18 then best := 19; bestsum := "class(P) <= 2 (impossible by Aletheia r8 Thm 21)"; fi;
      continue;
    fi;
    # Aletheia r8 Corollary 28: d(M') = 2 forces |P| >= 8192.
    if Length(MinimalGeneratingSet(DerivedSubgroup(tr[1]))) = 2 and Size(P) < 8192 then
      if best <= 18 then best := 19; bestsum := "d(N') = 2 with |P| < 8192 (impossible by Aletheia r8 Cor 28)"; fi;
      continue;
    fi;
    # Aletheia r8 Theorem 18: M' <> N'.
    c2 := Filtered(c2, j -> DerivedSubgroup(Ms[j]) <> DerivedSubgroup(tr[1]));
    if c2 = [] then
      if best <= 18 then best := 19; bestsum := "Case-2 pairs only with M' = N' (impossible by Aletheia r8 Thm 18)"; fi;
      continue;
    fi;
    invN := EvInv(tr[1]);
    mN := List([1..Length(Ms)], j -> 0);
    for j in c2 do mN[j] := EvMatch(invMs[j], invN); od;
    invG := List(tr[2], function(i)
      if not IsBound(invMax[i]) then invMax[i] := EvInv(maxsub[i]); fi;
      return invMax[i]; end);
    mG := (EvMatch(invG[1], invG[2]) + EvMatch(invG[1], invG[3]) + EvMatch(invG[2], invG[3])) / 3;
    s := 10 + 45 * Maximum(mN) + 45 * mG;
    if s = 100 then
      G := List(tr[2], i -> maxsub[i]);
      exact := ForAny(Filtered([1..Length(Ms)], j -> mN[j] = 1), j -> EvIso(Ms[j], tr[1]))
               and EvIso(G[1], G[2]) and EvIso(G[1], G[3]);
      if exact then
        return [100, true, Concatenation("HIT |P|=", String(Size(P)), " |N|=", String(Size(tr[1])))];
      fi;
      s := 99;
    fi;
    if s > best then
      best := s;
      bestsum := Concatenation("Case2 |P|=", String(Size(P)), " d=", String(Length(ab)), " MNmatch=",
                               String(Float(Maximum(mN))), " Gmatch=", String(Float(mG)));
    fi;
  od;
  return [best, false, bestsum];
end;

EvMain := function()
  local P, r;
  P := Candidate();
  r := EvEvaluate(P);
  Print("EVAL {\"score\":", Float(r[1]), ",\"max\":100,\"valid\":", r[2], ",\"summary\":\"", r[3],
        "\",\"size\":", Size(P), "}\n");
end;
