Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# P: pc p-group, pi: epi P -> Q, Q perm group. Returns Y = T_Q(P) (pc), piY: Y->Q,
# and autToY(a): element of ker(piY) for an automorphism a of P with pi o a = pi.
TQ := function(P, pi, Q)
  local N, A, AN, gensQ, pre, ZQ, R, h1, pts, AIp, qs, h2p, qel, qpre, barOf, ANgens, ANp, barp, conjPerm, InnP, gensAp, qOfPerm, D, e1, e2, p1, gensT, T, iso, Y, piY, autToY, permOf;
  N := Kernel(pi);
  A := AutomorphismGroup(P);
  AN := Stabilizer(A, N, function(U, a) return Image(a, U); end);
  gensQ := GeneratorsOfGroup(Q);
  pre := List(gensQ, q -> PreImagesRepresentative(pi, q));
  ZQ := Centre(Q);
  h1 := NaturalHomomorphismByNormalSubgroup(Q, ZQ);
  R := Image(h1);
  pts := AsList(P);
  permOf := a -> PermList(List(pts, x -> Position(pts, Image(a, x))));
  qel := AsList(Q);
  qpre := List(qel, q -> PreImagesRepresentative(pi, q));
  barOf := a -> PermList(List(qpre, x -> Position(qel, Image(pi, Image(a, x)))));
  ANgens := GeneratorsOfGroup(AN);
  ANp := Group(List(ANgens, permOf), ());
  barp := GroupHomomorphismByImages(ANp, SymmetricGroup(Length(qel)), List(ANgens, permOf), List(ANgens, barOf));
  conjPerm := q -> PermList(List(qel, x -> Position(qel, x^q)));
  InnP := Group(List(gensQ, conjPerm), ());
  AIp := PreImage(barp, Intersection(Image(barp), InnP));
  gensAp := GeneratorsOfGroup(AIp);
  qOfPerm := function(g) local c; c := Image(barp, g); return First(qel, q -> conjPerm(q) = c); end;
  qs := List(gensAp, qOfPerm);
  h2p := GroupHomomorphismByImages(AIp, R, gensAp, List(qs, q -> Image(h1, q)));  D := DirectProduct(Q, AIp);
  e1 := Embedding(D, 1); e2 := Embedding(D, 2); p1 := Projection(D, 1);
  gensT := Concatenation(List(GeneratorsOfGroup(ZQ), z -> Image(e1, z)),
             List(GeneratorsOfGroup(Kernel(h2p)), k -> Image(e2, k)),
             List([1..Length(gensAp)], i -> Image(e1, qs[i]) * Image(e2, gensAp[i])));
  T := Group(gensT, One(D));
  if not IsPGroup(T) then return rec(Y := T, notp := true); fi;
  iso := IsomorphismPcGroup(T);
  Y := Image(iso);
  piY := GroupHomomorphismByImages(Y, Q, List(gensT, g -> Image(iso, g)), List(gensT, g -> Image(p1, g)));
  autToY := a -> Image(iso, Image(e2, permOf(a)));
  return rec(Y := Y, piY := piY, autToY := autToY, sizeAI := Size(AIp));
end;

LogP := function(n, p) return LogInt(n, p); end;

Analyse := function(P, pi, Q, p, maxY)
  local r1, Y, piY, V, ZY, B, b, N, C, S, PhiP, dP, Sb, gensP, E, m, CVE, g, t, r2, X, W, dQ, lhs, rhs, fs, s, i, img, a, central;
  if not IsPGroup(P) then return fail; fi;
  r1 := TQ(P, pi, Q); Y := r1.Y;
  if IsBound(r1.notp) or Size(Y) > maxY then return rec(skip := Size(Y)); fi;
  piY := r1.piY;
  V := Kernel(piY); ZY := Centre(Y); B := Intersection(V, ZY);
  b := RankPGroup(B);
  N := Kernel(pi); C := Intersection(N, Centre(P));
  PhiP := FrattiniSubgroup(P);
  S := Intersection(Omega(C, p, 1), PhiP);
  dP := RankPGroup(P);
  gensP := MinimalGeneratingSet(P);
  Sb := Pcgs(S);  # basis of elementary abelian S
  E := [];
  for i in [1..dP] do
    for s in Sb do
      img := ShallowCopy(gensP); img[i] := gensP[i] * s;
      a := GroupHomomorphismByImages(P, P, gensP, img);
      Add(E, r1.autToY(a));
    od;
  od;
  E := Subgroup(Y, Concatenation(E, [One(Y)]));
  m := LogP(Size(E), p);
  if m <> dP * Length(Sb) then Error("E dim"); fi;
  if not IsSubset(V, E) then Error("E not in V"); fi;
  CVE := Centralizer(V, E);
  g := LogP(Index(V, CVE), p);
  t := LogP(Size(Intersection(E, Centralizer(Y, V))), p);
  r2 := TQ(Y, piY, Q); X := r2.Y;
  if IsBound(r2.notp) then return rec(skip := -1, sY := Size(Y)); fi;
  W := Kernel(r2.piY);
  central := IsSubset(Centre(X), W);
  dQ := RankPGroup(Q);
  lhs := LogP(Size(W), p);
  rhs := dQ * b + Maximum(1, m - t + g);
  return rec(P := IdGroup(P), Y := SafeId(Y), sY := Size(Y), sX := Size(X), central := central, logW := lhs, rhs := rhs, b := b, m := m, t := t, g := g, mbound := t * p^g, dQ := dQ);
end;




# ---------------- harness ----------------
MUTANT := true;   # MUTANT: claims strict m < t*p^g
nTested := 0; nPosG := 0; nEqM := 0; nCentralSeen := 0;

CheckLocal := function(res, p, label)
  local ok1, ok2;
  if res.central then nCentralSeen := nCentralSeen + 1; return; fi;   # hypothesis: W noncentral
  nTested := nTested + 1;
  if res.g > 0 then nPosG := nPosG + 1; fi;
  if res.m = res.t * p^res.g then nEqM := nEqM + 1; fi;
  ok1 := res.logW >= res.dQ * res.b + Maximum(1, res.m - res.t + res.g);
  if MUTANT then
    ok2 := res.m <= res.t * p^res.g - 1;
  else
    ok2 := res.m <= res.t * p^res.g;
  fi;
  if not ok1 then ScreenFail(Concatenation("kernel bound violated at ", label, " ", String(res))); fi;
  if not ok2 then ScreenFail(Concatenation("m vs t p^g bound violated at ", label, " ", String(res))); fi;
end;

# Control 1: T_Q(Q) with pi = id is isomorphic to Q.
Q := Image(IsomorphismPermGroup(SmallGroup(8,3)));
P := SmallGroup(8,3);
r := TQ(P, IsomorphismGroups(P, Q), Q);
if IsBound(r.notp) or IdGroup(r.Y) <> [8,3] or Size(Kernel(r.piY)) <> 1 then ScreenFail("control T_Q(Q)"); fi;
# Control 2: |ker(T_Q(P)->Q)| equals the brute-force count of automorphisms a with pi o a = pi.
P := SmallGroup(32, 27);
Nn := First(NormalSubgroups(P), U -> Index(P, U) = 8 and IdGroup(P/U) = [8,3]);
h := NaturalHomomorphismByNormalSubgroup(P, Nn);
pi := h * IsomorphismGroups(Image(h), Q);
r := TQ(P, pi, Q);
cnt := Number(AsList(AutomorphismGroup(P)), a -> ForAll(GeneratorsOfGroup(P), x -> Image(pi, Image(a, x)) = Image(pi, x)));
if Size(Kernel(r.piY)) <> cnt or Size(r.Y) <> 8 * cnt then ScreenFail("control kernel count"); fi;
Print("controls OK, |V| = ", cnt, "\n");

specs := [ [[8,3], 16, [1..14], 2], [[8,3], 32, [1..51], 2], [[8,4], 32, [1..51], 2],
           [[8,3], 64, [18..42], 2] ];
t0 := Runtime();
for spec in specs do
  qid := spec[1]; Q := Image(IsomorphismPermGroup(SmallGroup(qid)));
  for k in spec[3] do
    P := SmallGroup(spec[2], k);
    for Nn in NormalSubgroups(P) do
      if Index(P, Nn) = qid[1] and IdGroup(P/Nn) = qid then
        h := NaturalHomomorphismByNormalSubgroup(P, Nn);
        pi := h * IsomorphismGroups(Image(h), Q);
        res := Analyse(P, pi, Q, spec[4], 2^9);
        if not IsBound(res.skip) then
          CheckLocal(res, spec[4], String([qid, spec[2], k]));
        fi;
      fi;
    od;
  od;
od;
Print("local cases tested=", nTested, " with g>0: ", nPosG, " equality m=t p^g: ", nEqM, " central W skipped: ", nCentralSeen, " time=", Runtime() - t0, "\n");
if nTested < 30 or nPosG < 5 then ScreenFail("too few informative local cases"); fi;

# Global consequence: no nonconstant periodic automorphism tower has a non-prime-power member
# of order < 118098. Scan towers from small non-prime-power groups.
SameGrp := function(A, B)
  if Size(A) <> Size(B) then return false; fi;
  if IdGroupsAvailable(Size(A)) then return IdGroup(A) = IdGroup(B); fi;
  return IsomorphismGroups(A, B) <> fail;
end;
t0 := Runtime(); nTow := 0; A := fail;
for n in [2..60] do
  if not IsPrimePowerInt(n) then
    for G in AllSmallGroups(n) do
      L := [G]; nTow := nTow + 1;
      for step in [1..5] do
        A := AutSucc(L[Length(L)]);
        if Size(A) > 5000 then break; fi;
        if SameGrp(A, L[Length(L)]) then break; fi;
        j := PositionProperty(L{[1..Length(L)-1]}, B -> SameGrp(A, B));
        if j <> fail then
          if ForAny(L{[j..Length(L)]}, B -> not IsPrimePowerInt(Size(B)) and Size(B) < 118098) then
            ScreenFail(Concatenation("small nonconstant periodic tower from ", String(IdGroup(G))));
          fi;
          break;
        fi;
        Add(L, A);
      od;
    od;
  fi;
od;
Print("towers scanned=", nTow, " time=", Runtime() - t0, "\n");
ScreenPass();

