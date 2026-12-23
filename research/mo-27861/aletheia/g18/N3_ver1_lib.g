Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Verifier's independent implementation (does not reuse the screener's TQ).

VRank := function(G, p)  # d(G) for a p-group
  return LogInt(Index(G, FrattiniSubgroup(G)), p);
end;

# R(P) for the natural map P -> P/N : automorphisms acting trivially on P/N.
VRelAut := function(P, N, A)
  local AN, h, F, fel, act;
  AN := Stabilizer(A, N, function(U, a) return Image(a, U); end);
  h := NaturalHomomorphismByNormalSubgroup(P, N);
  F := Image(h); fel := AsList(F);
  act := function(f, a) return Image(h, Image(a, PreImagesRepresentative(h, f))); end;
  return Kernel(ActionHomomorphism(AN, fel, act));
end;

VHomCount := function(G, B)  # |Hom(G, B)| for abelian B
  local a, c, x, y;
  a := AbelianInvariants(G); c := AbelianInvariants(B);
  return Product(List(a, x -> Product(List(c, y -> Gcd(x, y)))), 1);
end;

# Y = <Delta(P), V> as permutation group on P-points and Q-points.
VBuildY := function(P, N, V)
  local pts, nP, h, F, fel, nF, permP, permF, gens, x, v, Y, VY, Qpts;
  pts := AsList(P); nP := Length(pts);
  h := NaturalHomomorphismByNormalSubgroup(P, N);
  F := Image(h); fel := AsList(F); nF := Length(fel);
  permP := a -> PermList(Concatenation(List(pts, y -> Position(pts, Image(a, y))), [nP+1..nP+nF]));
  permF := q -> PermList(Concatenation([1..nP], List(fel, f -> nP + Position(fel, f * q))));
  gens := [];
  for x in GeneratorsOfGroup(P) do
    Add(gens, permP(ConjugatorAutomorphism(P, x)) * permF(Image(h, x)));
  od;
  for v in GeneratorsOfGroup(V) do Add(gens, permP(v)); od;
  Y := Group(gens, ());
  Qpts := [nP+1..nP+nF];
  VY := Stabilizer(Y, Qpts, OnTuples);
  if Size(Y) <> Size(F) * Size(V) then Error("|Y| mismatch"); fi;
  return rec(Y := Y, VY := VY, Q := F);
end;

# matrices of the shift-space action
VShiftData := function(P, N, V, p)
  local C, S, Phi, hU, Uq, pcU, lu, pcS, D, s, gensV, mats, b, MU, MS, MUi, i, j, k, Eij, img, M, H, I, big, t, g, m, fld;
  fld := GF(p);
  C := Intersection(N, Centre(P));
  Phi := FrattiniSubgroup(P);
  S := Intersection(Omega(C, p, 1), Phi);
  hU := NaturalHomomorphismByNormalSubgroup(P, Phi);
  Uq := Image(hU); pcU := Pcgs(Uq);
  lu := List(pcU, u -> PreImagesRepresentative(hU, u));
  D := Length(pcU);
  if Size(S) = 1 then return rec(m := 0, D := D, s := 0, g := 0, t := 0, r := VRank(C, p)); fi;
  pcS := Pcgs(S); s := Length(pcS);
  m := D * s;
  mats := [];
  for b in GeneratorsOfGroup(V) do
    MU := List(lu, x -> ExponentsOfPcElement(pcU, Image(hU, Image(b, x))) * One(fld));
    MS := List(pcS, x -> ExponentsOfPcElement(pcS, Image(b, x)) * One(fld));
    MUi := MU^-1;
    M := [];
    for i in [1..D] do for j in [1..s] do
      Eij := NullMat(D, s, fld); Eij[i][j] := One(fld);
      img := MUi * Eij * MS;
      Add(M, Concatenation(img));
    od; od;
    Add(mats, M);
  od;
  I := IdentityMat(m, fld);
  if Length(mats) = 0 then H := Group([I]); else H := Group(mats); fi;
  g := LogInt(Size(H), p);
  if Length(mats) = 0 then t := m;
  else
    big := List([1..m], r -> Concatenation(List(mats, M -> (M - I)[r])));
    t := Length(NullspaceMat(big));
  fi;
  return rec(m := m, D := D, s := s, g := g, t := t, r := VRank(C, p));
end;

VStats := rec(n := 0, noncentralp := 0, gpos := 0, eqm := 0, c1tight := 0, skipped := 0, nonp := 0);

VAnalyse := function(P, N, AP, p, maxY, label)
  local V, yb, Y, VY, Q, ZY, B, b, ZV, hB, M, Z2, iso, Ypc, Vpc, AY, W, central, w, y, dQ, sd, logW, rhs, J, SY, dY, c5, ok, Bp;
  V := VRelAut(P, N, AP);
  if not IsPGroup(V) then VStats.nonp := VStats.nonp + 1; return; fi;
  if Size(V) * Index(P, N) > maxY then VStats.skipped := VStats.skipped + 1; return; fi;
  yb := VBuildY(P, N, V); Y := yb.Y; VY := yb.VY; Q := yb.Q;
  ZY := Centre(Y); B := Intersection(VY, ZY);
  b := VRank(B, p);
  ZV := Centre(VY);
  hB := NaturalHomomorphismByNormalSubgroup(Y, B);
  M := Intersection(ZV, PreImage(hB, Centre(Image(hB))));
  hB := NaturalHomomorphismByNormalSubgroup(Y, ZY); Z2 := PreImage(hB, Centre(Image(hB)));
  iso := IsomorphismPcGroup(Y); Ypc := Image(iso); Vpc := Image(iso, VY);
  AY := AutomorphismGroup(Ypc);
  W := VRelAut(Ypc, Vpc, AY);
  VStats.n := VStats.n + 1;
  sd := VShiftData(P, N, V, p);
  dQ := VRank(Q, p);
  logW := Size(W);
  J := VHomCount(Q, B);
  # (c3) |W| >= |J| [V:M]  (no hypothesis)
  if Size(W) < J * Index(VY, M) then Error("c3 fails ", label); fi;
  # (c4) [V:M] >= p^(g+m-t)
  if Index(VY, M) < p^(sd.g + sd.m - sd.t) then Error("c4 fails ", label, sd); fi;
  # (c2) m <= t p^g, t <= b, t>=1 if m>0
  if sd.m > sd.t * p^sd.g or sd.t > b or (sd.m > 0 and sd.t = 0) then Error("c2 fails ", label, sd, " b=", b); fi;
  if sd.g > 0 then VStats.gpos := VStats.gpos + 1; fi;
  if sd.m > 0 and sd.m = sd.t * p^sd.g then VStats.eqm := VStats.eqm + 1; fi;
  # (c5) |W| >= |Hom(Y/Phi(Y), Omega1(B) cap Phi(Y))| [V : V cap Z2(Y)]
  Bp := Intersection(Omega(B, p, 1), FrattiniSubgroup(Y));
  dY := VRank(Y, p);
  if Size(W) < Size(Bp)^dY * Index(VY, Intersection(VY, Z2)) then Error("c5 fails ", label); fi;
  # centrality of W in X
  central := IsAbelian(W) and ForAll(GeneratorsOfGroup(W), w -> ForAll(GeneratorsOfGroup(Ypc), y -> Image(w, y) / y in Centre(Ypc)));
  if IsPGroup(W) and not central then
    VStats.noncentralp := VStats.noncentralp + 1;
    rhs := dQ * b + Maximum(1, sd.m - sd.t + sd.g);
    if LogInt(Size(W), p) < rhs then Error("(2) fails ", label, sd, " b=", b, " logW=", LogInt(Size(W), p)); fi;
    if LogInt(Size(W), p) = rhs then VStats.c1tight := VStats.c1tight + 1; fi;
  fi;
end;

VFamily := function(n, ids, qord, p, maxY, tlimit)
  local i, P, AP, N, t0, lst;
  t0 := Runtime();
  for i in ids do
    P := SmallGroup(n, i);
    lst := Filtered(NormalSubgroups(P), N -> Index(P, N) = qord and not IsAbelian(P / N));
    if Length(lst) = 0 then continue; fi;
    AP := AutomorphismGroup(P);
    for N in lst do
      VAnalyse(P, N, AP, p, maxY, [n, i]);
    od;
    if Runtime() - t0 > tlimit then Print("time limit reached after id ", i, "\n"); break; fi;
  od;
  Print("family ", [n, qord], " last id ", i, " stats ", VStats, " time ", Runtime() - t0, "\n");
end;
