# L4b YES attempt in leaf_O6_plane_s1_strict: amalgam P = (Y x| Y)/Delta with Y = E x| Q,
# E abelian self-centralizing (|Y:E| = 4), so that E_M := image of E in M plays C = K_M (CD-image onto M/D)
# and E_N plays B = K_N (|BD/D| = 2).  M ~ N is automatic (amalgam Lemma 1).
ROOT := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";
Read(Concatenation(ROOT, "evolve/evaluate.g"));;
LoadPackage("autpgrp");;
Read(Concatenation(ROOT, "aletheia/r2_yes/amalgam.g"));;
OUTD := Concatenation(ROOT, "lean/L4b/yes_leaf_O6_plane_s1_strict/");

# Q pc group; blocks: list of [k, H]: permutation module (Z/2^k)[H\Q]; tw: list of [qgen index, element of E
# as exponent vector] giving q_i^{|q_i|} = e (nonsplit power), applied via an fp rebuild.
LYBuild := function(Q, gensQ, blocks)
  local ords, acts, i, b, cos, perm, n, j, E, gE, autos, hom, S, iso, Y;
  ords := []; acts := List(gensQ, g -> []); n := 0;
  for b in blocks do
    cos := RightCosets(Q, b[2]);
    for j in [1..Length(cos)] do Add(ords, 2^b[1]); od;
    for i in [1..Length(gensQ)] do
      perm := List(cos, c -> Position(cos, c * gensQ[i]));
      Append(acts[i], perm + n);
    od;
    n := n + Length(cos);
  od;
  E := AbelianGroup(IsPcGroup, ords);
  gE := GeneratorsOfGroup(E);
  autos := List(acts, p -> GroupHomomorphismByImages(E, E, gE, List([1..n], j -> gE[p[j]])));
  hom := GroupHomomorphismByImages(Q, Group(autos), gensQ, autos);
  S := SemidirectProduct(Q, hom, E);
  iso := IsomorphismPcGroup(S);
  Y := Image(iso);
  return rec(Y := Y, E := Image(iso, Image(Embedding(S, 2))),
             q := List(gensQ, g -> Image(iso, Image(Embedding(S, 1), g))),
             e := List(gE, g -> Image(iso, Image(Embedding(S, 2), g))));
end;

LYShape := function(r)
  local P, M, N, D, R, U, W, S, Gs, lg;
  lg := x -> Log(x, 2);
  P := r.P; M := r.M; N := r.N; D := r.D; Gs := r.G;
  R := Omega(Centre(P), 2, 1); U := Omega(Centre(M), 2, 1); W := Omega(Centre(N), 2, 1);
  S := Omega(Centre(D), 2, 1);
  return rec(R := Size(R), U := Size(U), W := Size(W), WinD := IsSubset(D, W), S := Size(S),
     r := lg(Size(W) / Size(R)), d := List(Gs, G -> lg(Size(W) / Size(Intersection(W, Centre(G))))),
     s := lg(Size(S) / Size(U)), dP := RankPGroup(P), Pp := Size(DerivedSubgroup(P)),
     Mp := Size(DerivedSubgroup(M)), Np := Size(DerivedSubgroup(N)),
     CDimg := Index(M, Intersection(M, D)), cls := NilpotencyClassOfGroup(P));
end;

LYBest := [];
LYSearch := function(tag, Y, E, maxTheta, maxPhi, maxBuild)
  local A, Las, Lbs, Da, Db, stA, stB, y0, gensS, sg, hom, T, AutDa, AutDb, resT, C, Celts, Ra, Rb, th0,
        H1, nice, dcs, g, theta, ms, m1, m2, tau, pre, S1, S2, tg, b1, b2, r, invs, nth, nphi, k, conjY,
        built, mt, sc, stats, EM, EN;
  stats := rec(pairs := 0, iso := 0, built := 0, thmB := 0, best := 0);
  A := AutomorphismGroup(Y);
  conjY := x -> ConjugatorAutomorphismNC(Y, x);
  Las := Filtered(AmC4Kernels(Y), Da -> Index(Y, ClosureGroup(Da, E)) = 2);
  Lbs := Filtered(AmV4Kernels(Y), Db -> ClosureGroup(Db, E) = Y);
  Print("# ", tag, " |Y|=", Size(Y), " d(Y)=", RankPGroup(Y), " |Y'|=", Size(DerivedSubgroup(Y)),
        " class=", NilpotencyClassOfGroup(Y), " #Da=", Length(Las), " #Db=", Length(Lbs), "\n");
  built := 0;
  for Da in Las do for Db in Lbs do
    if built >= maxBuild then break; fi;
    stats.pairs := stats.pairs + 1;
    if AbelianInvariants(Da) <> AbelianInvariants(Db) or Size(DerivedSubgroup(Da)) <> Size(DerivedSubgroup(Db))
       or Size(Centre(Da)) <> Size(Centre(Db)) then continue; fi;
    th0 := IsomorphismGroups(Db, Da);
    if th0 = fail then continue; fi;
    stats.iso := stats.iso + 1;
    stA := Stabilizer(A, Da, function(H, a) return Image(a, H); end);
    stB := Stabilizer(A, Db, function(H, a) return Image(a, H); end);
    y0 := First(GeneratorsOfGroup(Y), g -> not g^2 in Da);
    gensS := GeneratorsOfGroup(stA);
    sg := List(gensS, b -> Image(b, y0) * y0^-1 in Da);
    if ForAll(sg, x -> x) then T := stA;
    else
      hom := GroupHomomorphismByImagesNC(stA, Group((1,2)), gensS, List(sg, function(s) if s then return (); else return (1,2); fi; end));
      T := Kernel(hom);
    fi;
    AutDa := AutomorphismGroup(Da); AutDb := AutomorphismGroup(Db);
    resT := GroupHomomorphismByImagesNC(T, AutDa, GeneratorsOfGroup(T), List(GeneratorsOfGroup(T), b -> AmRestrict(b, Da)));
    C := Kernel(resT);
    if Size(C) > 4096 then Print("#  |C| too big\n"); continue; fi;
    Celts := Elements(C);
    Ra := Group(Concatenation([IdentityMapping(Da)], List(GeneratorsOfGroup(stA), b -> AmRestrict(b, Da))));
    Rb := Group(Concatenation([IdentityMapping(Db)], List(GeneratorsOfGroup(stB), b -> AmRestrict(b, Db))));
    H1 := Group(Concatenation([IdentityMapping(Db)], List(GeneratorsOfGroup(Ra), r -> th0 * r * InverseGeneralMapping(th0))));
    nice := IsomorphismPermGroup(AutDb);
    dcs := DoubleCosetRepsAndSizes(Image(nice), Image(nice, Rb), Image(nice, H1));
    Print("#  pair ", stats.pairs, " thetas=", Length(dcs), " |C|=", Size(C), "\n");
    ms := Filtered(GeneratorsOfGroup(Y), g -> not g in Db);
    m1 := ms[1]; m2 := First(ms, g -> not g in ClosureGroup(Db, m1));
    nth := 0;
    for g in dcs do
      nth := nth + 1; if nth > maxTheta or built >= maxBuild then break; fi;
      theta := PreImagesRepresentative(nice, g[1]) * th0;
      pre := [];
      for k in [m1, m2] do
        tau := InverseGeneralMapping(theta) * ConjugatorAutomorphismNC(Db, k) * theta;
        tau := GroupHomomorphismByImagesNC(Da, Da, GeneratorsOfGroup(Da), List(GeneratorsOfGroup(Da), x -> Image(tau, x)));
        Add(pre, PreImagesRepresentative(resT, tau));
      od;
      if fail in pre then continue; fi;
      tg := conjY(Image(theta, m1^2));
      S1 := Filtered(List(Celts, c -> pre[1] * c), b -> b^2 = tg);
      tg := conjY(Image(theta, m2^2));
      S2 := Filtered(List(Celts, c -> pre[2] * c), b -> b^2 = tg);
      tg := conjY(Image(theta, Comm(m1, m2)));
      nphi := 0;
      for b1 in S1 do for b2 in S2 do
        if nphi >= maxPhi or built >= maxBuild then break; fi;
        if Comm(b1, b2) <> tg then continue; fi;
        nphi := nphi + 1;
        r := AmBuild(Y, A, Db, theta, m1, m2, b1, b2);
        if r = fail then continue; fi;
        built := built + 1; stats.built := stats.built + 1;
        if Size(DerivedSubgroup(r.P)) = Size(DerivedSubgroup(Y)) then stats.thmB := stats.thmB + 1; continue; fi;
        invs := List(r.G, EvInv);
        mt := (EvMatch(invs[1], invs[2]) + EvMatch(invs[1], invs[3]) + EvMatch(invs[2], invs[3])) / 3;
        sc := Float(10 + 45 + 45 * mt);
        Print("#   build ", built, " proxy=", sc, " Ginv-diff=",
              List([[1,2],[1,3],[2,3]], w -> Filtered([1..14], i -> invs[w[1]][i] <> invs[w[2]][i])), "\n");
        if sc > stats.best then stats.best := sc; fi;
        Add(LYBest, rec(tag := tag, sc := sc, r := r));
      od; od;
    od;
  od; od;
  Print("# ", tag, " stats ", stats, "\n");
  return stats;
end;

LYSave := function(rr, fname, note)
  local f, P;
  P := rr.r.P;
  f := Concatenation(OUTD, fname);
  PrintTo(f, "# ", note, "\n");
  AppendTo(f, "# proxy score ", rr.sc, " shape ", LYShape(rr.r), "\n");
  AppendTo(f, "Candidate := function() return PcGroupCode(", CodePcGroup(P), ", ", Size(P), "); end;\n");
end;
