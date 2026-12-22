# Amalgam parametrisation of Case 2 (r2_yes, Lemma 2 of draft_1.md).
# Every Case-2 configuration is P = (N x| M)/Delta with N = M = Y abstractly, Da <| N (N/Da = C4),
# Db <| M (M/Db = C2^2), theta: Db -> Da an isomorphism and phi: M -> Aut(N) with
#   phi(d) = conj(theta(d)) (d in Db),  phi(m)|Da = theta o conj(m) o theta^-1,  phi(m) = id on N/Da.
# This file enumerates such data for a given Y and tests G1 ~ G2 ~ G3.
LoadPackage("autpgrp");; LoadPackage("smallgrp");;
AmRecordIds := false;

AmC4Kernels := function(Y)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(Y, DerivedSubgroup(Y));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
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

AmV4Kernels := function(Y)
  local phi, V;
  phi := NaturalHomomorphismByNormalSubgroup(Y, FrattiniSubgroup(Y));
  V := Image(phi);
  return List(Filtered(AllSubgroups(V), H -> Index(V, H) = 4), H -> PreImage(phi, H));
end;

AmOrbitReps := function(A, L)
  local orbs;
  orbs := OrbitsDomain(A, L, function(H, a) return Image(a, H); end);
  return List(orbs, o -> o[1]);
end;

AmRestrict := function(b, H)
  return GroupHomomorphismByImagesNC(H, H, GeneratorsOfGroup(H), List(GeneratorsOfGroup(H), x -> Image(b, x)));
end;

# Build P from the data; returns record or fail.
AmBuild := function(Y, A, Db, theta, m1, m2, b1, b2)
  local gensM, imgs, phi, S, e1, e2, Delta, q, P, NP, MP, Gs;
  gensM := Concatenation(GeneratorsOfGroup(Db), [m1, m2]);
  imgs := Concatenation(List(GeneratorsOfGroup(Db), d -> ConjugatorAutomorphismNC(Y, Image(theta, d))), [b1, b2]);
  phi := GroupHomomorphismByImages(Y, A, gensM, imgs);
  if phi = fail then return fail; fi;
  S := SemidirectProduct(Y, phi, Y);
  e1 := Embedding(S, 1); e2 := Embedding(S, 2);
  Delta := NormalClosure(S, Subgroup(S, List(GeneratorsOfGroup(Db), d -> Image(e1, d) * Image(e2, Image(theta, d))^-1)));
  if Size(Delta) <> Size(Db) then return fail; fi;
  q := NaturalHomomorphismByNormalSubgroup(S, Delta);
  P := Image(q);
  NP := Image(q, Image(e2)); MP := Image(q, Image(e1));
  Gs := List([m1, m2, m1 * m2], m -> ClosureGroup(NP, Image(q, Image(e1, m))));
  return rec(P := P, N := NP, M := MP, G := Gs, D := Intersection(NP, MP));
end;

AmInvG := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)), Exponent(G),
          Collected(List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]))];
end;

AmT0 := 0;; AmTmax := 10^18;;
# Main search for one Y. maxTheta / maxPhi cap the enumeration.
AmSearchY := function(Y, maxTheta, maxPhi)
  local A, Las, Lbs, Da, Db, act, stA, stB, y0, gensS, sg, hom, T, AutDa, AutDb, resT, C, Celts, Ra, Rb, th0,
        H1, nice, dcs, g, theta, ms, m1, m2, tau, pre, S1, S2, tg, b1, b2, r, invs, ids, stats, nth, nphi,
        isw, k, conjY, out, capped;
  out := [];
  stats := rec(pairs := 0, thetas := 0, thetaTotal := 0, phis := 0, built := 0, thmB := 0, centralD := 0, rank2 := 0, invEq := 0, witness := 0, capped := false, bigC := 0, timeout := false, sep := [0,0,0,0,0], c1 := []);
  if IsAbelian(Y) then return stats; fi;
  A := AutomorphismGroup(Y);
  act := function(H, a) return Image(a, H); end;
  Las := AmOrbitReps(A, AmC4Kernels(Y));
  Lbs := AmOrbitReps(A, AmV4Kernels(Y));
  conjY := x -> ConjugatorAutomorphismNC(Y, x);
  for Da in Las do for Db in Lbs do
    if NanosecondsSinceEpoch() - AmT0 > AmTmax then stats.timeout := true; stats.capped := true; break; fi;
    if IdGroup(Da) <> IdGroup(Db) then continue; fi;
    stats.pairs := stats.pairs + 1;
    stA := Stabilizer(A, Da, act); stB := Stabilizer(A, Db, act);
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
    if Size(C) > 4096 then stats.bigC := stats.bigC + 1; Print("#  |C| too big: ", Size(C), "\n"); continue; fi;
    Celts := Elements(C);
    Ra := Group(Concatenation([IdentityMapping(Da)], List(GeneratorsOfGroup(stA), b -> AmRestrict(b, Da))));
    Rb := Group(Concatenation([IdentityMapping(Db)], List(GeneratorsOfGroup(stB), b -> AmRestrict(b, Db))));
    th0 := IsomorphismGroups(Db, Da);
    H1 := Group(Concatenation([IdentityMapping(Db)], List(GeneratorsOfGroup(Ra), r -> th0 * r * InverseGeneralMapping(th0))));
    nice := IsomorphismPermGroup(AutDb);
    dcs := DoubleCosetRepsAndSizes(Image(nice), Image(nice, Rb), Image(nice, H1));
    stats.thetaTotal := stats.thetaTotal + Length(dcs);
    if Length(dcs) > maxTheta then stats.capped := true; fi;
    nth := 0;
    ms := Filtered(GeneratorsOfGroup(Y), g -> not g in Db);
    m1 := ms[1]; m2 := First(ms, g -> not g in ClosureGroup(Db, m1));
    for g in dcs do
      nth := nth + 1; if nth > maxTheta then break; fi;
      stats.thetas := stats.thetas + 1;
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
        if nphi >= maxPhi then stats.capped := true; break; fi;
        if NanosecondsSinceEpoch() - AmT0 > AmTmax then stats.timeout := true; stats.capped := true; break; fi;
        if Comm(b1, b2) <> tg then continue; fi;
        nphi := nphi + 1; stats.phis := stats.phis + 1;
        r := AmBuild(Y, A, Db, theta, m1, m2, b1, b2);
        if r = fail then Print("#  build fail\n"); continue; fi;
        stats.built := stats.built + 1;
        if not IsBound(AmFirst) then AmFirst := r; fi;
        if AmRecordIds and Size(r.P) <= 256 then
          if not IsBound(stats.ids) then stats.ids := []; fi;
          Add(stats.ids, [IdGroup(r.P), List(r.G, IdGroup)]);
        fi;
        if Size(DerivedSubgroup(r.P)) = Size(DerivedSubgroup(Y)) then stats.thmB := stats.thmB + 1; continue; fi;
        if IsSubset(Centre(r.P), r.D) then stats.centralD := stats.centralD + 1; continue; fi;
        if RankPGroup(r.P) < 3 then stats.rank2 := stats.rank2 + 1; continue; fi;
        invs := List(r.G, AmInvG);
        Add(stats.c1, List(r.G, G -> Number(G, x -> x^2 = One(G))));
        for k in [1..5] do if not (invs[1][k] = invs[2][k] and invs[1][k] = invs[3][k]) then stats.sep[k] := stats.sep[k] + 1; break; fi; od;
        if invs[1] = invs[2] and invs[1] = invs[3] then
          stats.invEq := stats.invEq + 1;
          if Size(r.G[1]) <= 256 then
            ids := List(r.G, IdGroup);
            isw := ids[1] = ids[2] and ids[1] = ids[3];
          else
            isw := fail;
          fi;
          Print("#  INVEQ Y=", IdGroup(Y), " |P|=", Size(r.P), " ids=", isw, "\n");
          if isw <> false then
            if isw = true then stats.witness := stats.witness + 1; Print("WITNESS ", IdGroup(Y), "\n"); fi;
            Add(out, r);
          fi;
        fi;
      od; od;
    od;
  od; od;
  stats.out := out;
  return stats;
end;


