# Symmetric family: S = U x| H, H of order 3*2^a with normal Sylow-2 Q, P = Sylow-2 of S = U x| Q, |P| = 1024.
# sigma = conjugation by an element c of order 3.  For every sigma-invariant N <| P with P/N = C2^2 on which
# sigma acts nontrivially, G1,G2,G3 are cycled by sigma (so pairwise isomorphic).  Test every C4-kernel M with
# MN = P for M ~= N (IdGroup, |M| = 256).  A hit is a witness.
LoadPackage("smallgrp");

KernelsC4 := function(P)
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

CheapKey := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)), Exponent(G),
          Collected(List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]))];
end;

STATS := rec(P := 0, N := 0, NB := 0, M := 0, Mmov := 0, d := 0, ab := 0, abmov := 0, sep := [0,0,0], key := 0, hits := []);

TestSym := function(S, label)
  local P, c, maxs, Ns, X, Y, N, Ms, M, kN, kM, sep, mv, idN, sizePd, Pd;
  P := SylowSubgroup(S, 2);
  if Index(S, P) <> 3 or not IsNormal(S, P) then return; fi;
  c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), x -> Order(x) = 3);
  if c = fail then return; fi;
  STATS.P := STATS.P + 1;
  Pd := DerivedSubgroup(P); sizePd := Size(Pd);
  if RankPGroup(P) < 3 then return; fi;
  maxs := MaximalSubgroupClassReps(P);
  Ns := [];
  for X in maxs do
    Y := X^c;
    if Y <> X then
      N := Intersection(X, Y);
      if IsSubset(X^(c^2), N) and not ForAny(Ns, n -> n = N) then Add(Ns, N); fi;
    fi;
  od;
  if Ns = [] then return; fi;
  Ms := fail;
  for N in Ns do
    STATS.N := STATS.N + 1;
    if IsAbelian(N) or Size(DerivedSubgroup(N)) >= sizePd then STATS.NB := STATS.NB + 1; continue; fi;
    if Ms = fail then Ms := KernelsC4(P); fi;
    kN := fail; idN := fail;
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      STATS.M := STATS.M + 1;
      mv := M^c <> M;
      if mv then STATS.Mmov := STATS.Mmov + 1; fi;
      if Size(DerivedSubgroup(M)) <> Size(DerivedSubgroup(N)) then continue; fi;
      STATS.d := STATS.d + 1;
      if AbelianInvariants(M) <> AbelianInvariants(N) then continue; fi;
      STATS.ab := STATS.ab + 1;
      if mv then STATS.abmov := STATS.abmov + 1; fi;
      if kN = fail then kN := CheapKey(N); fi;
      kM := CheapKey(M);
      sep := First([3,4,5], i -> kM[i] <> kN[i]);
      if sep <> fail then
        STATS.sep[sep-2] := STATS.sep[sep-2] + 1;
        Print("NEAR ", label, " moved=", mv, " |P'|=", sizePd, " cl(P)=", NilpotencyClassOfGroup(P),
              " d=", kM[2], " ab=", kM[1], " Z=", [kM[3], kN[3]], " exp=", [kM[4], kN[4]], " sep=", sep,
              " MeqN'=", DerivedSubgroup(M) = DerivedSubgroup(N), "\n");
        continue;
      fi;
      STATS.key := STATS.key + 1;
      Print("KEYMATCH ", label, " moved=", mv, "\n");
      if idN = fail then idN := IdGroup(N); fi;
      if IdGroup(M) = idN then
        Print("HIT ", label, " IdN=", idN, "\n");
        Add(STATS.hits, [label, P, N, M]);
      fi;
    od;
  od;
end;

# H = pc group of order 3*|Q|; U = SmallGroup(u, i); loops over hom classes H -> Aut(U)
RunFamily := function(H, hname, u, ids, maxAut, secPerU)
  local i, U, A, homs, hom, S, t0, cnt, k;
  for i in ids do
    U := SmallGroup(u, i);
    t0 := Runtime();
    A := AutomorphismGroup(U);
    if Size(A) mod 3 <> 0 or Size(A) > maxAut then continue; fi;
    homs := AllHomomorphismClasses(H, A);
    if IsBound(CAPAFTERHOMS) then t0 := Runtime(); fi;
    cnt := 0;
    for hom in homs do
      if Runtime() - t0 > secPerU * 1000 then Print("CAP ", hname, " U=", [u, i], "\n"); break; fi;
      S := SemidirectProduct(H, hom, U);
      S := Image(IsomorphismPcGroup(S));
      TestSym(S, [hname, u, i, cnt]);
      cnt := cnt + 1;
    od;
    Print("DONE ", hname, " U=", [u, i], " homs=", Length(homs), " tested=", cnt, " |A|=", Size(A),
          " t=", Runtime() - t0, " stats=", [STATS.P, STATS.N, STATS.NB, STATS.M, STATS.Mmov, STATS.d, STATS.ab, STATS.abmov, STATS.sep, STATS.key], "\n");
  od;
end;

