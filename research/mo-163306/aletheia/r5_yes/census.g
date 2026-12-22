# Round 5 YES census of the symmetric split family S = U x| H, P = Sylow-2(S), tau = conjugation by c (order 3).
# For every tau-invariant N <| P with P/N = C2^2 and tau acting with order 3 there, G1,G2,G3 are cycled.
# For each C4-kernel M with MN = P we record the FIRST invariant (in a fixed order) separating M from N.
LoadPackage("smallgrp");

R5KernelsC4 := function(P)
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

R5NAMES := ["|X'|", "X^ab", "X'^ab", "exp", "Z^ab", "class", "c1", "c2", "classprofile"];

# lazily computed invariant vector
R5Inv := function(G, i)
  local cl;
  if i = 1 then return Size(DerivedSubgroup(G));
  elif i = 2 then return AbelianInvariants(G);
  elif i = 3 then
    if IsAbelian(DerivedSubgroup(G)) then return AbelianInvariants(DerivedSubgroup(G)); fi;
    return ["nonab", Size(DerivedSubgroup(G)), AbelianInvariants(DerivedSubgroup(G))];
  elif i = 4 then return Exponent(G);
  elif i = 5 then return AbelianInvariants(Centre(G));
  elif i = 6 then return NilpotencyClassOfGroup(G);
  elif i = 7 then return Sum(Filtered(ConjugacyClasses(G), c -> Representative(c)^2 = One(G)), Size);
  elif i = 8 then return Sum(Filtered(ConjugacyClasses(G), c -> Representative(c)^4 = One(G)), Size);
  elif i = 9 then return Collected(List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]));
  fi;
end;

R5 := rec(P := 0, N := 0, NB := 0, M := 0, Mmov := 0, sep := List([1..10], i -> 0), sepmov := List([1..10], i -> 0),
          hits := []);

R5Test := function(S, label)
  local P, c, maxs, Ns, X, Y, N, Ms, M, invN, sep, mv, i, a, b, iso, sizePd;
  P := SylowSubgroup(S, 2);
  if Index(S, P) <> 3 or not IsNormal(S, P) then return; fi;
  c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), x -> Order(x) = 3);
  if c = fail then return; fi;
  if RankPGroup(P) < 3 then return; fi;
  R5.P := R5.P + 1;
  sizePd := Size(DerivedSubgroup(P));
  maxs := MaximalSubgroupClassReps(P);
  Ns := [];
  for X in maxs do
    Y := X^c;
    if Y <> X then
      N := Intersection(X, Y);
      if IsSubset(X^(c^2), N) and not ForAny(Ns, n -> n = N) then Add(Ns, N); fi;
    fi;
  od;
  Ms := fail;
  for N in Ns do
    R5.N := R5.N + 1;
    if IsAbelian(N) or Size(DerivedSubgroup(N)) >= sizePd or Size(DerivedSubgroup(N)) < 4 then
      R5.NB := R5.NB + 1; continue; fi;
    if Ms = fail then Ms := R5KernelsC4(P); fi;
    invN := [];
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      R5.M := R5.M + 1;
      mv := M^c <> M;
      if mv then R5.Mmov := R5.Mmov + 1; fi;
      sep := 10;
      for i in [1..9] do
        if not IsBound(invN[i]) then invN[i] := R5Inv(N, i); fi;
        a := R5Inv(M, i);
        if a <> invN[i] then sep := i; break; fi;
      od;
      R5.sep[sep] := R5.sep[sep] + 1;
      if mv then R5.sepmov[sep] := R5.sepmov[sep] + 1; fi;
      if sep >= 4 then
        Print("NEAR ", label, " moved=", mv, " |P|=", Size(P), " |P'|=", sizePd, " cl(P)=", NilpotencyClassOfGroup(P),
              " sep=", sep, ":", R5NAMES[Minimum(sep, 9)], " M'=", invN[3], " M=", R5Inv(M, Minimum(sep, 9)),
              " N=", invN[Minimum(sep, 9)], "\n");
      fi;
      if sep = 10 then
        if Size(M) <= 256 then iso := IdGroup(M) = IdGroup(N);
        else iso := IsomorphismGroups(M, N) <> fail; fi;
        Print("KEYMATCH ", label, " moved=", mv, " iso=", iso, "\n");
        if iso then Add(R5.hits, [label, P, N, M]); Print("HIT ", label, "\n"); fi;
      fi;
    od;
  od;
end;

R5Stats := function() return [R5.P, R5.N, R5.NB, R5.M, R5.Mmov, R5.sep, R5.sepmov, Length(R5.hits)]; end;

R5Family := function(H, hname, u, ids, maxAut, secPerU, deadline)
  local i, U, A, homs, hom, S, t0, cnt;
  for i in ids do
    if Runtime() > deadline then Print("DEADLINE\n"); return; fi;
    U := SmallGroup(u, i);
    A := AutomorphismGroup(U);
    if Size(A) mod 3 <> 0 or Size(A) > maxAut then continue; fi;
    homs := AllHomomorphismClasses(H, A);
    t0 := Runtime();
    cnt := 0;
    for hom in homs do
      if Runtime() - t0 > secPerU * 1000 or Runtime() > deadline then Print("CAP ", hname, " U=", [u, i], "\n"); break; fi;
      S := Image(IsomorphismPcGroup(SemidirectProduct(H, hom, U)));
      R5Test(S, [hname, u, i, cnt]);
      cnt := cnt + 1;
    od;
    Print("DONE ", hname, " U=", [u, i], " homs=", Length(homs), " tested=", cnt, " |A|=", Size(A),
          " stats=", R5Stats(), "\n");
  od;
end;

