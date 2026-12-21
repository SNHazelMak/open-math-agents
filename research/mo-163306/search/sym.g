# sigma-symmetric 2-generator family for mo-163306.
# F = <a,b>, sigma: a -> b, b -> (ab)^-1 has order 3 and acts irreducibly on F/F'F^2.
# For a sigma-closed relator set R, every 2-quotient P of F/<<R>> inherits sigma, so the three maximal subgroups
# of P (= the three groups strictly between N = Phi(P) and P) are pairwise isomorphic. A witness then needs only
# M ~= Phi(P) for some M with P/M = C4 (needs P^ab = C_{2^a} x C_{2^a}, a >= 2).

LoadPackage("smallgrp");
SymF := FreeGroup("a", "b");
SymA := SymF.1; SymB := SymF.2;
SymSigma := GroupHomomorphismByImages(SymF, SymF, [SymA, SymB], [SymB, (SymA * SymB)^-1]);

SymClose := function(rels)
  return Concatenation(rels, List(rels, r -> Image(SymSigma, r)), List(rels, r -> Image(SymSigma, Image(SymSigma, r))));
end;

# Largest 2-quotient of class <= c of F/<<sigma-closure(rels)>> as a pc group.
SymGroup := function(rels, c)
  local G, epi;
  G := SymF / SymClose(rels);
  epi := EpimorphismPGroup(G, 2, c);
  return Image(epi);
end;

# Isomorphism invariants of a p-group (cheap to moderate).
SymInv := function(G)
  local Z, L, D;
  Z := Centre(G);
  L := LowerCentralSeries(G);
  D := DerivedSeries(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z), List(L, Size), List(D, Size),
          Exponent(G), RankPGroup(G), AbelianInvariants(DerivedSubgroup(G)),
          Size(FrattiniSubgroup(G)), AbelianInvariants(FrattiniSubgroup(G)),
          List(UpperCentralSeries(G), Size), Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)),
          AbelianInvariants(Centralizer(G, DerivedSubgroup(G)))];
end;

SymKernelsToC4 := function(P)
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

# Returns [score in [0,1], iso flag (true/false/fail if not tested)].
SymScore := function(P)
  local ab, N, invN, Ms, best, M, invM, s, iso;
  ab := AbelianInvariants(P);
  if Length(ab) <> 2 or not ForAny(ab, x -> x mod 4 = 0) then return [-1, fail]; fi;
  N := FrattiniSubgroup(P);
  invN := SymInv(N);
  Ms := SymKernelsToC4(P);
  best := 0; iso := fail;
  for M in Ms do
    invM := SymInv(M);
    s := Number([1..Length(invN)], i -> invN[i] = invM[i]) / Length(invN);
    if s > best then best := s; fi;
    if s = 1 then
      if Size(M) <= 256 then iso := IdGroup(M) = IdGroup(N);
      else iso := IsomorphismGroups(M, N) <> fail; fi;
      if iso then return [1, true]; fi;
    fi;
  od;
  return [best, iso];
end;

# Random sigma-closed relator search. Words: random products of a^+-1, b^+-1 of length in [2..maxlen],
# plus base exponent relators a^(2^e). Results are appended to outfile.
SymRandom := function(trials, e, c, maxlen, nrels, maxsize, outfile, seed)
  local rs, tr, rels, w, len, k, P, sc, gens;
  rs := RandomSource(IsMersenneTwister, seed);
  gens := [SymA, SymA^-1, SymB, SymB^-1];
  for tr in [1..trials] do
    rels := [SymA^(2^e)];
    for k in [1..Random(rs, 1, nrels)] do
      len := Random(rs, 2, maxlen);
      w := Product(List([1..len], i -> gens[Random(rs, 1, 4)]));
      Add(rels, w);
    od;
    P := SymGroup(rels, c);
    if Size(P) >= 16 and Size(P) <= maxsize then
      sc := SymScore(P);
      if sc[1] >= 0 then
        AppendTo(outfile, "SYM ", Size(P), " ", sc[1], " ", sc[2], " ", rels, " c=", c, "\n");
        if sc[2] = true then AppendTo(outfile, "HIT ", rels, " c=", c, "\n"); fi;
      fi;
    fi;
  od;
end;
