# Probe: structure of known near-misses and small exotic-kernel groups.
# Prints a compact report. Not an evaluator candidate.

LoadPackage("smallgrp");;

Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(Centre(G)), Size(DerivedSubgroup(G)),
          NilpotencyClassOfGroup(G), Exponent(G), RankPGroup(G),
          Size(Omega(G, 2, 1)), AbelianInvariants(DerivedSubgroup(G))];
end;

Print("=== SG(128,696) ===\n");
P := SmallGroup(128, 696);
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
# C4 kernels
hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
A := Image(hab);
gens := IndependentGeneratorsOfAbelianGroup(A);
ords := List(gens, Order);
C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
Ms := []; seen := [];
for t in tuples do
  if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
    Add(seen, List(t, x -> (4 - x) mod 4));
    hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
    Add(Ms, PreImage(hab, Kernel(hom)));
  fi;
od;
Print("P ", Cheap(P), "\n");
nfound := 0;
for i1 in [1..Length(funcs)] do
  for i2 in [i1+1..Length(funcs)] do
    i3 := Position(funcs, funcs[i1] + funcs[i2]);
    if i3 = fail or i3 <= i2 then continue; fi;
    N := Intersection(maxsub[i1], maxsub[i2]);
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      nfound := nfound + 1;
      if nfound > 2 then continue; fi;
      D := Intersection(M, N);
      Gs := [maxsub[i1], maxsub[i2], maxsub[i3]];
      Print("PAIR |D|=", Size(D), " Dabel=", IsAbelian(D), "\n");
      Print("  M ", Cheap(M), " id ", IdGroup(M), "\n");
      Print("  N ", Cheap(N), "\n");
      Print("  G ", List(Gs, Cheap), "\n");
      Print("  Z ", List([P, M, N, D], X -> Size(Centre(X))), " ZG ", List(Gs, X -> Size(Centre(X))), "\n");
      # transport: is there iso f with D f(D) = N?
      iso := IsomorphismGroups(M, N);
      if iso = fail then Print("  noiso\n"); continue; fi;
      # D as subgroup of M, image in N
      # enumerate Aut images of D under Aut(M) composed with iso is too big.
      # Check whether some Aut(N)-image of iso(D) generates N with D and has the right index.
      E0 := Image(iso, D);
      Print("  f(D) index in N ", Index(N, E0), " quot ", AbelianInvariants(N/E0),
            " joinD ", Size(ClosureGroup(D, E0)) = Size(N), "\n");
    od;
  od;
od;
Print("npairs ", nfound, "\n");

Print("=== order 64 exotic kernels ===\n");
nhit := 0;
for id in [1..NrSmallGroups(64)] do
  Y := SmallGroup(64, id);
  if IsAbelian(Y) then continue; fi;
  if NilpotencyClassOfGroup(Y) < 2 then continue; fi;
  norms := NormalSubgroups(Y);
  idx4 := Filtered(norms, H -> Index(Y, H) = 4);
  c4s := Filtered(idx4, H -> AbelianInvariants(Y/H) = [4]);
  v4s := Filtered(idx4, H -> AbelianInvariants(Y/H) = [2, 2]);
  if c4s = [] or v4s = [] then continue; fi;
  # isomorphism via IdGroup
  idc := Set(List(c4s, IdGroup));
  idv := Set(List(v4s, IdGroup));
  common := Intersection(idc, idv);
  if common = [] then continue; fi;
  nhit := nhit + 1;
  if nhit <= 8 then
    Print(id, " class ", NilpotencyClassOfGroup(Y), " d ", RankPGroup(Y),
          " |Y'| ", Size(DerivedSubgroup(Y)), " ab ", AbelianInvariants(Y),
          " common ", common, " nc4 ", Length(c4s), " nv4 ", Length(v4s), "\n");
  fi;
od;
Print("hits64 ", nhit, "\n");
QUIT;
