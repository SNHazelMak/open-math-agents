# Pilot: does any group of order 128 or 256 have M ~= N with the three
# overgroups of a C2^2-kernel isomorphic? IdGroup makes this exact and fast.
LoadPackage("smallgrp");;
SizeScreen([4000, 24]);;

Pilot := function(ord)
  local n, i, P, ab, hab, A, gens, ords, C4, c, tuples, t, seen, hom, Ms, phi, V, pc, d,
        funcs, maxsub, f, kerbasis, K, i1, i2, i3, N, Gs, idN, idM, idG, hits, j;
  n := NumberSmallGroups(ord);
  hits := 0;
  C4 := CyclicGroup(IsPcGroup, 4);
  c := MinimalGeneratingSet(C4)[1];
  for i in [1..n] do
    P := SmallGroup(ord, i);
    ab := AbelianInvariants(P);
    if Length(ab) < 2 or not ForAny(ab, x -> x mod 4 = 0) then continue; fi;
    if IsAbelian(P) then continue; fi;
    hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
    A := Image(hab);
    gens := IndependentGeneratorsOfAbelianGroup(A);
    ords := List(gens, Order);
    tuples := Cartesian(List(ords, function(o)
      if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
    Ms := []; seen := [];
    for t in tuples do
      if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
        Add(seen, List(t, x -> (4 - x) mod 4));
        hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
        Add(Ms, PreImage(hab, Kernel(hom)));
      fi;
    od;
    phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
    V := Image(phi); pc := Pcgs(V); d := Length(pc);
    if d > 5 or d < 2 then continue; fi;
    funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
    maxsub := [];
    for f in funcs do
      kerbasis := NullspaceMat(TransposedMat([f]));
      K := Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
      Add(maxsub, PreImage(phi, K));
    od;
    for i1 in [1..Length(funcs)] do
      for i2 in [i1 + 1..Length(funcs)] do
        i3 := Position(funcs, funcs[i1] + funcs[i2]);
        if i3 = fail or i3 <= i2 then continue; fi;
        N := Intersection(maxsub[i1], maxsub[i2]);
        if IsAbelian(N) then continue; fi;
        Gs := [maxsub[i1], maxsub[i2], maxsub[i3]];
        idN := IdGroup(N);
        idG := IdGroup(Gs[1]);
        if IdGroup(Gs[2]) <> idG or IdGroup(Gs[3]) <> idG then continue; fi;
        for j in [1..Length(Ms)] do
          if Size(ClosureGroup(Ms[j], N)) <> ord then continue; fi;
          idM := IdGroup(Ms[j]);
          if idM = idN then
            hits := hits + 1;
            Print("HIT ", ord, " ", i, " M=N=", idM, " G=", idG,
                  " d=", Length(ab), " class=", NilpotencyClassOfGroup(P),
                  " |P'|=", Size(DerivedSubgroup(P)),
                  " |N'|=", Size(DerivedSubgroup(N)), "\n");
            break;
          fi;
        od;
      od;
    od;
  od;
  Print("PILOT ", ord, " hits ", hits, " of ", n, "\n");
end;

Pilot(128);
Pilot(64);
QUIT;
