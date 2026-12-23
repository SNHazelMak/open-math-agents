# Search split extensions where the C8/C4 complement can equalise Omega(M) and Omega(N).
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

# Cheap 13-invariant screen, same kernels as the evaluator, no class histogram.
PLCheap := function(G)
  local Z, D;
  Z := Centre(G); D := DerivedSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z),
          List(LowerCentralSeries(G), Size), List(DerivedSeries(G), Size),
          Exponent(G), RankPGroup(G), AbelianInvariants(D),
          AbelianInvariants(FrattiniSubgroup(G)), List(UpperCentralSeries(G), Size),
          Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)),
          AbelianInvariants(Centralizer(G, D))];
end;
PLMatch := function(a, b)
  return Number([1..Length(a)], i -> a[i] = b[i]);
end;
PLC4 := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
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
PLTriples := function(P)
  local phi, V, pc, d, funcs, maxsub, f, kerbasis, K, res, i1, i2, i3;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi); pc := Pcgs(V); d := Length(pc);
  if d > 5 or d < 3 then return [[], []]; fi;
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
      if i3 <> fail and i3 > i2 then
        Add(res, [Intersection(maxsub[i1], maxsub[i2]), [maxsub[i1], maxsub[i2], maxsub[i3]]]);
      fi;
    od;
  od;
  return res;
end;
PLScreen := function(P, tag)
  local Ms, triples, best, tr, c2, invM, invN, invG, mN, mG, j;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  if not IsPGroup(P) or Size(P) < 8192 or Size(P) > 16384 then
    Print("SKIP ", tag, " size ", Size(P), "\n"); return 0; fi;
  if Length(AbelianInvariants(P)) < 3 or Length(AbelianInvariants(P)) > 5 then
    Print("SKIP ", tag, " d ", AbelianInvariants(P), "\n"); return 0; fi;
  Ms := PLC4(P); triples := PLTriples(P); best := 0;
  for tr in triples do
    if IsAbelian(tr[1]) then continue; fi;
    if Size(DerivedSubgroup(tr[1])) < 16 then continue; fi;
    if Size(DerivedSubgroup(tr[1])) >= Size(DerivedSubgroup(P)) then continue; fi;
    c2 := Filtered(Ms, M -> Size(ClosureGroup(M, tr[1])) = Size(P));
    if c2 = [] then continue; fi;
    invN := PLCheap(tr[1]);
    invG := List(tr[2], PLCheap);
    mG := (PLMatch(invG[1], invG[2]) + PLMatch(invG[1], invG[3]) + PLMatch(invG[2], invG[3])) / 3;
    for j in c2 do
      invM := PLCheap(j);
      mN := PLMatch(invM, invN);
      if mN + mG > best then
        best := mN + mG;
        Print("CHEAP ", tag, " MN ", mN, "/13 G ", mG,
              " abP=", AbelianInvariants(P),
              " abM=", invM[2], " abN=", invN[2],
              " exp=", [invM[6], invN[6]],
              " Om=", [invM[11], invN[11]],
              " |'|=", [Size(DerivedSubgroup(j)), Size(DerivedSubgroup(tr[1])), Size(DerivedSubgroup(P))],
              " class=", NilpotencyClassOfGroup(P), "\n");
      fi;
    od;
  od;
  if best = 0 then Print("CHEAP ", tag, " no pair\n"); fi;
  return best;
end;

# Build V rtimes <T,A,B> from commuting matrices, V = (Z/mod)^n.
TryMats := function(mod, mats, tag)
  local R, n, V, gV, autos, M, phi, imgs, i, Q, gensQ, hom, P, k;
  R := Integers mod mod;
  n := Length(mats[1]);
  V := AbelianGroup(IsPcGroup, List([1..n], i -> mod));
  gV := GeneratorsOfGroup(V);
  autos := [];
  for M in mats do
    imgs := List([1..n], i -> Product([1..n], j -> gV[j] ^ Int(M[j][i])));
    # row-action: generator i maps to sum_j M[i][j] * g_j. Use rows.
    imgs := List([1..n], i -> Product([1..n], j -> gV[j] ^ Int(M[i][j])));
    phi := GroupHomomorphismByImages(V, V, gV, imgs);
    if phi = fail then Print("# ", tag, " auto fail\n"); return fail; fi;
    Add(autos, phi);
  od;
  if not ForAll([1..Length(autos)], i -> ForAll([i+1..Length(autos)], j -> autos[i]*autos[j] = autos[j]*autos[i])) then
    Print("# ", tag, " autos do not commute\n"); return fail;
  fi;
  # orders of the autos must divide the intended complement orders; we pass orders separately
  return [V, autos];
end;

BuildQ := function(V, autos, orders, tag)
  local Q, gQ, hom, P;
  Q := AbelianGroup(IsPcGroup, orders);
  gQ := GeneratorsOfGroup(Q);
  if not ForAll([1..Length(autos)], i -> Order(autos[i]) > 0 and orders[i] mod Order(autos[i]) = 0
                  and Image(autos[i]^Order(autos[i]), GeneratorsOfGroup(V)[1]) = GeneratorsOfGroup(V)[1]) then
    # Order() of a homo can be expensive but these are small.
  fi;
  hom := GroupHomomorphismByImages(Q, Group(autos), gQ, autos);
  if hom = fail then Print("# ", tag, " hom fail orders ", List(autos, Order), "\n"); return fail; fi;
  P := SemidirectProduct(Q, hom, V);
  Print("# built ", tag, " |P|=", Size(P), " exp=", Exponent(P), " ab=", AbelianInvariants(P), "\n");
  return P;
end;

# Matrices over Z/8 and Z/4. Companion-like and shear-like, checked for order in GAP.
R8 := Integers mod 8;
R4 := Integers mod 4;
I := function(R, n)
  return IdentityMat(n, R);
end;
# order probe
OrdMat := function(M)
  local A, k;
  A := M; k := 1;
  while A <> IdentityMat(Length(M), M[1][1]) and k < 64 do A := A * M; k := k + 1; od;
  return k;
end;

# Family 1: V=(Z/8)^2, |V|=64, Q=C8xC4xC4 order 128, |P|=8192.
# T = [1,1; 0,1] has order 8 over Z/8. Need two commuting order-4 autos.
T8 := [[1, 1], [0, 1]] * One(R8);
Print("# ord T8 ", OrdMat(T8), "\n");
# A = [1, 2; 0, 1] order? (I+2N)^2 = I+4N+4N^2 = I+4N if N^2=0, (I+4N)^2=I, so order 4 if 2N<>0.
A8 := [[1, 2], [0, 1]] * One(R8);
B8 := [[1, 4], [0, 1]] * One(R8); # order 2, not 4. 
Print("# ord A8 ", OrdMat(A8), " B8 ", OrdMat(B8), "\n");
# Use a second dimension pair. V=(Z/8)^3 order 512, too big with Q=128 (|P|=2^16).
# V=(Z/8)^2 x need Q order 64 for |P|=8192? 64*128=8192, Q order 128 with |V|=64 works if we find the autos.
# Second auto on the same block that commutes with T: polynomials in T.
# T=I+N, N^2=0, polynomials a+bN. Order 4: I+2N as above. Only one independent.
# So one block cannot supply two independent order-4 autos commuting with an order-8.
# Split the module: one coordinate for the C8 action, others for C4.
# V = Z/8 x Z/4 x Z/4 = order 128. Q = C8 x C2 x C2 order 32, |P|=4096 too small.
# V = Z/8 x Z/4 x Z/4 x Z/2 = 256, Q=C8xC2xC2 order 32, |P|=8192.
# But C2 complements are involutions. Try anyway for the Omega measurement on the marked subgroups,
# and also Q=C8xC4xC2 with V=Z/8 x Z/4 = 32, |P|=1024 too small.
# V = (Z/8) x (Z/4)^2 x (Z/2) = 256, Q = C8 x C4 x C2 order 64, |P|=16384.
Print("SEARCH start\n");

# Concrete: V = C8 x C4 x C4, order 128. Q = C4 x C2 x C2 order 16, |P|=2048 too small.
# V = C8 x C4 x C4 x C2, order 256. Q = C8 x C2 x C2, |P|=8192. x,y involutions.
# V = C8 x C8, order 64. Q = C8 x C4 x C4 cannot embed in Aut if we only have one Jordan block.
# Add a trivial C2 factor to V so |V|=128, Q=C8xC4xC2? Let's just enumerate small commuting tuples in GL(2,Z/8).

GLSearch := function()
  local R, gens, G, two, elts, i, j, k, T, A, B, ords, seen, key, ntry;
  R := Integers mod 8;
  # Sylow-ish: upper triangular with odd diagonal, 2x2. Order 8^1 * 4^2 = 128. Small.
  gens := [
    [[1, 1], [0, 1]] * One(R),
    [[1, 0], [0, 3]] * One(R),
    [[3, 0], [0, 1]] * One(R),
    [[1, 2], [0, 1]] * One(R),
    [[5, 0], [0, 1]] * One(R)
  ];
  G := Group(gens);
  Print("# Borel |G| ", Size(G), " exp ", Exponent(G), "\n");
  elts := Filtered(AsList(G), g -> Order(g) in [4, 8]);
  Print("# elts order 4 or 8: ", Length(elts), "\n");
  ntry := 0;
  for i in [1..Length(elts)] do
    T := elts[i];
    if Order(T) <> 8 then continue; fi;
    for j in [1..Length(elts)] do
      A := elts[j];
      if Order(A) <> 4 or A * T <> T * A then continue; fi;
      for k in [j+1..Length(elts)] do
        B := elts[k];
        if Order(B) <> 4 or B * T <> T * B or A * B <> B * A then continue; fi;
        if Order(A * B) > 4 then continue; fi;
        # independent images
        if IsOne(A) or IsOne(B) then continue; fi;
        ntry := ntry + 1;
        if ntry > 30 then return ntry; fi;
        Print("# triple ", ntry, " orders ", [Order(T), Order(A), Order(B)], "\n");
      od;
    od;
  od;
  return ntry;
end;
Print("# GL search count ", GLSearch(), "\n");
Print("SEARCH done\n");
QUIT;
