# L4b partialLarge YES probe. Consistent matrix / p-quotient constructions.
# Prints CHEAP lines. Never calls QUIT until the end.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

PLCheap := function(G)
  local Z, D, F;
  Z := Centre(G); D := DerivedSubgroup(G); F := FrattiniSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z),
          List(LowerCentralSeries(G), Size), List(DerivedSeries(G), Size),
          Exponent(G), RankPGroup(G), AbelianInvariants(D),
          AbelianInvariants(F), List(UpperCentralSeries(G), Size),
          Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)),
          AbelianInvariants(Centralizer(G, D))];
end;

PLMatch := function(a, b)
  return Number([1..Length(a)], i -> a[i] = b[i]);
end;

# C4-kernels via abelianization, same convention as the evaluator.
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

# Best Case-2 cheap match. Returns [mn, gm, summary] with mn, gm in 0..13.
PLScreen := function(P, tag)
  local Ms, triples, best, tr, c2, invM, invN, invG, mN, mG, s, j, G;
  if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  if not IsPGroup(P) or PrimePGroup(P) <> 2 or Size(P) < 8192 or Size(P) > 16384 then
    Print("SKIP ", tag, " size ", Size(P), "\n");
    return [0, 0, P];
  fi;
  if Length(AbelianInvariants(P)) < 3 or Length(AbelianInvariants(P)) > 5 then
    Print("SKIP ", tag, " d ", AbelianInvariants(P), "\n");
    return [0, 0, P];
  fi;
  Ms := PLC4(P);
  triples := PLTriples(P);
  best := [0, 0, ""];
  for tr in triples do
    c2 := Filtered(Ms, M -> Size(ClosureGroup(M, tr[1])) = Size(P));
    if c2 = [] then continue; fi;
    invN := PLCheap(tr[1]);
    invG := List(tr[2], PLCheap);
    mG := (PLMatch(invG[1], invG[2]) + PLMatch(invG[1], invG[3]) + PLMatch(invG[2], invG[3])) / 3;
    for j in c2 do
      invM := PLCheap(j);
      mN := PLMatch(invM, invN);
      if mN + mG > best[1] + best[2] then
        best := [mN, mG, Concatenation(tag, " |P'|=", String(Size(DerivedSubgroup(P))),
          " |N'|=", String(Size(DerivedSubgroup(tr[1]))),
          " abP=", String(AbelianInvariants(P)),
          " abM=", String(invM[2]), " abN=", String(invN[2]),
          " exp=", String([invM[6], invN[6]]),
          " Om=", String([invM[11], invN[11]]),
          " Z=", String([Size(Centre(j)), Size(Centre(tr[1]))]),
          " class=", String(NilpotencyClassOfGroup(P)),
          " d=", String(Length(AbelianInvariants(P))))];
        best[4] := [j, tr[1], tr[2]];
      fi;
    od;
  od;
  Print("CHEAP ", tag, " MN ", best[1], "/13 G ", best[2], " ", best[3], "\n");
  return [best[1], best[2], P];
end;

# --- Family A: affine subgroups of AGL(4, Z/4), sigma-invariant shears. ---
# Basis order: 1, x, y, xy. sigma fixes 1 and cycles x->y->xy->x.
PLA4 := function()
  local R, I4, E, mat, permMat, X, Y, XY, sig, shear, gens, P, k, N, S, names, i, j;
  R := Integers mod 4;
  I4 := IdentityMat(4, R);
  E := function(i, j, c)
    local M;
    M := NullMat(4, 4, R);
    M[i][j] := c * One(R);
    return M;
  end;
  mat := function(A)
    local M, r, c;
    M := IdentityMat(5, R);
    for r in [1..4] do for c in [1..4] do M[r][c] := A[r][c]; od; od;
    return M;
  end;
  # permutations of basis [1,x,y,xy]
  permMat := function(p)
    local M, i;
    M := NullMat(4, 4, R);
    for i in [1..4] do M[i][p[i]] := One(R); od;
    return M;
  end;
  # left mult by x, y on the group algebra, basis [1,x,y,xy] = [1,2,3,4]
  X := permMat([2, 1, 4, 3]);
  Y := permMat([3, 4, 1, 2]);
  XY := X * Y;
  # sigma: 1 fixed, x->y->xy->x, i.e. positions 2->3->4->2
  sig := permMat([1, 3, 4, 2]);
  # shears: I+N with N strictly upper or a nilpotent orbit sum
  shear := function(pairs)
    local N, p;
    N := NullMat(4, 4, R);
    for p in pairs do N[p[1]][p[2]] := p[3] * One(R); od;
    return I4 + N;
  end;
  names := ["id", "orbit12", "orbit23", "hyp", "diag2", "allshear"];
  gens := [
    [X, Y],
    [X, Y, shear([[1, 2, 1], [1, 3, 1], [1, 4, 1]])],
    [X, Y, shear([[2, 3, 1], [3, 4, 1], [4, 2, 1]])],
    [X, Y, shear([[2, 1, 1], [3, 1, 1], [4, 1, 1]])],
    [X, Y, shear([[1, 2, 2], [1, 3, 2], [1, 4, 2]]), shear([[2, 1, 1], [3, 1, 1], [4, 1, 1]])],
    [X, Y, shear([[1, 2, 1], [2, 3, 1], [3, 4, 1], [4, 1, 1]])]
  ];
  # also add a order-4 unipotent that is an orbit sum under sigma
  # N sends e_x -> e_1, and conjugates
  Add(gens, [X, Y, shear([[2, 1, 1], [3, 1, 1], [4, 1, 1]]),
                  shear([[1, 2, 1], [1, 3, 1], [1, 4, 1]])]);
  Add(names, "both");
  for k in [1..Length(gens)] do
    S := Group(List(gens[k], mat));
    # translations
    for i in [1..4] do
      N := IdentityMat(5, R);
      N[i][5] := One(R);
      S := ClosureGroup(S, N);
    od;
    Print("# familyA ", names[k], " order ", Size(S), "\n");
    if Size(S) in [8192, 16384] then
      PLScreen(S, Concatenation("A", String(k), names[k]));
    elif Size(S) > 16384 and Size(S) <= 2^16 and IsPGroup(S) then
      # quotient by a central order-2 if possible
      Z := Centre(S);
      for j in Filtered(GeneratorsOfGroup(Z), g -> Order(g) = 2) do
        P := S / Subgroup(S, [j]);
        if Size(P) in [8192, 16384] then
          PLScreen(P, Concatenation("Aq", String(k), names[k]));
          break;
        fi;
      od;
    fi;
  od;
end;

# --- Family B: (Z/4)^3 x (Z/2)^4 semidirect a symmetric C2^2, plus a C4. ---
# Module coordinates (a,b,c | u,v,w,z). x shears a into u, y into v, xy into w, equally.
PLB := function()
  local R, blocks, spec, s, A, V, gens, autos, Q, hom, P, tag, i, imgs, gV, phi;
  R := Integers mod 4;
  # Build V as pc group (Z/4)^3 x (Z/2)^4 = order 4^3 * 2^4 = 1024.
  # Too small with Q of order 8 -> 8192. Use Q order 8.
  V := AbelianGroup(IsPcGroup, [4, 4, 4, 2, 2, 2, 2]);
  gV := GeneratorsOfGroup(V);
  # automorphisms as images of the 7 generators. Orders must divide the generator orders.
  # x: a -> a, and u -> u+a_mod2? (Z/4) added into (Z/2) is not a homo.
  # Keep the action inside the (Z/4)^3 and use the (Z/2)^4 as a trivial module that x,y move by squares.
  # Simpler: V = (Z/4)^5, order 1024, Q = C2^2 x C2 order 8, |P|=8192.
  V := AbelianGroup(IsPcGroup, [4, 4, 4, 4, 4]);
  gV := GeneratorsOfGroup(V);
  # coordinates 1,2,3 cycled conceptually; 4,5 fixed/central-ish.
  # x adds coord1 into coord4, y adds coord2 into coord4? that is NOT symmetric.
  # Symmetric: x adds e1 into e4, y adds e2 into e4, xy adds e3 into e4 — fixed spaces differ.
  # Equal fixed spaces: x swaps/shears a private coordinate.
  # x: e1 -> e1+2*e4? order issues.
  blocks := [
    # tag, images of (x,y) on the 5 generators, as exponent vectors mod orders [4,4,4,4,4]
    ["shear4", [[1,0,0,1,0], [0,1,0,0,0], [0,0,1,0,0], [0,0,0,1,0], [0,0,0,0,1]],
               [[1,0,0,0,0], [0,1,0,1,0], [0,0,1,0,0], [0,0,0,1,0], [0,0,0,0,1]]],
    ["cycleShear", [[1,0,0,1,0], [0,1,0,0,1], [0,0,1,1,1], [0,0,0,1,0], [0,0,0,0,1]],
                   [[1,0,0,0,1], [0,1,0,1,0], [0,0,1,1,1], [0,0,0,1,0], [0,0,0,0,1]]],
    ["double", [[1,0,0,1,0], [0,1,0,0,0], [0,0,1,1,0], [0,0,0,1,0], [0,0,0,0,1]],
               [[1,0,0,0,1], [0,1,0,0,0], [0,0,1,0,1], [0,0,0,1,0], [0,0,0,0,1]]]
  ];
  for spec in blocks do
    autos := [];
    for s in [2, 3] do
      imgs := List(spec[s], row -> Product([1..5], i -> gV[i]^row[i]));
      phi := GroupHomomorphismByImages(V, V, gV, imgs);
      if phi = fail or Order(phi) <> 2 then
        Print("# B skip ", spec[1], " auto ", s, " fail\n");
        autos := fail;
        break;
      fi;
      Add(autos, phi);
    od;
    if autos = fail then continue; fi;
    if autos[1] * autos[2] <> autos[2] * autos[1] then
      Print("# B ", spec[1], " autos do not commute\n");
      continue;
    fi;
    Q := AbelianGroup(IsPcGroup, [2, 2]);
    hom := GroupHomomorphismByImages(Q, Group(autos), GeneratorsOfGroup(Q), autos);
    if hom = fail then Print("# B hom fail ", spec[1], "\n"); continue; fi;
    P := SemidirectProduct(Q, hom, V);
    Print("# familyB ", spec[1], " order ", Size(P), "\n");
    PLScreen(P, Concatenation("B", spec[1]));
  od;
end;

# --- Family C: sigma-closed p-quotients, d>=4 (extra fixed generator s). ---
PLC := function()
  local F, t, x, y, s, sigma, close, rels, sets, name, R, G, epi, P, c, k;
  F := FreeGroup("t", "x", "y", "s");
  t := F.1; x := F.2; y := F.3; s := F.4;
  # sigma: x->y, y->(x*y)^-1, t->t, s->s. Order 3 on the free group if y^2 and commutation are not assumed.
  sigma := GroupHomomorphismByImages(F, F, [t, x, y, s], [t, y, (x * y)^-1, s]);
  close := function(r)
    return [r, Image(sigma, r), Image(sigma, Image(sigma, r))];
  end;
  sets := [
    ["powers", Concatenation(close(x^4), close(t^4), [s^4, Comm(x, y)])],
    ["class3", Concatenation(close(x^4), close(t^8), [s^4], close(Comm(x, y) / s^2),
                             close(Comm(x, t) / s))],
    ["squares", Concatenation(close(x^2 / s), close(t^4), [s^2], close(Comm(x, y)))],
    ["deep", Concatenation(close(x^4), close(y^4), close(t^4), [s^2],
                           close(Comm(Comm(x, t), t) / s), close(Comm(x, y) / s))]
  ];
  for name in sets do
    R := Union(List(name[2], r -> [r, r^-1]));
    G := F / name[2];
    for c in [4, 5, 6] do
      epi := EpimorphismPGroup(G, 2, c);
      P := Image(epi);
      Print("# familyC ", name[1], " class ", c, " order ", Size(P), "\n");
      if Size(P) > 16384 then
        # successive central quotients down to the cap, at most 4 steps
        for k in [1..4] do
          if Size(P) <= 16384 then break; fi;
          if Size(Centre(P)) = 1 then break; fi;
          P := P / Subgroup(P, [First(GeneratorsOfGroup(Centre(P)), g -> Order(g) > 1)]);
        od;
        Print("#   quotient order ", Size(P), "\n");
      fi;
      if Size(P) in [8192, 16384] then
        PLScreen(P, Concatenation("C", name[1], String(c)));
      fi;
    od;
  od;
end;

# --- Family D: explicit nonsplit pc collector, symmetric commutators, consistent because
# commutators land in an elementary module with a linear action (powers central). ---
PLD := function()
  local trials, row, g, c, word, con, i, P, bit;
  # 13 generators, relative order 2: |P|=8192.
  # 1=t, 2=x, 3=y, 4=s (fixed by the intended symmetry), 5=v=t^2,
  # 6,7,8 = commutator module cycled, 9..13 central.
  trials := [
    [1, 0, 0, 1],
    [1, 1, 0, 1],
    [1, 0, 1, 2],
    [3, 1, 1, 1],
    [1, 2, 1, 3],
    [5, 1, 2, 1],
    [1, 3, 2, 1],
    [7, 1, 1, 2]
  ];
  word := function(gg, n, k, len)
    local v, i;
    v := One(gg[1]);
    for i in [0..len - 1] do
      if QuoInt(n, 2^i) mod 2 = 1 then v := v * gg[k + i]; fi;
    od;
    return v;
  end;
  for row in trials do
    g := GeneratorsOfGroup(FreeGroup(13));
    c := SingleCollector(g, 2);
    con := function(i, j, h)
      if not IsOne(h) then SetConjugate(c, i, j, g[i] * h); fi;
    end;
    SetPower(c, 1, g[5]);                 # t^2 = v
    if row[1] mod 2 = 1 then SetPower(c, 2, g[13]); fi;  # x^2 central, so x not an involution
    if QuoInt(row[1], 2) mod 2 = 1 then SetPower(c, 3, g[13]); fi;
    # [x,t] = g6, [y,t] = g7, [xy,t] should be g6*g7 if we also set [x,y] central.
    con(2, 1, g[6]);
    con(3, 1, g[7]);
    con(3, 2, g[9]); # [x,y] = g9
    # module acted on equally: t moves each c_i by the same central pattern
    con(6, 1, word(g, row[2], 10, 3));
    con(7, 1, word(g, row[2], 10, 3));
    con(8, 1, word(g, row[2], 10, 3));
    # x moves g6 the way y moves g7
    con(6, 2, word(g, row[3], 10, 3));
    con(7, 3, word(g, row[3], 10, 3));
    con(8, 2, word(g, row[4], 10, 3));
    con(8, 3, word(g, row[4], 10, 3));
    # s = g4 commutes with t,x,y or has a small commutator into the centre
    con(4, 1, g[12]);
    P := GroupByRws(c);
    if not IsInternallyConsistent(Pcgs(P)) then
      Print("# D inconsistent ", row, "\n");
      continue;
    fi;
    Print("# familyD ", row, " order ", Size(P), " class ", NilpotencyClassOfGroup(P), "\n");
    PLScreen(P, Concatenation("D", String(row[1])));
  od;
end;

PLLog := function(s)
  AppendTo("lean/L4b/yes_leaf_O4_strictEven_partialLarge/probe.log", s);
  Print(s);
end;
Print("PROBE start\n");
PLA4();
PLB();
PLD();
PLC();
Print("PROBE done\n");
QUIT;
