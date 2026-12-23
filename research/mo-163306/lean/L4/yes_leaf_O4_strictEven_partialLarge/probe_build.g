# Cheap screen for partialLarge-shaped Case-2 groups. Not the official evaluator.
# Prints one line per group: order, d, class, best cheap MN/G fraction, notes.

CheapInv := function(G)
  local D;
  D := DerivedSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Centre(G)),
          List(LowerCentralSeries(G), Size), List(DerivedSeries(G), Size),
          Exponent(G), RankPGroup(G), AbelianInvariants(D),
          AbelianInvariants(FrattiniSubgroup(G)),
          Size(Omega(Centre(G), 2, 1)), Size(Agemo(G, 2, 1)),
          NilpotencyClassOfGroup(G)];
end;

CheapMatch := function(a, b)
  return Number([1..Length(a)], i -> a[i] = b[i]) / Length(a);
end;

# Best Case-2 pair, using only cheap invariants (no class histogram).
CheapScore := function(P)
  local ab, phi, V, pc, d, funcs, maxsub, f, ker, K, Ms, best, i1, i2, i3, N, Gs, invN, mN, mG, M;
  if not IsPGroup(P) or PrimePGroup(P) <> 2 then return [0, "not 2-group"]; fi;
  ab := AbelianInvariants(P);
  if Length(ab) < 3 or not ForAny(ab, x -> x mod 4 = 0) then return [10, "no C4 or d<3"]; fi;
  if Size(P) < 8192 then return [20, "below bound"]; fi;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi); pc := Pcgs(V); d := Length(pc);
  if d > 5 then return [10, "d>5"]; fi;
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  maxsub := [];
  for f in funcs do
    ker := NullspaceMat(TransposedMat([f]));
    K := Subgroup(V, List(ker, v -> Product([1..d], t -> pc[t] ^ IntFFE(v[t]))));
    Add(maxsub, PreImage(phi, K));
  od;
  Ms := CheapC4(P);
  best := [15, "none"];
  for i1 in [1..Length(funcs)] do
    for i2 in [i1 + 1..Length(funcs)] do
      i3 := Position(funcs, funcs[i1] + funcs[i2]);
      if i3 = fail or i3 <= i2 then continue; fi;
      N := Intersection(maxsub[i1], maxsub[i2]);
      if Index(P, N) <> 4 then continue; fi;
      Gs := [maxsub[i1], maxsub[i2], maxsub[i3]];
      if IsAbelian(N) then continue; fi;
      if Size(DerivedSubgroup(N)) < 16 then continue; fi;
      if Index(N, DerivedSubgroup(N)) < 32 then continue; fi;
      if NilpotencyClassOfGroup(N) <= 2 then continue; fi;
      if Length(AbelianInvariants(N)) < 4 then continue; fi;
      if Size(Centralizer(P, N)) <> Size(Centre(N)) then continue; fi;
      invN := CheapInv(N);
      mN := 0;
      for M in Ms do
        if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
        if Size(Intersection(DerivedSubgroup(M), DerivedSubgroup(N))) <= 1 then continue; fi;
        if not IsSubset(M, Omega(Centre(P), 2, 1)) then continue; fi;
        mN := Maximum(mN, CheapMatch(CheapInv(M), invN));
      od;
      mG := (CheapMatch(CheapInv(Gs[1]), CheapInv(Gs[2]))
           + CheapMatch(CheapInv(Gs[1]), CheapInv(Gs[3]))
           + CheapMatch(CheapInv(Gs[2]), CheapInv(Gs[3]))) / 3;
      if 10 + 45 * mN + 45 * mG > best[1] then
        best := [10 + 45 * mN + 45 * mG,
                 Concatenation("MN", String(mN), " G", String(mG),
                               " |N'|=", String(Size(DerivedSubgroup(N))),
                               " dN=", String(Length(AbelianInvariants(N))))];
      fi;
    od;
  od;
  return best;
end;

CheapC4 := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
  res := []; seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not t in seen then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c ^ x));
      if IsSurjective(hom) then Add(res, PreImage(hab, Kernel(hom))); fi;
    fi;
  od;
  return res;
end;

Screen := function(name, P)
  local s;
  s := CheapScore(P);
  Print(name, " |P|=", Size(P), " d=", Length(AbelianInvariants(P)),
        " cl=", NilpotencyClassOfGroup(P), " ab=", AbelianInvariants(P),
        " cheap=", s, "\n");
end;

# --- Family 1: wreath products and central quotients ---
WreathScreen := function()
  local H, W, Z, gens, i, Q, phi;
  H := Group((1,2)(3,4), (1,3)(2,4));
  W := WreathProduct(CyclicGroup(IsPcGroup, 8), H);
  Screen("C8wrC2^2", W);
  Z := Centre(W);
  gens := MinimalGeneratingSet(Omega(Z, 2, 1));
  for i in [1..Length(gens)] do
    Q := W / Subgroup(W, [gens[i]]);
    Screen(Concatenation("C8wr/z", String(i)), Q);
  od;
end;

# --- Family 2: C3-symmetric p-quotients ---
SigmaOrbit := function(F, rels)
  local x, y, s, a, b, c, sigma, imgs, i, R;
  x := F.1; y := F.2; s := F.3; a := F.4; b := F.5; c := F.6;
  sigma := GroupHomomorphismByImages(F, F, GeneratorsOfGroup(F),
    [y, (x * y) ^ -1, s, b, c, a]);
  if sigma = fail then return fail; fi;
  R := [];
  for i in rels do
    Add(R, i);
    Add(R, Image(sigma, i));
    Add(R, Image(sigma, Image(sigma, i)));
  od;
  return R;
end;

TryPQ := function(name, rels, class)
  local F, R, Q, hom;
  F := FreeGroup("x", "y", "s", "a", "b", "c");
  R := SigmaOrbit(F, rels);
  if R = fail then Print(name, " sigma fail\n"); return; fi;
  hom := EpimorphismPGroup(F / R, 2, class);
  if hom = fail then Print(name, " pq fail\n"); return; fi;
  Q := Image(hom);
  Screen(name, Q);
end;

RunPQ := function()
  local F, x, y, s, a, b, c;
  F := FreeGroup("x", "y", "s", "a", "b", "c");
  x := F.1; y := F.2; s := F.3; a := F.4; b := F.5; c := F.6;
  TryPQ("pq1", [x ^ 4, Comm(x, y), s ^ 2, Comm(s, x), a ^ 2, Comm(a, b), Comm(a, x) * s], 5);
  TryPQ("pq2", [x ^ 4 * s ^ -1, Comm(x, y) * s ^ -1, s ^ 2, a ^ 2, Comm(a, x) * b ^ -1, Comm(a, s)], 5);
  TryPQ("pq3", [x ^ 2 * s ^ -1, Comm(x, y) * s ^ -1, s ^ 4, a ^ 4, Comm(a, x) * a ^ -1, Comm(a, b) * s ^ -1], 6);
  TryPQ("pq4", [x ^ 4, Comm(x, y) * a * b * c, s ^ 2, Comm(s, x) * a, a ^ 2, Comm(a, b) * s], 5);
  TryPQ("pq5", [x ^ 8, x ^ 4 * s ^ -1, Comm(x, y), a ^ 2, Comm(a, x) * s, Comm(a, b)], 5);
end;

WreathScreen();
RunPQ();
QUIT;
