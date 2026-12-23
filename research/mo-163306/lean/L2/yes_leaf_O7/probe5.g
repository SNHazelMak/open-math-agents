# Find commuting linear actions, then build the split extension and print kernel invariants.
SizeScreen([5000, 24]);
FindTriple := function(n)
  local gl, t, C, invs, x, y, i, j;
  gl := GL(n, GF(2));
  t := First(Elements(gl), m -> Order(m) = 4);
  if t = fail then Print("no order 4 in GL(", n, ",2)\n"); return fail; fi;
  C := Centralizer(gl, t);
  invs := Filtered(Elements(C), m -> Order(m) = 2);
  Print("GL(", n, ") t-order ", Order(t), " |C| ", Size(C), " involutions ", Length(invs), "\n");
  for i in [1..Length(invs)] do
    for j in [i+1..Length(invs)] do
      x := invs[i]; y := invs[j];
      if x*y = y*x and Order(x*y) = 2 and x*y <> x and x*y <> y then
        return [t, x, y];
      fi;
    od;
  od;
  return fail;
end;

Build := function(n, trip)
  local gl, V, gens, mats, homs, A, Q, gQ, alpha, P, NP, MP, names, k;
  gl := GL(n, GF(2));
  V := ElementaryAbelianGroup(2^n);
  gens := GeneratorsOfGroup(V);
  homs := [];
  for k in [1..3] do
    mats := trip[k];
    Add(homs, GroupHomomorphismByImages(V, V, gens,
          List([1..n], i -> Product(List([1..n], j -> gens[j]^Int(mats[j][i]))))));
  od;
  # GF(2) matrix entries: mats[j][i] is row j column i if GAP matrices are row-based.
  # Check orders instead of assuming indexing.
  if ForAny(homs, h -> h = fail) then Print("hom fail\n"); return; fi;
  Print("hom orders ", List(homs, Order), "\n");
  A := Group(homs);
  Q := AbelianGroup([4,2,2]);
  gQ := GeneratorsOfGroup(Q);
  alpha := GroupHomomorphismByImages(Q, A, gQ, homs);
  if alpha = fail then Print("alpha fail ", Size(A), "\n"); return; fi;
  P := SemidirectProduct(Q, alpha, V);
  NP := PreImage(Projection(P), Subgroup(Q, [gQ[1]]));
  MP := PreImage(Projection(P), Subgroup(Q, [gQ[2], gQ[3]]));
  Print("|P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
        " ab ", AbelianInvariants(P), " exp ", Exponent(P), "\n");
  Print("Mab ", AbelianInvariants(MP), " Nab ", AbelianInvariants(NP), "\n");
  Print("|M'| ", Size(DerivedSubgroup(MP)), " |N'| ", Size(DerivedSubgroup(NP)),
        " |P'| ", Size(DerivedSubgroup(P)),
        " cM ", NilpotencyClassOfGroup(MP), " cN ", NilpotencyClassOfGroup(NP), "\n");
  Print("abmaxN ", ForAny(MaximalSubgroupClassReps(NP), IsAbelian),
        " dN ", Length(AbelianInvariants(NP)),
        " |N/N'| ", Index(NP, DerivedSubgroup(NP)), "\n");
end;

trip := FindTriple(4);
if trip = fail then
  Print("no triple\n");
else
  Print("found triple\n");
  # print matrices
  Print(trip[1], "\n", trip[2], "\n", trip[3], "\n");
  Build(4, trip);
fi;
QUIT;
