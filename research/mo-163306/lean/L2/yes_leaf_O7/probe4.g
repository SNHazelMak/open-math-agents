# Split then nonsplit probes. V elementary, Q = <t,x,y> acting linearly.
SizeScreen([5000, 24]);
TryAction := function(name, dim, tIm, xIm, yIm, relQ)
  local V, gens, tH, xH, yH, A, Q, gensQ, alpha, P, NP, MP, tt, xx, yy, ok;
  V := ElementaryAbelianGroup(2^dim);
  gens := GeneratorsOfGroup(V);
  tH := GroupHomomorphismByImages(V, V, gens, List(tIm, i -> gens[i]));
  xH := GroupHomomorphismByImages(V, V, gens, List(xIm, i -> gens[i]));
  yH := GroupHomomorphismByImages(V, V, gens, List(yIm, i -> gens[i]));
  if tH = fail or xH = fail or yH = fail then
    Print(name, " hom fail\n"); return fail; fi;
  if Order(tH) <> 4 or Order(xH) <> 2 or Order(yH) <> 2 then
    Print(name, " bad orders ", Order(tH), " ", Order(xH), " ", Order(yH), "\n");
    return fail; fi;
  if tH * xH <> xH * tH or tH * yH <> yH * tH or xH * yH <> yH * xH then
    Print(name, " actions do not commute\n"); return fail; fi;
  A := Group([tH, xH, yH]);
  Q := AbelianGroup([4, 2, 2]);
  gensQ := GeneratorsOfGroup(Q);
  alpha := GroupHomomorphismByImages(Q, A, gensQ, [tH, xH, yH]);
  if alpha = fail then Print(name, " alpha fail\n"); return fail; fi;
  P := SemidirectProduct(Q, alpha, V);
  Print(name, " |P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
        " d ", Length(AbelianInvariants(P)), " ab ", AbelianInvariants(P),
        " exp ", Exponent(P), "\n");
  # N = V rtimes <t>, M = V rtimes <x,y>
  NP := PreImage(Projection(P), Subgroup(Q, [gensQ[1]]));
  MP := PreImage(Projection(P), Subgroup(Q, [gensQ[2], gensQ[3]]));
  Print("  |M| ", Size(MP), " |N| ", Size(NP),
        " Mab ", AbelianInvariants(MP), " Nab ", AbelianInvariants(NP), "\n");
  Print("  |M'| ", Size(DerivedSubgroup(MP)), " |N'| ", Size(DerivedSubgroup(NP)),
        " |P'| ", Size(DerivedSubgroup(P)),
        " classM ", NilpotencyClassOfGroup(MP),
        " classN ", NilpotencyClassOfGroup(NP), "\n");
  Print("  abmaxN ", ForAny(MaximalSubgroupClassReps(NP), IsAbelian),
        " dN ", Length(AbelianInvariants(NP)), "\n");
  return P;
end;

# dim 6: t cycles e1->e2->e3->e4->e1, fixes e5,e6
# x,y act on <e5,e6> and a complement so that [V,t] and [V,x,y] differ
# basis 1..6
# t: 1->2, 2->3, 3->4, 4->1, 5->5, 6->6
TryAction("cyc4", 6, [2,3,4,1,5,6], [1,2,3,4,6,5], [5,2,3,4,1,6], 0);
# t order 4 on a plane pair: (e1 e2 | e3 e4) as two blocks of a Jordan-like order-4
# GL(2,2) has no element of order 4. Use dim 4 for t: companion of x^2+1=(x+1)^2, not order 4.
# Explicit order-4 matrix on (C2)^4: rotation pairing two planes.
# t: 1->2, 2->1+? Let me use a known order-4 element of GL(4,2):
# the companion-like: e1->e2, e2->e3, e3->e4, e4->e1+e2  ? check order in a moment via the function.
QUIT;
