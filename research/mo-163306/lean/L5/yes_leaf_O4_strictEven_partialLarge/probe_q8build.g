Q := QuaternionGroup(8);
A := AutomorphismGroup(Q);
els := AsList(A);
o4 := Filtered(els, x -> Order(x) = 4);
o2 := Filtered(els, x -> Order(x) = 2);
Print("num order4 ", Length(o4), " order2 ", Length(o2), "\n");
# find an order-4 auto and an order-2 auto that commute
pair := fail;
for a in o4 do
  for b in o2 do
    if a * b = b * a then pair := [a, b]; break; fi;
  od;
  if pair <> fail then break; fi;
od;
Print("commuting pair found ", pair <> fail, "\n");
# build D = Q^3 and diagonal action
D := DirectProduct(Q, Q, Q);
emb := List([1..3], i -> Embedding(D, i));
prj := List([1..3], i -> Projection(D, i));
# diagonal auto of D from an auto f of Q
Diag := function(f)
  local imgs;
  imgs := List(GeneratorsOfGroup(D), g ->
    Product([1..3], i -> Image(emb[i], Image(f, Image(prj[i], g)))));
  return GroupHomomorphismByImages(D, D, GeneratorsOfGroup(D), imgs);
end;
dT := Diag(pair[1]);
dX := Diag(pair[2]);
Print("diag orders ", Order(dT), " ", Order(dX), " commute ", dT*dX = dX*dT, "\n");
# complement <dT, dX> ; need a third generator for C2^2. Use dX only -> C4 x C2.
G := Group([dT, dX]);
Print("subgroup order ", Size(G), "\n");
P := SemidirectProduct(G, D);
Pc := Image(IsomorphismPcGroup(P));
Print("P order ", Size(Pc), " d ", Length(AbelianInvariants(Pc)), " class ",
      NilpotencyClassOfGroup(Pc), " derived ", Size(DerivedSubgroup(Pc)), "\n");
QUIT;
