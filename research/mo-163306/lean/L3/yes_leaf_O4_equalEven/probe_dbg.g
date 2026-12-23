SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;
X := SmallGroup(32, 18);;
Print("id ", IdGroup(X), " class ", NilpotencyClassOfGroup(X), " ab ", AbelianInvariants(X), "\n");
Print("Phi ", Size(FrattiniSubgroup(X)), "\n");
outs := Filtered(AsList(X), x -> Order(x) = 2 and not x in FrattiniSubgroup(X));;
Print("outs ", Length(outs), "\n");
V := DirectProduct(X, X, X);;
e := List([1, 2, 3], i -> Embedding(V, i));;
if Length(outs) > 0 then
  a := outs[1];
  K := Subgroup(V, [Image(e[1], a) * Image(e[2], a) * Image(e[3], a)]);
  Print("K ", Size(K), " normal ", IsNormal(V, K), " order a ", Order(a), "\n");
fi;
# also list orders of elements outside Phi
ords := Collected(List(Filtered(AsList(X), x -> not x in FrattiniSubgroup(X)), Order));;
Print("orders outside Phi ", ords, "\n");
QUIT;
