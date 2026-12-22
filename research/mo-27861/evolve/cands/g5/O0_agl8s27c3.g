O0_stretch := function(q, r, m)
  local F, L, t, mu, f, z, n;
  F := GF(q); L := Elements(F); n := Length(L);
  t := PermList(List(L, x->Position(L, x+One(F))));
  mu := PermList(List(L, x->Position(L, x*Z(q)^((q-1)/r))));
  f := PermList(List(L, x->Position(L, x^Characteristic(F))));
  z := PermList(Concatenation([1..n], List([1..m], i->n + (i mod m) + 1)));
  return Group(t, mu, f*z);
end;CAND := DirectProduct(O0_stretch(8, 7, 27), CyclicGroup(IsPermGroup, 3));
