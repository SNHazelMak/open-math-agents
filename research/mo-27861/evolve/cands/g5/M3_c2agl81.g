M3_mk := function()
  local L, t, m, f, z, H;
  L := Elements(GF(8));
  t := PermList(List(L, x->Position(L, x+One(GF(8)))));
  m := PermList(List(L, x->Position(L, x*Z(8))));
  f := PermList(List(L, x->Position(L, x^2)));
  z := PermList(Concatenation([1..8], List([1..81], i->8 + (i mod 81) + 1)));
  H := Group(t, m, f*z);
  return DirectProduct(H, CyclicGroup(IsPermGroup,2));
end;
CAND := M3_mk();
