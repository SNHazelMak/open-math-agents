LoadPackage("autpgrp");;
P1central := function()
  local p, a, s, u, h, c, d, z, w;
  p := SmallGroup(729,57);
  a := IsomorphismPermGroup(AutomorphismGroup(p));
  s := SylowSubgroup(Image(a), 2);
  u := PreImagesRepresentative(a, First(Elements(s), x -> Order(x)=8));
  h := Image(IsomorphismPcGroup(SemidirectProduct(Group(u), p)));
  c := CyclicGroup(9);
  d := DirectProduct(h,c);
  z := Image(Embedding(d,1), First(Elements(Centre(h)), x -> Order(x)=3));
  w := Image(Embedding(d,2), First(Elements(c), x -> Order(x)=3));
  return d/Group(z*w);
end;
CAND := DirectProduct(CyclicGroup(2), P1central());
