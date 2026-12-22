LoadPackage("autpgrp");;
P1stretch := function()
  local p, a, s, u, c, f;
  p := SmallGroup(729,57);
  a := IsomorphismPermGroup(AutomorphismGroup(p));
  s := SylowSubgroup(Image(a), 2);
  u := PreImagesRepresentative(a, First(Elements(s), x -> Order(x)=8));
  c := CyclicGroup(16);
  f := GroupHomomorphismByImages(c, Group(u), [First(Elements(c), x -> Order(x)=16)], [u]);
  return Image(IsomorphismPcGroup(SemidirectProduct(c, f, p)));
end;
CAND := P1stretch();
