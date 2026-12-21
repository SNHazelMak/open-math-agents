M3Semi := function(p, m)
  local C, P, a, r;
  P := CyclicGroup(IsPcGroup, p); C := CyclicGroup(IsPcGroup, 3^m);
  r := First([2 .. p - 1], t -> PowerMod(t, 3, p) = 1);
  a := GroupHomomorphismByImages(P, P, [P.1], [P.1^r]);
  return SemidirectProduct(C, GroupHomomorphismByImages(C, AutomorphismGroup(P), [C.1], [a]), P);
end;FA := [3];
CAND := DirectProduct(CyclicGroup(IsPcGroup, 2), M3Semi(7, 3));
