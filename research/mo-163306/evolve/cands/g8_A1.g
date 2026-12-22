Candidate := function()
  local A, a, b, c, d, aut, T, alpha;
  A := AbelianPcpGroup([8,8,4,4]);
  a := A.1; b := A.2; c := A.3; d := A.4;
  aut := GroupHomomorphismByImages(A, A, [a,b,c,d], [a*b^2,b*a^4,c^3,d^3]);
  T := Group((1,2,3,4));
  alpha := GroupHomomorphismByImages(T, Group(aut), [T.1], [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(T, alpha, A)));
end;
