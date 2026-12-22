CAND := CallFuncList(function()
  local F, w, u, N, x, a, b;
  F := GF(16);
  w := Z(16);
  u := function(r,t) return [[1,r,t],[0,1,r^4],[0,0,1]] * One(F); end;
  N := Group(List(BasisVectors(Basis(F)),
    r -> u(r, First(AsList(F), t -> t+t^4 = r^5))));
  x := GeneratorsOfGroup(N);
  a := GroupHomomorphismByImages(N,N,x,List(x,m -> u(m[1][2]*w^3,m[1][3])));
  b := GroupHomomorphismByImages(N,N,x,List(x,m -> u(m[1][2]^2,m[1][3]^2)));
  return Image(IsomorphismPcGroup(SemidirectProduct(Group(a,b),N)));
end, []);
