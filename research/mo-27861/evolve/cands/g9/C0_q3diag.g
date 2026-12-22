CAND := CallFuncList(function()
  local Q, A, a, b, D, e, x, u, t, auto, r, s, v, z, G;
  Q := QuaternionGroup(8);
  A := AutomorphismGroup(Q);
  a := First(Elements(A),g -> Order(g) = 3);
  b := First(Elements(A),g -> Order(g) = 2 and a^g = a^-1);
  D := DirectProduct(Q,Q,Q);
  e := List([1..3],i -> Embedding(D,i));
  x := GeneratorsOfGroup(Q);
  u := One(A);
  t := Concatenation(List(e,i -> List(x,j -> Image(i,j))));
  auto := {f,p} -> GroupHomomorphismByImages(D,D,t,
    Concatenation(List([1..3],i -> List(x,j -> Image(e[i^p],Image(f[i],j))))));
  r := auto([a,u,a],());
  s := auto([u,a,a],());
  v := auto([b,b,b],(1,2));
  z := Product(e,i -> Image(i,GeneratorsOfGroup(Centre(Q))[1]));
  G := SemidirectProduct(Group(r,s,v),D);
  return Image(IsomorphismPcGroup(G/Group(Image(Embedding(G,2),z))));
end, []);
