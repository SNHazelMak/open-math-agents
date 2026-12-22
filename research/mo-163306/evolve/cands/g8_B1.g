# Glue two copies of Y = (K : C4) x C2^2 along K x C2^2.
# The common central involutions b^2,z are [a,b],[a,c], respectively.
Candidate := function()
  local F,a,b,c,z,r,q,Q,K,g,t,act;
  F := FreeGroup(4);
  a := F.1; b := F.2; c := F.3; z := F.4;
  r := [a^4,b^4,c^2,z^2,Comm(a,z),Comm(b,z),Comm(c,z),
        Comm(a,b)/b^2,Comm(a,c)/z,Comm(b,c)];
  q := EpimorphismPGroup(F/r,2,2);
  Q := Image(q);
  K := SmallGroup(32,2);
  g := GeneratorsOfGroup(K);
  t := GroupHomomorphismByImages(K,K,g,
    [Product(g),g[2]*g[3],g[3],g[3]*g[4]*g[5],g[5]]);
  act := GroupHomomorphismByImages(Q,Group(t),
    List(GeneratorsOfGroup(Source(q)),x->Image(q,x)),[t,t,t^0,t^0]);
  return Image(IsomorphismPcGroup(SemidirectProduct(Q,act,K)));
end;
