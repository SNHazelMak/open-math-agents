# Mutation of g8_B1: amalgam-style glue of two copies over L, with c^2 = v^2 (c no longer an involution,
# glued into a central-product-like square) and K = SmallGroup(32,9), twist g2 -> g2*g4*g5.
# Proxy: all three G's have equal element-order counts [1,95,672,256].
Candidate := function()
  local F,a,b,c,v,r,q,Q,K,g,t,act,S,e,f,h,L,M,N;
  F := FreeGroup(4);
  a := F.1; b := F.2; c := F.3; v := F.4;
  r := [a^4,b^4,c^2/v^2,c^4,v^4,Comm(a,v),Comm(b,v),Comm(c,v),
        Comm(a,b)/v^2,Comm(a,c)/b^2,Comm(b,c)];
  q := EpimorphismPGroup(F/r,2,2);
  Q := Image(q);
  K := SmallGroup(32,9);
  g := GeneratorsOfGroup(K);
  t := GroupHomomorphismByImages(K,K,g,
    [g[1],g[2]*g[4]*g[5],g[3],g[4],g[5]]);
  act := GroupHomomorphismByImages(Q,Group(t),
    List(GeneratorsOfGroup(Source(q)),x->Image(q,x)),[t,t,t^0,t^0]);
  S := SemidirectProduct(Q,act,K);
  e := Embedding(S,1); f := Embedding(S,2);
  h := List(GeneratorsOfGroup(Source(q)),x->Image(e,Image(q,x)));
  L := Group(Concatenation([h[4]*Image(f,g[1]),h[4]^2],
    List(g{[2..5]},x->Image(f,x))));
  M := ClosureGroup(ClosureGroup(L,h[2]),h[3]);
  N := ClosureGroup(ClosureGroup(L,h[1]),h[2]^2);
  return Image(IsomorphismPcGroup(ClosureGroup(M,N)));
end;

