# C3-free variant: P = A x| C4 with A = C8 x C8 x C8 x C4 and an order-4 automorphism
# given by random-looking exponent vectors (found by sampling; d(P)=3, class 6, |P|=8192).
Candidate := function()
  local A, ags, pcgs, expo, imgs, f, C, alpha;
  A := AbelianPcpGroup([8,8,8,4]);
  ags := GeneratorsOfGroup(A);
  pcgs := Pcgs(A);
  expo := [
    [1,0,0,1,0,1,1,1,0,0,1],
    [1,0,1,1,1,1,1,1,1,0,0],
    [1,0,0,1,1,0,0,0,1,0,0],
    [1,1,0,0,1,0,1,1,0,1,1]];
  imgs := List(expo, e -> Product(List([1..Length(pcgs)], j -> pcgs[j]^e[j])));
  f := GroupHomomorphismByImages(A, A, ags, imgs);
  C := Group((1,2,3,4));
  alpha := GroupHomomorphismByImages(C, Group(f), [(1,2,3,4)], [f]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
