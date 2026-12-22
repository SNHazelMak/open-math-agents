# Index-2 subgroup of C8 wr C2^2 (order 8192), chosen as a preimage of a maximal
# subgroup of W/Phi(W). Keeps the C2^2 regular action on the 4 base coordinates.
Candidate := function()
  local T, W, F, q, Q, maxs, K;
  T := Group((1,2)(3,4), (1,3)(2,4));
  W := WreathProduct(CyclicGroup(IsPermGroup, 8), T);
  F := FrattiniSubgroup(W);
  q := NaturalHomomorphismByNormalSubgroup(W, F);
  Q := Image(q);
  maxs := Filtered(MaximalSubgroupClassReps(Q), H -> Index(Q, H) = 2);
  K := PreImage(q, maxs[1]);
  return Image(IsomorphismPcGroup(K));
end;
