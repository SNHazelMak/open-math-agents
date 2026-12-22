# Equalised invariant: P/N = C2^2 acts faithfully on the abelian base [16,16,8] via two commuting
# involutive automorphisms, so every nontrivial element of P/N has the same nontrivial action on the base.
Candidate := function()
  local A, ag, t1, t2, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  t1 := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^8, ag[2], ag[3]]);
  t2 := GroupHomomorphismByImages(A, A, ag,
    [ag[1], ag[2]*ag[3]^4, ag[3]]);
  C := Group((1,2), (3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(t1, t2), cg, [t1, t2]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
