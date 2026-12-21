# Mixed-modulus extension of the parent: C4 acts by an order-four transvection on C16^2 and fixes a C8 factor.
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^4, ag[2], ag[3]]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
