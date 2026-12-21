# A mixed-modulus abelian module, extending the parent by a C8 factor
# while retaining the same order-four transvection on the C16^2 part.
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^8, ag[2], ag[3]]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;

# Mixed-modulus C4-kernel variant; central C8 factor is the sigma-closed balancing direction.

