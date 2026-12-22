# Order-4 unipotent C4 action on C16 x C16 x C8 (mixing the C8 into the C16 direction),
# so the C4 acts faithfully on the whole abelian module, unlike the order-2 action of the parent.
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^4, ag[2]*ag[3]^2, ag[3]]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
