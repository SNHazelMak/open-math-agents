# Parent C16^2 x C8 with C4 acting through an order-2 unipotent automorphism; the extra
# transvection e2 -> e2*e3^4 couples the C8 factor to the C16 part, changing the abelianization and centre.
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^8*ag[3]^4, ag[2], ag[3]]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
