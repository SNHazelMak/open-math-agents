# Parent B0 with an extra order-2 automorphism mixing the C8 factor into the C16 part,
# keeping the C4 action of order 2 on A = C16 x C16 x C8 (|P| = 8192).
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[2]^8, ag[2], ag[3]*ag[2]^8]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
