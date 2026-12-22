# Semidirect product A x| C4 with A = C16 x C16 x C4 and d(P)=3: t maps a1 -> a1*a3, so [A,t]A^2
# contains a3 and A/[A,t]A^2 has rank 2 (the Frattini-type quotient differs from the parent's).
Candidate := function()
  local A, ag, aut, C, cg, alpha;
  A := AbelianPcpGroup([16,16,4]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1]*ag[3], ag[2], ag[3]]);
  C := Group((1,2,3,4));
  cg := GeneratorsOfGroup(C);
  alpha := GroupHomomorphismByImages(C, Group(aut), cg, [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
