# Nilpotent fold of a central extension of the parent: the new commutator [c, x] = a^8
# sits in the existing C16 direction, so |P| stays 8192 and |P'| = 32.
Candidate := function()
  local A, ag, aut, C, alpha;
  A := AbelianPcpGroup([16, 16, 8]);
  ag := GeneratorsOfGroup(A);
  aut := GroupHomomorphismByImages(A, A, ag,
    [ag[1] * ag[2]^4, ag[2] * ag[3]^2, ag[3] * ag[1]^8]);
  C := Group((1, 2, 3, 4));
  alpha := GroupHomomorphismByImages(C, Group(aut), [(1, 2, 3, 4)], [aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(C, alpha, A)));
end;
