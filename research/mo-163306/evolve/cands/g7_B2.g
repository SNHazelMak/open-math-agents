# Order-8192 mixed-modulus semidirect product; a C4 action on the
# C16^2 part gives a high-scoring Case-2 exploratory extension.
Candidate := function()
  local g7A, g7Ag, g7Aut, g7C, g7Cg, g7Alpha;
  g7A := AbelianPcpGroup([16,16,8]);
  g7Ag := GeneratorsOfGroup(g7A);
  g7Aut := GroupHomomorphismByImages(g7A, g7A, g7Ag,
    [g7Ag[1]*g7Ag[2]^8, g7Ag[2], g7Ag[3]]);
  g7C := Group((1,2,3,4));
  g7Cg := GeneratorsOfGroup(g7C);
  g7Alpha := GroupHomomorphismByImages(g7C, Group(g7Aut), g7Cg, [g7Aut]);
  return Image(IsomorphismPcGroup(SemidirectProduct(g7C, g7Alpha, g7A)));
end;
