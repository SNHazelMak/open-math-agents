# O6Mark11 with g3^2 = g12. Cuts the g3-line excess from 192 to 64.
# Kernel abelianisation stays matched; exterior involutions remain on one line.
Candidate := function()
  local a, c;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2);
  SetConjugate(c, 2, 1, a[2]*a[8]*a[9]*a[11]);
  SetConjugate(c, 3, 1, a[3]*a[8]*a[11]);
  SetPower(c, 1, a[10]);
  SetPower(c, 2, a[8]);
  SetPower(c, 3, a[12]);
  SetPower(c, 6, a[12]);
  SetPower(c, 9, a[12]*a[13]);
  SetPower(c, 10, a[12]*a[13]);
  SetConjugate(c, 8, 1, a[8]*a[12]);
  SetConjugate(c, 9, 2, a[9]*a[13]);
  SetConjugate(c, 10, 3, a[10]*a[12]*a[13]);
  SetConjugate(c, 4, 1, a[4]*a[8]*a[10]*a[11]);
  SetConjugate(c, 4, 2, a[4]*a[11]);
  SetConjugate(c, 4, 3, a[4]*a[8]);
  SetConjugate(c, 5, 1, a[5]*a[12]);
  SetConjugate(c, 5, 2, a[5]*a[13]);
  SetPower(c, 4, a[5]);
  SetConjugate(c, 6, 4, a[6]*a[7]);
  SetConjugate(c, 7, 4, a[7]*a[12]);
  SetConjugate(c, 6, 5, a[6]*a[12]);
  SetConjugate(c, 11, 4, a[11]*a[13]);
  SetConjugate(c, 11, 1, a[11]*a[13]);
  return GroupByRws(c);
end;
