# Central extension of O6Mark11 by <z>, g3^2 = z, quotient by old central g12.
# Exterior involutions vanish on every line; M^ab splits from N^ab.
# Generators: old 1..11, old 13, new z.
Candidate := function()
  local a, c;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a, 2);
  SetConjugate(c, 2, 1, a[2]*a[8]*a[9]*a[11]);
  SetConjugate(c, 3, 1, a[3]*a[8]*a[11]);
  SetPower(c, 1, a[10]);
  SetPower(c, 2, a[8]);
  SetPower(c, 3, a[13]);
  SetPower(c, 9, a[12]);
  SetPower(c, 10, a[12]);
  SetConjugate(c, 9, 2, a[9]*a[12]);
  SetConjugate(c, 10, 3, a[10]*a[12]);
  SetConjugate(c, 4, 1, a[4]*a[8]*a[10]*a[11]);
  SetConjugate(c, 4, 2, a[4]*a[11]);
  SetConjugate(c, 4, 3, a[4]*a[8]);
  SetConjugate(c, 5, 2, a[5]*a[12]);
  SetPower(c, 4, a[5]);
  SetConjugate(c, 6, 4, a[6]*a[7]);
  SetConjugate(c, 11, 4, a[11]*a[12]);
  SetConjugate(c, 11, 1, a[11]*a[12]);
  return GroupByRws(c);
end;
