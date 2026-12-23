# Reordered pc skeleton: x^2 and t^2 sit above the module, so both act
# with order 4. y moves the t-module by a central involution. Centres and
# derived orders of M and N agree; abelianization and Omega still differ.
Candidate := function()
  local g, c;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  SetConjugate(c, 7, 3, g[7] * g[8]);
  SetConjugate(c, 8, 3, g[8] * g[12]);
  SetConjugate(c, 7, 4, g[7] * g[12]);
  SetConjugate(c, 9, 1, g[9] * g[10]);
  SetConjugate(c, 10, 1, g[10] * g[13]);
  SetConjugate(c, 9, 5, g[9] * g[13]);
  SetConjugate(c, 7, 2, g[7] * g[11]);
  return GroupByRws(c);
end;
