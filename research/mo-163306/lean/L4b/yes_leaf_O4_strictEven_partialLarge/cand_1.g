# Case-2 pc skeleton, order 8192. Klein generators move two module
# elements into the centre (x by x^2, y by v^2). Cheap invariants of
# M and N agree except |Z(N)| = 2|Z(M)|, because t^2 stays central in N.
Candidate := function()
  local g, c;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[9]);
  SetPower(c, 2, g[10]);
  SetPower(c, 3, g[4]);
  SetConjugate(c, 3, 1, g[3] * g[5]);
  SetConjugate(c, 3, 2, g[3] * g[6]);
  SetConjugate(c, 5, 3, g[5] * g[12]);
  SetConjugate(c, 6, 3, g[6] * g[13]);
  SetConjugate(c, 4, 1, g[4] * g[12]);
  SetConjugate(c, 4, 2, g[4] * g[13]);
  SetConjugate(c, 7, 1, g[7] * g[9]);
  SetConjugate(c, 8, 2, g[8] * g[11]);
  return GroupByRws(c);
end;
