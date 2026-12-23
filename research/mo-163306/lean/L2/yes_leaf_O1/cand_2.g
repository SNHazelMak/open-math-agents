# Couple the pencils by h^t=h^-1 and v1^t=v1 y1.
Candidate := function()
  local a,c,j;
  a := GeneratorsOfGroup(FreeGroup(18));
  c := SingleCollector(a,2);
  SetPower(c,1,a[6]);
  SetPower(c,3,a[9]);
  for j in [[7,1,11],[8,1,12],[11,1,15],[12,1,16],[7,2,16],[8,2,15,16],
            [7,6,15],[8,6,16],[4,3,13],[5,3,14],[13,3,17],[14,3,18],
            [9,4,17],[9,5,18],[10,4,18],[10,5,17,18],
            [3,1,9],[13,1,17],[14,1,18],[4,1,7],[4,2,12],[6,4,11]] do
    SetConjugate(c,j[1],j[2],a[j[1]]*Product(a{j{[3..Length(j)]}}));
  od;
  return GroupByRws(c);
end;
