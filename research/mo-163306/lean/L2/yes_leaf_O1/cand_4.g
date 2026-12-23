# Z1=<15,16>, Z2=<15,17>, with 18 an extra central direction.
# [l,t]=z1*18 balances both commutator ranks without killing [v1,h] mod N'.
Candidate := function()
  local a,c,j;
  a := GeneratorsOfGroup(FreeGroup(18));
  c := SingleCollector(a,2);
  SetPower(c,1,a[6]);
  SetPower(c,3,a[9]);
  for j in [[7,1,11],[8,1,12],[11,1,15],[12,1,16],[7,2,16],[8,2,15,16],
            [7,6,15],[8,6,16],[4,3,13],[5,3,14],[13,3,15],[14,3,17],
            [9,4,15],[9,5,17],[10,4,17],[10,5,15,17],
            [3,1,9],[4,1,7],[5,1,8],[4,2,12],[5,2,11,12],[6,4,11],[6,5,12],
            [7,3,15],[8,3,17],[2,1,13,18],[3,2,11]] do
    SetConjugate(c,j[1],j[2],a[j[1]]*Product(a{j{[3..Length(j)]}}));
  od;
  return GroupByRws(c);
end;
