# A/C has two interior F4 axes p,q. The commutator plane is diagonal in Z1+Z2.
Candidate := function()
  local a,c,j;
  a := GeneratorsOfGroup(FreeGroup(22));
  c := SingleCollector(a,2);
  SetPower(c,1,a[6]);
  SetPower(c,3,a[9]);
  for j in [[7,1,11],[8,1,12],[11,1,19],[12,1,20],[7,2,20],[8,2,19,20],
            [7,6,19],[8,6,20],[4,3,13],[5,3,14],[13,3,21],[14,3,22],
            [9,4,21],[9,5,22],[10,4,22],[10,5,21,22],
            [17,15,19,21],[18,15,20,22],[17,16,20,22],[18,16,19,20,21,22]] do
    SetConjugate(c,j[1],j[2],a[j[1]]*Product(a{j{[3..Length(j)]}}));
  od;
  return GroupByRws(c);
end;
