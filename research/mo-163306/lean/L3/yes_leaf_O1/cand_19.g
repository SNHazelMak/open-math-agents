# Restore rank two for k on I, avoiding Z1[1] in both [C,k] and [C,k*l].
Candidate := function()
  local a,c,j,P,normal;
  a := GeneratorsOfGroup(FreeGroup(21));
  c := SingleCollector(a,2);
  SetPower(c,1,a[6]);
  SetPower(c,3,a[10]);
  SetPower(c,7,a[16]);
  for j in [[8,1,12],[9,1,13],[12,1,16],[13,1,17],[8,2,17],[9,2,16,17],
            [8,6,16],[9,6,17],[4,3,14],[5,3,15],[14,3,18],[15,3,19],
            [10,4,18],[10,5,19],[11,4,19],[11,5,18,19],
            [3,1,10],[7,1,11,12],[7,6,16],[4,1,8],[5,1,9],[4,2,13],[5,2,12,13],[6,4,12],[6,5,13],
            [8,3,18],[9,3,19],[8,7,19],[9,7,18,19],[20,7,17],[21,7,19]] do
    SetConjugate(c,j[1],j[2],a[j[1]]*Product(a{j{[3..Length(j)]}}));
  od;
  P := GroupByRws(c);  normal := NormalClosure(P, Subgroup(P, [Comm(Pcgs(P)[6],Pcgs(P)[3])*Pcgs(P)[10]^-1]));  return Image(NaturalHomomorphismByNormalSubgroup(P,normal));
end;

