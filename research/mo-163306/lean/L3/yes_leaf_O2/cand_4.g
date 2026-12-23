# Length-three transport x -> y -> b -> t, (z,p,r) cyclic under alpha.
# m x y b t h | a w1 w2 A1 B1 A2 B2 A3 B3 z p r
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(18)); c:=SingleCollector(a,2);
 SetPower(c,2,a[12]);
 SetPower(c,3,a[14]);
 SetPower(c,4,a[8]);
 SetPower(c,5,a[6]);
 for p in [[4,1,12],[4,2,9],[5,3,11],[5,1,9],[5,2,8],
           [8,1,16],[9,2,16],[7,2,17],[7,5,14],[7,6,17],
           [10,3,18],[11,3,17],[12,4,16],[13,4,18],[14,5,17],[15,5,16]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
