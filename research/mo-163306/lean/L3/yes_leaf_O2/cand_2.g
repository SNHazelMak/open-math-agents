# Pull the square of x into a new central direction r.
# m x y t h | a w1 w2 v1 v2 u1 u2 z p e r
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(16)); c:=SingleCollector(a,2);
 SetPower(c,2,a[16]);
 SetPower(c,3,a[7]);
 SetPower(c,4,a[5]);
 SetConjugate(c,4,2,a[4]*a[11]*a[10]);
 for p in [[3,1,9],[4,1,12],[3,2,12],[4,3,15],[5,2,16],[5,1,14],
           [7,1,13],[8,2,13],[6,2,15],[6,4,12],[6,5,14],
           [9,3,13],[10,3,14],[11,4,16],[12,4,14]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
