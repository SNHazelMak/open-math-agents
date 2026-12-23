# R2, two quotient directions. Pcgs:
# m x y t h | a w1 w2 v1 v2 u1 u2 z p e
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(15));
 c:=SingleCollector(a,2);
 SetPower(c,2,a[11]);
 SetPower(c,3,a[7]);
 SetPower(c,4,a[5]);
 SetConjugate(c,4,2,a[4]*a[6]*a[7]);
 for p in [[3,1,9],[4,1,8],[5,2,12],[7,1,13],[8,2,13],[6,2,15],
           [6,4,12],[6,5,14],[9,3,13],[10,3,14],[11,4,15],[12,4,14]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
