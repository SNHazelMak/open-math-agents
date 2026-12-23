# Mixed [x,y] direction and central adjustments to the three transport squares.
# m x y t h | a w1 w2 v1 v2 u1 u2 z p
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(14)); c:=SingleCollector(a,2);
 SetPower(c,2,a[11]*a[13]);
 SetPower(c,3,a[7]*a[14]);
 SetPower(c,4,a[5]*a[13]);
 SetConjugate(c,4,1,a[4]*a[9]*a[12]);
 SetConjugate(c,4,2,a[4]*a[6]*a[10]);
 SetConjugate(c,3,2,a[3]*a[11]*a[12]);
 SetConjugate(c,4,3,a[4]*a[7]*a[8]);
 for p in [[3,1,9],[5,2,11],[5,1,13],
           [7,1,13],[8,2,13],[6,2,14],[6,4,11],[6,5,14],
           [9,3,13],[10,3,14],[11,4,14],[12,4,13]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
