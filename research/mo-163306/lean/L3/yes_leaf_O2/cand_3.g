# Identify e=p, then use [x,y]=u2 and [y,t]=w2.
# m x y t h | a w1 w2 v1 v2 u1 u2 z p
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(14)); c:=SingleCollector(a,2);
 SetPower(c,2,a[11]);
 SetPower(c,3,a[7]);
 SetPower(c,4,a[5]);
 for p in [[3,1,9],[4,1,12],[3,2,12],[4,3,8],[4,2,6],[5,2,11],[5,1,13],
           [7,1,13],[8,2,13],[6,2,14],[6,4,11],[6,5,14],
           [9,3,13],[10,3,14],[11,4,14],[12,4,13]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
