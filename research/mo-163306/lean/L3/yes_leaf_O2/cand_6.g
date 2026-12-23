# Couple [m,x] to m^2; [m,y] and [x,t] compensate the mixed triples.
# m n x y t h | a b w1 w2 V1 V2 U1 U2 z v e
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(17)); c:=SingleCollector(a,2);
 SetPower(c,1,a[11]);
 SetPower(c,3,a[13]);
 SetPower(c,4,a[10]);
 SetPower(c,5,a[6]);
 SetConjugate(c,4,1,a[4]*a[7]*a[9]);
 SetConjugate(c,5,3,a[5]*a[7]*a[11]);
 SetConjugate(c,5,2,a[5]*a[11]*a[14]);
 for p in [[2,1,16],[3,1,11],[4,2,11],[4,3,13],[5,4,10],[5,1,14],
           [6,1,17],[6,2,17],[9,1,15],[10,2,15],[7,3,15],[8,3,17],
           [8,5,13],[8,6,15],[11,4,15],[12,4,16],[13,5,15],[14,5,17]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
