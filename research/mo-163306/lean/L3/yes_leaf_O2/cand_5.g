# Plane CD transport m -> x -> y -> t, n -> b.
# m n x y t h | a b w1 w2 V1 V2 U1 U2 z p v e
Candidate := function()
 local a,c,p;
 a:=GeneratorsOfGroup(FreeGroup(18)); c:=SingleCollector(a,2);
 SetPower(c,1,a[11]);
 SetPower(c,3,a[13]);
 SetPower(c,4,a[10]);
 SetPower(c,5,a[6]);
 for p in [[2,1,17],[4,1,9],[4,2,11],[5,3,7],[5,1,10],[5,2,9],
           [9,1,15],[10,2,15],[7,3,16],[8,3,18],[8,5,13],[8,6,16],
           [11,4,15],[12,4,17],[13,5,16],[14,5,18]] do
  SetConjugate(c,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 return GroupByRws(c);
end;
