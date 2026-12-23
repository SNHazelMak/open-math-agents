# Four independent middle actions. pc letters x y t d g h f s k l m n A B.
Candidate:=function()
 local a,c,r;
 a:=GeneratorsOfGroup(FreeGroup(14)); c:=SingleCollector(a,2);
 for r in [[1,5],[3,8],[5,10],[6,9,11],[7,13],[9,13,14],[10,14],[11,14]] do
  SetPower(c,r[1],Product(a{r{[2..Length(r)]}}));
 od;
 for r in [[2,1,6],[3,1,5],[3,2,6],[4,3,7],[4,1,12],[7,1,13],
           [5,2,9,13],[5,3,10,14],[6,1,11],[6,2,9,11,13],[6,3,9,11,13,14],
           [6,5,13],[7,3,12],[7,4,13],[8,2,14],[8,4,12,13],[8,7,13],
           [9,1,13],[9,2,13,14],[9,3,14],[10,2,13,14],[10,3,14],
           [11,1,13,14],[11,2,14],[11,3,13,14],[12,3,13]] do
  SetConjugate(c,r[1],r[2],a[r[1]]*Product(a{r{[3..Length(r)]}}));
 od;
 return GroupByRws(c);
end;;
