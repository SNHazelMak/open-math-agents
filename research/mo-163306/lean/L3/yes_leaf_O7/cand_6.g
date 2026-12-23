# Rewire the conjugation of pc letter 5 to match the two derived-centre actions.
Candidate:=function()
 local a,c,tr,i;
 a:=GeneratorsOfGroup(FreeGroup(13)); c:=SingleCollector(a,2);
 SetPower(c,1,a[6]); SetPower(c,3,a[9]);
 for i in [2,4,6,9] do SetPower(c,i,a[12]); od;
 for i in [5,7,8] do SetPower(c,i,a[13]); od;
 for tr in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10,11],
            [6,2,10,13],[7,1,10],[8,3,11],[9,4,11,13],[4,1,12],[6,3,12],
            [7,6,13],[9,8,13],[10,1,13],[10,3,13],[11,3,13],
            [7,2,13],[7,3,13],[8,4,13]] do
  SetConjugate(c,tr[1],tr[2],a[tr[1]]*Product(a{tr{[3..Length(tr)]}}));
 od;
 return GroupByRws(c);
end;;
