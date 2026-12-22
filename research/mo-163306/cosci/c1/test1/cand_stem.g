# Lift determined by fixed-isomorphism tail mask 36908, with kernel <r>.
Candidate:=function()
 local F,a,c,tr,i;
 F:=FreeGroup(12);
 a:=GeneratorsOfGroup(F);
 # x y t d z w h f s p q r
 c:=SingleCollector(a,2);
 SetPower(c,1,a[6]); SetPower(c,3,a[9]);
 for i in [2,4,6,9] do SetPower(c,i,a[12]); od;
 for tr in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10],
            [6,2,10],[7,1,10],[8,3,11],[9,4,11],[4,1,12],[6,3,12]] do
  SetConjugate(c,tr[1],tr[2],a[tr[1]]*a[tr[3]]);
 od;
 return GroupByRws(c);
end;;
