# Boundary example for steps 3-5 of the central index-two proof.
Candidate:=function()
 local F,a,c,tr;
 F:=FreeGroup(11);
 a:=GeneratorsOfGroup(F);
 # x y t d z w h f s p q, with w=x^2, s=t^2
 c:=SingleCollector(a,2);
 SetPower(c,1,a[6]); SetPower(c,3,a[9]);
 for tr in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10],
            [6,2,10],[7,1,10],[8,3,11],[9,4,11]] do
  SetConjugate(c,tr[1],tr[2],a[tr[1]]*a[tr[3]]);
 od;
 return GroupByRws(c);
end;;
