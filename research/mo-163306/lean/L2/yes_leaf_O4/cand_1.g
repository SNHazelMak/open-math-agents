# A paired central extension of the c1/test1 cross; both [z,x] and
# [z,t] acquire the same independent new tail, as does z^2.
Candidate:=function()
 local a,c,i,tr;
 a:=GeneratorsOfGroup(FreeGroup(13));
 c:=SingleCollector(a,2);
 SetPower(c,1,a[6]); SetPower(c,3,a[9]);
 for i in [2,4,6,9] do SetPower(c,i,a[12]);od;
 SetPower(c,5,a[13]);
 for tr in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[6,2,10],[7,1,10],
            [8,3,11],[9,4,11],[4,1,12],[6,3,12]] do
   SetConjugate(c,tr[1],tr[2],a[tr[1]]*a[tr[3]]);
 od;
 SetConjugate(c,5,1,a[5]*a[11]*a[13]);
 SetConjugate(c,5,3,a[5]*a[10]*a[13]);
 return GroupByRws(c);
end;;
