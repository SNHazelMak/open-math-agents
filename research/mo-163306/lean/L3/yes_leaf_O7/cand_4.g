# The central tail d occurs on both exterior squares and their commutator.
Candidate:=function()
 local a,col,l;
 a:=GeneratorsOfGroup(FreeGroup(13)); col:=SingleCollector(a,2);
 SetPower(col,1,a[8]*a[13]); SetPower(col,2,a[13]);
 SetPower(col,3,a[9]); SetPower(col,6,a[10]);
 for l in [[2,1,6,7,13],[3,1,7],[4,2,6,7,8],[4,3,6],
           [5,3,8],[5,4,12],[6,2,10,11],[6,3,11],[6,4,10],
           [7,1,10],[7,2,11],[8,3,10],[9,4,10,11],[9,5,10]] do
  SetConjugate(col,l[1],l[2],a[l[1]]*Product(a{l{[3..Length(l)]}}));
 od;
 return GroupByRws(col);
end;;
