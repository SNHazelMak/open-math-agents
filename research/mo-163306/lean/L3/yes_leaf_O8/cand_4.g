# A cyclic and a plane copy inside D. Intended M=<D,a,b>, N=<D,t>.
# t a b j l m n v h k x u w j^2 t^2 e z1 z2 c lambda mu
Candidate:=function()
 local f,g,c,r;
 f:=FreeGroup(21); g:=GeneratorsOfGroup(f); c:=SingleCollector(g,2);
 SetPower(c,1,g[15]); SetPower(c,2,g[16]); SetPower(c,4,g[14]);
 for r in [[8,4,9],[9,4,20],[14,8,20],[10,5,19],[10,4,21],[7,6,21],
           [11,1,12],[12,1,16],[15,11,16],[13,2,17],[13,3,18],[11,3,19]] do
  SetConjugate(c,r[1],r[2],g[r[1]]*g[r[3]]);
 od;
 return GroupByRws(c);
end;;
