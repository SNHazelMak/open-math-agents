# t,a,b,y,k1,k2,x,u,w,t^2,e,z1,z2. M=<D,a*t^2,b>, N=<D,t>.
# The plane rotates (a,b), (k1,k2), (z1,z2) simultaneously.
Candidate:=function()
 local f,g,c,r;
 f:=FreeGroup(13); g:=GeneratorsOfGroup(f); c:=SingleCollector(g,2);
 SetPower(c,1,g[10]); SetPower(c,4,g[9]);
 for r in [[4,2,5],[4,3,6],[4,1,9],[5,1,12],[6,1,13],[5,4,12],[6,4,13],
           [7,1,8],[8,1,11],[10,7,11],[9,2,12],[9,3,13]] do
  SetConjugate(c,r[1],r[2],g[r[1]]*g[r[3]]);
 od;
 return GroupByRws(c);
end;;
