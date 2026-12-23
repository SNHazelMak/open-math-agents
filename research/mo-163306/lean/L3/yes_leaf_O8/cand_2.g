# t,a,b,l,y,k1,k2,x,u,w,t^2,e,z1,z2. D/S carries a nonsingular
# alternating component: [y,k_i]=z_i and [l,k_i]=z_(omega*i).
Candidate:=function()
 local f,g,c,r;
 f:=FreeGroup(14); g:=GeneratorsOfGroup(f); c:=SingleCollector(g,2);
 SetPower(c,1,g[11]); SetPower(c,4,g[10]);
 SetPower(c,6,g[13]*g[14]); SetPower(c,7,g[13]);
 for r in [[4,2,6],[4,3,7],[4,1,10],[5,1,8],[5,4,10],[11,5,9],
           [6,1,13],[7,1,14],[6,5,13],[7,5,14],[6,4,14],[7,4,13,14],
           [6,2,13,14],[6,3,14],[7,2,14],[7,3,13],
           [8,1,9],[9,1,12],[11,8,12],[10,2,13],[10,3,14]] do
  SetConjugate(c,r[1],r[2],g[r[1]]*Product(g{r{[3..Length(r)]}}));
 od;
 return GroupByRws(c);
end;;
