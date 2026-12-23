# Add tail 15 (the square of z) to cosci/c1/test1/cand_stem.
# The isomorphism fixes z, so it extends fixing the new centre.
Candidate:=function()
 local f,g,c,r,i;
 f:=FreeGroup(13); g:=GeneratorsOfGroup(f); c:=SingleCollector(g,2);
 SetPower(c,1,g[6]); SetPower(c,3,g[9]); SetPower(c,5,g[13]);
 for i in [2,4,6,9] do SetPower(c,i,g[12]);od;
 for r in [[2,1,7],[3,1,6],[3,2,7],[4,3,8],[5,1,11],[5,3,10],
           [6,2,10],[7,1,10],[8,3,11],[9,4,11],[4,1,12],[6,3,12]] do
  SetConjugate(c,r[1],r[2],g[r[1]]*g[r[3]]);
 od;
 return GroupByRws(c);
end;;
