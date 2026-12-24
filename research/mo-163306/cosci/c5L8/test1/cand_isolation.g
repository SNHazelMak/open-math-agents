# Countercontrol to R2'. Rows give powers of J3(1) for x,t,y respectively.
JordanControl:=function(rows)
 local a,c,i,j,h,r,p,g,d,m,n,v;
 a:=GeneratorsOfGroup(FreeGroup(5+3*Length(rows)));
 c:=SingleCollector(a,2);
 SetPower(c,1,a[4]); SetPower(c,2,a[5]);
 for i in [1..Length(rows)] do
  h:=3*i+3;
  r:=Concatenation(rows[i],[2*rows[i][1] mod 4,2*rows[i][2] mod 4]);
  for j in [1..5] do
   if r[j] mod 2=1 then
    SetConjugate(c,h+1,j,a[h+1]*a[h+2]);
    SetConjugate(c,h,j,a[h]*a[h+1]*a[h+2]^QuoInt(r[j],2));
   elif r[j]=2 then
    SetConjugate(c,h,j,a[h]*a[h+2]);
   fi;
  od;
 od;
 p:=GroupByRws(c);g:=Pcgs(p);v:=g{[6..Length(g)]};
 d:=Subgroup(p,Concatenation([g[4]],v));
 m:=Subgroup(p,Concatenation([g[1],g[3]],v));
 n:=Subgroup(p,Concatenation([g[2],g[4]],v));
 return [p,m,n,d];
end;;
IsolationControl:=function()
 return JordanControl([[0,2,2],[1,0,0],[1,1,2],[2,1,0]]);
end;;
Candidate:=function() return IsolationControl()[1]; end;;
