# O6 joint deformation. Top a,b,c,t,e; middle T,f,r,s,p,q; centre z1,z2.
L9Strict5 := function()
  local a,col,z,A,L,v,i,j,k,tail,g,p,m,n,u;
  a:=GeneratorsOfGroup(FreeGroup(13));
  col:=SingleCollector(a,2);
  z:=[a[1]^0,a[12],a[13],a[12]*a[13]];
  A:=[[0,0,1,0,0,2],[2,0,0,2,0,0],[3,0,0,0,3,0],[0,1,0,0,0,2],[1,0,0,0,0,2]];
  L:=[3,0,3,3,0,3];
  v:=[18,2,128,1,2,16,36,34,16,36,10,0,42,14,48];
  tail:=x->Product(Filtered([1..8],i->QuoInt(x,2^(i-1)) mod 2=1),i->a[5+i],z[1]);
  k:=5;
  for i in [1..5] do
    if v[i]<>0 then SetPower(col,i,tail(v[i])); fi;
    for j in [i+1..5] do
      k:=k+1;
      if v[k]<>0 then SetConjugate(col,j,i,a[j]*tail(v[k])); fi;
    od;
    for j in [1..6] do
      if A[i][j]<>0 then SetConjugate(col,5+j,i,a[5+j]*z[1+A[i][j]]); fi;
    od;
  od;
  for j in [1..6] do
    if L[j]<>0 then SetPower(col,5+j,z[1+L[j]]); fi;
  od;
  if not IsConfluent(col) then Error("pc overlap"); fi;
  p:=GroupByRws(col);
  g:=Pcgs(p);
  u:=Concatenation([g[5]],g{[7..13]});
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[6],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate:=function() return L9Strict5()[1]; end;
