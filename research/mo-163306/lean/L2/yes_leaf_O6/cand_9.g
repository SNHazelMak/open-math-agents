# J3 plus d with [d,t]=z1. The 4-bit layer coordinates are b1,b2,b3,d.
O6Mark9 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(14));
  c:=SingleCollector(a,2);
  z:=[a[13],a[14],a[13]*a[14]];
  SetConjugate(c,2,1,a[2]*a[9]*a[10]);
  SetConjugate(c,3,1,a[3]*a[12]);
  SetPower(c,1,a[10]);
  SetPower(c,2,a[9]);
  SetPower(c,3,a[12]);
  for i in [1..3] do
    SetPower(c,8+i,z[i]);
    SetConjugate(c,8+i,i,a[8+i]*z[i]);
  od;
  SetConjugate(c,4,1,a[4]*a[9]*a[12]);
  SetConjugate(c,4,2,a[4]*a[10]);
  SetConjugate(c,4,3,a[4]*a[9]*a[11]);
  SetConjugate(c,5,2,a[5]*a[14]);
  SetConjugate(c,5,3,a[5]*a[14]);
  SetPower(c,4,a[5]);
  SetPower(c,5,a[14]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[8]);
  SetConjugate(c,6,5,a[6]*a[8]);
  SetConjugate(c,12,4,a[12]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..14]};
  m:=Subgroup(p,Concatenation(u,[g[1]*g[5],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return O6Mark9()[1]; end;
