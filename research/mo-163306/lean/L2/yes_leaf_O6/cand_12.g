# Elementary CD base, distinct central commutator planes. Layer coordinates
# are b1,b2,b3,b, and the last three generators are z1,z2,f.
O6Mark12 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=[a[11],a[12],a[11]*a[12]];
  SetPower(c,1,a[7]*a[8]*a[10]);
  SetPower(c,2,a[7]*a[10]);
  SetConjugate(c,2,1,a[2]*a[8]*a[10]);
  SetConjugate(c,3,2,a[3]*a[10]);
  SetConjugate(c,4,1,a[4]*a[7]*a[8]);
  SetConjugate(c,4,2,a[4]*a[7]*a[8]*a[9]);
  SetConjugate(c,4,3,a[4]*a[7]*a[8]);
  SetPower(c,4,a[5]);
  SetConjugate(c,5,1,a[5]*z[1]);
  SetConjugate(c,5,3,a[5]*z[1]);
  SetConjugate(c,6,2,a[6]*z[1]*a[13]);
  SetConjugate(c,6,4,a[6]*a[10]);
  SetConjugate(c,6,5,a[6]*z[1]);
  for i in [1..3] do
    SetConjugate(c,6+i,1,a[6+i]*z[[2,2,1][i]]);
    SetConjugate(c,6+i,4,a[6+i]*z[[3,2,1][i]]);
  od;
  SetConjugate(c,8,2,a[8]*z[2]);
  SetConjugate(c,9,3,a[9]*z[3]);
  SetConjugate(c,10,4,a[10]*z[1]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,[g[1]*g[4],g[2],g[3]]];
end;
Candidate := function() return O6Mark12()[1]; end;
