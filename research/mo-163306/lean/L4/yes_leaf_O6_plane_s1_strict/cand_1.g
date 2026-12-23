# cand_1: cand_10 (O6Mark11, L3 91.43) with cocycle change [g6,g3] *= g12 (central last layer).
# Screen: invM/N 192/192 (was 128/192), G inv [192,192,384].
# Odd lift with a^2=z1; the two derived centralizers each retain
# one square direction. The layer tuple is u=(13,8,1), v=(11,9,0).
O6Mark11 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=[a[12],a[13],a[12]*a[13]];
  SetConjugate(c,2,1,a[2]*a[8]*a[9]*a[11]);
  SetConjugate(c,3,1,a[3]*a[8]*a[11]);
  SetPower(c,1,a[10]);
  SetPower(c,2,a[8]);
  SetPower(c,6,a[12]);
  SetPower(c,9,z[3]);
  SetPower(c,10,z[3]);
  for i in [1..3] do
    SetConjugate(c,7+i,i,a[7+i]*z[i]);
  od;
  SetConjugate(c,4,1,a[4]*a[8]*a[10]*a[11]);
  SetConjugate(c,4,2,a[4]*a[11]);
  SetConjugate(c,4,3,a[4]*a[8]);
  SetConjugate(c,5,1,a[5]*a[12]);
  SetConjugate(c,5,2,a[5]*a[13]);
  SetPower(c,4,a[5]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[12]);
  SetConjugate(c,6,5,a[6]*a[12]);
  SetConjugate(c,6,3,a[6]*a[12]);
  SetConjugate(c,11,4,a[11]*a[13]);
  SetConjugate(c,11,1,a[11]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,[g[1]*g[4],g[2],g[3]]];
end;
Candidate := function() return O6Mark11()[1]; end;

