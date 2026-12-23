# Noncentral T_M: [a,x]=u, [a,t]=b3, [u,t]=[b3,x]=[b3,t]=z1*z2.
# Pc order: g1, g2, x, t, e, a, u, b1, b2, b3, z1, z2, f.
cand_6Mark := function()
  local a,c,p,g,u,m,n,z;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=a[11]*a[12];
  SetPower(c,2,a[7]*a[10]*a[13]);
  SetPower(c,3,a[7]*a[8]*a[9]);
  SetPower(c,4,a[5]);
  SetPower(c,6,a[12]);
  SetPower(c,8,a[11]);
  SetPower(c,9,a[11]);
  SetConjugate(c,3,1,a[3]*a[8]*a[13]);
  SetConjugate(c,3,2,a[3]*a[7]*a[9]*a[10]);
  SetConjugate(c,4,1,a[4]*a[8]);
  SetConjugate(c,4,2,a[4]*a[13]);
  SetConjugate(c,4,3,a[4]*a[8]*a[9]);
  SetConjugate(c,5,3,a[5]*z);
  SetConjugate(c,8,1,a[8]*a[11]);
  SetConjugate(c,9,2,a[9]*a[12]);
  SetConjugate(c,6,3,a[6]*a[7]);
  SetConjugate(c,10,3,a[10]*z);
  SetConjugate(c,8,4,a[8]*a[11]);
  SetConjugate(c,9,4,a[9]*a[12]);
  SetConjugate(c,6,4,a[6]*a[10]);
  SetConjugate(c,7,4,a[7]*z);
  SetConjugate(c,10,4,a[10]*z);
  SetConjugate(c,6,5,a[6]*z);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,g{[1..3]}));
  n:=Subgroup(p,Concatenation(u,g{[3,4]}));
  return [p,m,n,[g[1],g[2],g[1]*g[2]*g[4]]];
end;
Candidate := function() return cand_6Mark()[1]; end;
