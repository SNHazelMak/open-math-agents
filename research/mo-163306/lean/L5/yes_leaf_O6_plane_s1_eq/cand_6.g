# E4c, marked roots including 1: [256, 256, 384, 384, 384].
# Pc order: g1,g2,g3,x,t,e,a,b1,b2,b,b3,u,z1,z2.
cand_6Mark := function()
  local a,c,p,g,u,m,n;
  a:=GeneratorsOfGroup(FreeGroup(14));
  c:=SingleCollector(a,2);
  SetPower(c,1,a[9]*a[10]*a[11]);
  SetPower(c,3,a[8]);
  SetPower(c,4,a[8]);
  SetPower(c,5,a[6]);
  SetPower(c,8,a[13]*a[14]);
  SetConjugate(c,8,1,a[8]*a[13]);
  SetPower(c,9,a[14]);
  SetConjugate(c,9,2,a[9]*a[14]);
  SetPower(c,7,a[14]);
  SetConjugate(c,7,4,a[7]*a[13]*a[14]);
  SetConjugate(c,7,5,a[7]*a[12]);
  SetConjugate(c,7,6,a[7]*a[13]);
  SetPower(c,10,a[13]*a[14]);
  SetConjugate(c,10,4,a[10]*a[13]);
  SetConjugate(c,10,5,a[10]*a[14]);
  SetPower(c,11,a[13]);
  SetConjugate(c,11,3,a[11]*a[13]*a[14]);
  SetConjugate(c,12,5,a[12]*a[13]);
  SetConjugate(c,2,1,a[2]*a[9]);
  SetConjugate(c,3,1,a[3]*a[8]*a[11]);
  SetConjugate(c,4,1,a[4]*a[8]*a[10]*a[12]);
  SetConjugate(c,5,1,a[5]*a[7]*a[12]);
  SetConjugate(c,6,1,a[6]*a[12]*a[13]*a[14]);
  SetConjugate(c,5,3,a[5]*a[12]);
  SetConjugate(c,6,3,a[6]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[7..14]};
  m:=Subgroup(p,Concatenation(u,g{[1..4]}));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4],g[5]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return cand_6Mark()[1]; end;
