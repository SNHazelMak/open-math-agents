# Two order-four module generators. A central twist [b,t]=z_1
# supplies the second third-commutator direction in N.
O6Mark6 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(14));
  c:=SingleCollector(a,2);
  z:=[a[13],a[14],a[13]*a[14]];
  SetConjugate(c,2,1,a[2]*a[10]*a[11]);
  SetConjugate(c,3,2,a[3]*a[11]*a[12]);
  SetPower(c,1,a[11]);
  SetPower(c,2,a[10]*a[12]);
  SetPower(c,3,a[11]);
  for i in [1..3] do
    SetPower(c,9+i,z[i]);
    SetConjugate(c,9+i,i,a[9+i]*z[i]);
  od;
  SetConjugate(c,4,2,a[4]*a[11]);
  SetConjugate(c,5,2,a[5]*a[14]);
  SetPower(c,4,a[5]);
  SetPower(c,6,a[8]);
  SetPower(c,7,a[9]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[13]);
  SetConjugate(c,8,4,a[8]*a[9]);
  SetConjugate(c,6,5,a[6]*a[9]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..14]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return O6Mark6()[1]; end;
