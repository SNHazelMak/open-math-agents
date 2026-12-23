# Couple t through the middle lift. Use z_1 as t^4 to keep the
# Frattini-square rank constant even on the line whose derived rank drops.
O6Mark7 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=[a[12],a[13],a[12]*a[13]];
  SetConjugate(c,2,1,a[2]*a[9]*a[10]);
  SetConjugate(c,3,2,a[3]*a[10]*a[11]);
  SetPower(c,1,a[8]*a[10]);
  SetPower(c,2,a[9]*a[11]);
  SetPower(c,3,a[10]);
  for i in [1..3] do
    SetPower(c,8+i,z[i]);
    SetConjugate(c,8+i,i,a[8+i]*z[i]);
  od;
  SetConjugate(c,4,2,a[4]*a[10]);
  SetConjugate(c,5,2,a[5]*a[13]);
  SetPower(c,4,a[5]);
  SetPower(c,5,a[12]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[8]);
  SetConjugate(c,6,5,a[6]*a[8]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return O6Mark7()[1]; end;
