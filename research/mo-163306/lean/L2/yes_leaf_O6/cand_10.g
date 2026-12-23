# An odd top lift g1*t and two even lifts. Coordinates b1,b2,b3,d
# have square map (z2,z2,0,0); g1 and t move d by z2.
O6Mark10 := function()
  local a,c,p,g,u,m,n,i,z;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=[a[12],a[13],a[12]*a[13]];
  SetConjugate(c,3,1,a[3]*a[10]);
  SetConjugate(c,3,2,a[3]*a[9]);
  SetPower(c,3,a[8]*a[9]*a[11]);
  SetPower(c,8,a[13]);
  SetPower(c,9,a[13]);
  for i in [1..3] do
    SetConjugate(c,7+i,i,a[7+i]*z[i]);
  od;
  SetConjugate(c,4,1,a[4]*a[9]*a[10]*a[11]);
  SetConjugate(c,4,2,a[4]*a[9]*a[11]);
  SetConjugate(c,4,3,a[4]*a[8]*a[11]);
  SetPower(c,4,a[5]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[12]);
  SetConjugate(c,6,5,a[6]*a[12]);
  SetConjugate(c,11,4,a[11]*a[13]);
  SetConjugate(c,11,1,a[11]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,[g[1]*g[4],g[2],g[3]]];
end;
Candidate := function() return O6Mark10()[1]; end;
