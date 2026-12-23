# O5 transport: move the g6 cost from the N-only g5 action to the
# symmetric g2 action, so it cancels on g2*g5; add an exterior g3/g4
# shear to the N-overgroup direction.
O5Cand12 := function()
  local a,c,p,g,z;
  a:=GeneratorsOfGroup(FreeGroup(13)); c:=SingleCollector(a,2);
  z:=[a[12],a[13],a[12]*a[13]];
  SetConjugate(c,2,1,a[2]*a[8]*a[9]*a[11]);
  SetConjugate(c,3,1,a[3]*a[8]*a[11]);
  SetPower(c,1,a[10]); SetPower(c,2,a[8]);
  SetPower(c,6,a[12]); SetPower(c,9,z[3]); SetPower(c,10,z[3]);
  for z in [1..3] do
    SetConjugate(c,7+z,z,a[7+z]*[a[12],a[13],a[12]*a[13]][z]);
  od;
  SetConjugate(c,4,1,a[4]*a[8]*a[10]*a[11]);
  SetConjugate(c,4,2,a[4]*a[11]); SetConjugate(c,4,3,a[4]*a[8]*a[13]);
  SetConjugate(c,5,1,a[5]*a[12]);
  SetConjugate(c,5,2,a[5]*a[13]);
  SetPower(c,4,a[5]);
  SetConjugate(c,6,2,a[6]*a[12]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[12]); SetConjugate(c,6,5,a[6]*a[12]);
  SetConjugate(c,11,4,a[11]*a[13]);
  SetConjugate(c,11,1,a[11]*a[13]);
  p:=GroupByRws(c); g:=Pcgs(p);
  return [p,
    Subgroup(p,Concatenation(g{[6..13]},[g[1],g[2]*g[5],g[3]])),
    Subgroup(p,Concatenation(g{[6..13]},[g[1]*g[2]*g[3],g[4]])),
    [g[1]*g[4],g[2],g[3]]];
end;
Candidate := function() return O5Cand12()[1]; end;
