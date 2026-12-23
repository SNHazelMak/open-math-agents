# A triangle of transvections and a length-three Jordan block.
O6Mark1 := function()
  local a,c,p,g,u,m,n;
  a := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(a,2);
  SetConjugate(c,2,1,a[2]*a[11]);
  SetConjugate(c,3,1,a[3]*a[10]);
  SetConjugate(c,3,2,a[3]*a[9]);
  SetConjugate(c,9,1,a[9]*a[12]);
  SetConjugate(c,10,2,a[10]*a[13]);
  SetConjugate(c,11,3,a[11]*a[12]*a[13]);
  SetPower(c,4,a[5]);
  SetConjugate(c,6,4,a[6]*a[7]);
  SetConjugate(c,7,4,a[7]*a[8]);
  SetConjugate(c,6,5,a[6]*a[8]);
  p := GroupByRws(c);
  g := Pcgs(p);
  u := g{[6..13]};
  m := Subgroup(p,Concatenation(u,[g[1]*g[5],g[2],g[3]]));
  n := Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return O6Mark1()[1]; end;
