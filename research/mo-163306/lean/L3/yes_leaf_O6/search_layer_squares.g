SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
BuildO6Layer := function(q1,q2,q3)
  local a,c,p,g,u,m,n,i,z,one;
  a:=GeneratorsOfGroup(FreeGroup(13));
  c:=SingleCollector(a,2);
  z:=[a[12],a[13],a[12]*a[13]];
  one:=a[1]^0;
  SetConjugate(c,2,1,a[2]*a[8]*a[9]*a[11]);
  SetConjugate(c,3,1,a[3]*a[8]*a[11]);
  SetPower(c,1,a[10]);
  SetPower(c,2,a[8]);
  SetPower(c,6,a[12]);
  SetPower(c,8,[one,z[1],z[2],z[3]][q1+1]);
  SetPower(c,9,[one,z[1],z[2],z[3]][q2+1]);
  SetPower(c,10,[one,z[1],z[2],z[3]][q3+1]);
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
  SetConjugate(c,11,4,a[11]*a[13]);
  SetConjugate(c,11,1,a[11]*a[13]);
  p:=GroupByRws(c);
  g:=Pcgs(p);
  u:=g{[6..13]};
  m:=Subgroup(p,Concatenation(u,[g[1],g[2]*g[5],g[3]]));
  n:=Subgroup(p,Concatenation(u,[g[1]*g[2]*g[3],g[4]]));
  return [p,m,n,[g[1]*g[4],g[2],g[3]]];
end;

best:=0; bestd:=fail;
for t in Tuples([0..3],3) do
  x:=BuildO6Layer(t[1],t[2],t[3]);
  v:=List([x[2],x[3],ClosureGroup(x[3],x[4][1]),ClosureGroup(x[3],x[4][2]),
    ClosureGroup(x[3],x[4][3])],EvInv);
  mm:=EvMatch(v[1],v[2]);
  gm:=(EvMatch(v[3],v[4])+EvMatch(v[3],v[5])+EvMatch(v[4],v[5]))/3;
  s:=10+45*mm+45*gm;
  if s>best then best:=s; bestd:=[t,Float(s),mm,gm,Filtered([1..14],i->v[1][i]<>v[2][i]),
    Filtered([1..14],i->Length(Set(v{[3..5]},q->q[i]))>1)]; fi;
  Print(t," ",Float(s),"\n");
od;
Print("BEST ",bestd,"\n");
QUIT;
