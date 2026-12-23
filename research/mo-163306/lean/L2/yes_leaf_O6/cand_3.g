# Balance the derived orders using SG(64,45), with |X'|/|Y'| = 4.
O6Mark3 := function()
  local a,c,q,g,x,u,h,p,e,f,m,n,t,k,v;
  a:=GeneratorsOfGroup(FreeGroup(8));
  c:=SingleCollector(a,2);
  SetConjugate(c,2,1,a[2]*a[4]*a[6]);
  SetConjugate(c,3,1,a[3]*a[5]*a[6]);
  SetConjugate(c,3,2,a[3]*a[4]*a[5]);
  SetPower(c,1,a[6]); SetPower(c,2,a[4]); SetPower(c,3,a[5]);
  SetPower(c,4,a[7]*a[8]); SetPower(c,5,a[7]); SetPower(c,6,a[8]);
  SetConjugate(c,4,1,a[4]*a[7]);
  SetConjugate(c,5,2,a[5]*a[8]);
  SetConjugate(c,6,3,a[6]*a[7]*a[8]);
  q:=GroupByRws(c);
  x:=SmallGroup(64,45);
  u:=First(NormalSubgroups(x),s->Size(s)=16 and AbelianInvariants(x/s)=[4]
      and AbelianInvariants(s)=[2,8] and IsSubset(s,Omega(Centre(x),2,1)));
  t:=First(GeneratorsOfGroup(x),r->not r^2 in u);
  p:=DirectProduct(q,x);
  e:=Embedding(p,1); f:=Embedding(p,2);
  g:=List(Pcgs(q),r->Image(e,r));
  h:=Image(f,t);
  v:=Concatenation(g{[4..8]},GeneratorsOfGroup(Image(f,u)));
  m:=Subgroup(p,Concatenation(v,[g[1]*h^2,g[2],g[3]]));
  n:=Subgroup(p,Concatenation(v,[g[1]*g[2]*g[3],h]));
  return [p,m,n,g{[1..3]}];
end;
Candidate := function() return O6Mark3()[1]; end;
