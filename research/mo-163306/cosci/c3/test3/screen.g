Read("cosci/c3/test3/base.g");;
profile:=function(y)
 return [Size(Centre(y)),Size(DerivedSubgroup(y)),Size(FrattiniSubgroup(y)),AbelianInvariants(y),AbelianInvariants(Centre(y)),AbelianInvariants(DerivedSubgroup(y)),Collected(List(ConjugacyClasses(y),c->[Size(c),Order(Representative(c))]))];
end;;
screen:=function(sp,i)
 local u,y,t,fn,rows,ext,pcg,ys,pr,profiles;
 u:=NullspaceMat(sp*T[i])*sp;
 rows:=select(u*R[i])*u;
 y:=[mb,nb][i];
 profiles:=[];
 for t in Tuples([0,1]*One(F),Length(rows)) do
  fn:=t*rows*fr;
  ext:=Extension(B,l,fn); pcg:=Pcgs(ext);
  ys:=Subgroup(ext,Concatenation([pcg[k+1]],List(Pcgs(y),x->MappedPcElement(x,b,pcg{[1..k]}))));
  Assert(0,Size(ys)=1024 and NilpotencyClassOfGroup(ys)=2);
  pr:=profile(ys); Add(profiles,pr);
 od;
 Print("dimensions ",Length(sp)," ",i," ",Length(rows)," count ",Length(profiles),"\n");
 Print("centre, derived, frattini ",Collected(List(profiles,x->x{[1..3]})),"\n");
 return profiles;
end;;
profiles:=[];;
for subspace in [Ib,Ih] do
 profiles:=List([1,2],i->screen(subspace,i));
 Print("common types by step ",List([1..7],j->Length(Intersection(List(profiles,a->Set(a,t->t{[1..j]}))))),"\n");
od;
QUIT;
