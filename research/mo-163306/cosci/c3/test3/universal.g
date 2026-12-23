Read("cosci/c3/test3/base.g");;
pd:=DerivedSubgroup(B);; ph:=FrattiniSubgroup(B);; md:=DerivedSubgroup(mb);; nd:=DerivedSubgroup(nb);; db:=Image(q,D);;
Assert(0,ph=Centre(nb) and ph=Centre(B) and IsElementaryAbelian(ph));
Print("parent derived factorizations MN ",Size(ClosureGroup(md,nd))," [D,P] ",Size(CommutatorSubgroup(db,B))," [N,P] ",Size(CommutatorSubgroup(nb,B)),"\n");
gensB:=Concatenation(MinimalGeneratingSet(db),MinimalGeneratingSet(mb),MinimalGeneratingSet(nb));;
gb:=[];; curr:=ph;;
for x in gensB do if not x in curr then Add(gb,x); curr:=ClosureGroup(curr,x); fi; od;
Assert(0,curr=B and Length(gb)=5 and gb[5] in nb and ForAll(gb{[1..4]},x->x in mb));
Print("basis ",gb," squares ",List(gb,x->x^2)," comms ",List(gb,x->List(gb,y->Comm(x,y))),"\n");
Print("centers ",Centre(mb)," ",Centre(nb)," derived ",pd,"\n");
ww:=Pcgs(pd);; is:=IdentityMat(25,F);;
ku:=function(x,i)
 return ExponentsOfPcElement(ww,x)*One(F)*is{[5*i-4..5*i]};
end;;
eqs:=[];;
for i in [1..5] do
 for j in [1..5] do
  for z in [1..5] do
   Add(eqs,ku(Comm(gb[i],gb[j]),z)+ku(Comm(gb[j],gb[z]),i)+ku(Comm(gb[z],gb[i]),j));
  od;
 od;
od;
for i in [1..4] do
 Add(eqs,ku(gb[i]^2,i));
 for j in [1..4] do
  Add(eqs,ku(gb[i]^2,j)+ku(gb[j]^2,i)+ku(Comm(gb[i],gb[j]),i)+ku(Comm(gb[i],gb[j]),j));
 od;
od;
univ:=NullspaceMat(TransposedMat(eqs));;
Print("upper bound on universal triple space ",Length(univ),"\n");
liftH:=NaturalHomomorphismByNormalSubgroup(B,ph);;
vMat:=List(gb,x->ExponentsOfPcElement(Pcgs(Image(liftH)),Image(liftH,x))*One(F));;
vc:=x->SolutionMat(vMat,ExponentsOfPcElement(Pcgs(Image(liftH)),Image(liftH,x))*One(F));;
tensorMat:=g->univ*TransposedMat(List(Cartesian(g,g,g),v->vc(v[3])*List([1..5],i->ku(Comm(v[1],v[2]),i))));;
Uts:=List(S,tensorMat);;
Print("universal B M N G D ranks ",List(Uts,RankMat),"\n");
Assert(0,RankMat(Concatenation(Uts[1],ts[1]))=Length(univ));
QUIT;
