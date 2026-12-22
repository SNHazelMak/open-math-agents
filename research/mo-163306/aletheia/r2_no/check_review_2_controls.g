SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

cyclicChecks := 0;;
kleinChecks := 0;;
failures := 0;;
check := function(test,label)
  if not test then failures:=failures+1; Print("FAIL ",label,"\n"); fi;
end;;
sq := g->Group(List(AsList(g),x->x^2));;
for n in [4,8,16,32,64] do
  for g in AllSmallGroups(n) do
    if not IsCyclic(g) then
      for h in Filtered(MaximalSubgroups(g),IsCyclic) do
        cyclicChecks:=cyclicChecks+1;
        check(sq(g)=sq(h),"cyclic index-two square subgroup");
      od;
    fi;
    if n<8 then continue; fi;
    for h in Filtered(NormalSubgroups(g),x->Size(x)=4 and Exponent(x)=2) do
      kleinChecks:=kleinChecks+1;
      check(Size(CommutatorSubgroup(h,g))<=2,"normal Klein-four commutator");
    od;
  od;
od;

rankData := function(g)
  local f,gens;
  f := DerivedSubgroup(g);
  gens := GeneratorsOfGroup(g);
  return List(Filtered(MaximalSubgroups(f),h->Index(f,h)=2),h->
    [h,Group(Filtered(AsList(g),x->ForAll(gens,y->Comm(x,y) in h)))]);
end;;
d := DihedralGroup(8);;
g := DirectProduct(d,d);;
a := Image(Embedding(g,1),d);;
b := Image(Embedding(g,2),d);;
r := rankData(g);;
check(SortedList(List(r,x->Index(g,x[2])))=[4,4,16] and
      Set(List(Filtered(r,x->Index(g,x[2])=4),x->x[2]))=
      Set([ClosureGroup(a,Centre(g)),ClosureGroup(b,Centre(g))]),"two recovered radicals");
j := Group(GeneratorsOfGroup(Centre(a))[1]*GeneratorsOfGroup(Centre(b))[1]);;
f := NaturalHomomorphismByNormalSubgroup(g,j);;
e := Image(f);;
w := First(b,x->Order(x)=2 and not x in Centre(b));;
u := ClosureGroup(Image(f,a),Image(f,w));;
p := DirectProduct(e,d);;
u := Image(Embedding(p,1),u);;
a := Image(Embedding(p,1),e);;
r := rankData(p);;
check(Index(u,Centre(u))=4 and not IsSubgroup(Centre(p),Centre(u)) and
      SortedList(List(r,x->Index(p,x[2])))=[4,16,64] and
      First(r,x->Index(p,x[2])=4)[1]=DerivedSubgroup(a),"unique recovered radical");

# Test Step A under its weaker, profile-only hypotheses.
b := QuaternionGroup(8);;
g := DirectProduct(d,b);;
i := Image(Embedding(g,1),d);;
j := Image(Embedding(g,2),b);;
f := NaturalHomomorphismByNormalSubgroup(g,
       Group(GeneratorsOfGroup(Centre(i))[1]*GeneratorsOfGroup(Centre(j))[1]));;
m := Image(f);;
d := Image(f,i);;
t := CyclicGroup(4);;
p := DirectProduct(m,t);;
d := Image(Embedding(p,1),d);;
m := Image(Embedding(p,1),m);;
n := ClosureGroup(d,Image(Embedding(p,2),t));;
g := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));;
k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));;
r := Filtered(AsList(k),x->IsOne(x^4));;
c := x->List([1,2],i->Number(x,y->IsOne(y^(2^i))));;
check(IdGroup(p)=[128,2162] and Size(DerivedSubgroup(m))=2 and Size(DerivedSubgroup(n))=2
      and c(m)=c(n) and Length(Set(List(g,c)))=1 and
      ClosureGroup(d,r)=k and
      Number(n,x->not x in k and IsOne(x^4))=2*Number(d,x->IsOne(x^4)),
      "nonvacuous fourth-torsion lift");

# A class-three order-256 control for the distinct-derived restriction.
# It verifies the mechanism, not the witness hypothesis M ~= N.
d := ElementaryAbelianGroup(16);;
dg := GeneratorsOfGroup(d);;
v := ElementaryAbelianGroup(4);;
vg := GeneratorsOfGroup(v);;
b := GroupHomomorphismByImages(d,d,dg,[dg[1],dg[2],dg[3]*dg[1],dg[4]*dg[2]]);;
act := GroupHomomorphismByImages(v,Group(b),vg,[b,One(b)]);;
m := SemidirectProduct(v,act,d);;
dg := List(dg,x->Image(Embedding(m,2),x));;
vg := List(vg,x->Image(Embedding(m,1),x));;
a := GroupHomomorphismByImages(m,m,Concatenation(dg,vg),
       [dg[1],dg[2]*dg[1],dg[3],dg[4]*dg[3],vg[1],vg[2]*dg[2]]);;
t := CyclicGroup(4);;
tg := GeneratorsOfGroup(t)[1];;
act := GroupHomomorphismByImages(t,Group(a),[tg],[a]);;
p := SemidirectProduct(t,act,m);;
d := Group(List(dg,x->Image(Embedding(p,2),x)));;
m := Image(Embedding(p,2),m);;
n := ClosureGroup(d,Image(Embedding(p,1),tg));;
g := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));;
pf := DerivedSubgroup(p);;
mf := DerivedSubgroup(m);;
nf := DerivedSubgroup(n);;
j := Intersection(mf,nf);;
check(Size(p)=256 and Index(p,d)=16 and AbelianInvariants(FactorGroup(p,m))=[4] and
      AbelianInvariants(FactorGroup(p,n))=[2,2] and Size(pf)=8 and Exponent(pf)=2 and
      Size(mf)=4 and Size(nf)=4 and Size(j)=2 and NilpotencyClassOfGroup(p)=3 and
      NilpotencyClassOfGroup(m)=2 and NilpotencyClassOfGroup(n)=2 and
      CommutatorSubgroup(mf,n)=j and
      ForAll(g,x->DerivedSubgroup(x)=pf and CommutatorSubgroup(pf,x)=j) and
      IdGroup(m)<>IdGroup(n),"order-eight class-three restriction");
Print("order-256 control ",[IdGroup(p),IdGroup(m),IdGroup(n),List(g,IdGroup)],"\n");
Print("cyclic index-two checks ",cyclicChecks,"; Klein-four checks ",kleinChecks,
      "; two scalar-radical controls; failures ",failures,"\n");
if failures>0 then FORCE_QUIT_GAP(1); fi;
QUIT;
