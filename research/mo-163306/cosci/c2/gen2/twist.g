SizeScreen([4000,24]);
LoadPackage("smallgrp");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
# Test of the central-twist absorption mechanism on the 95.71 near-miss g9_A1:
# for each central involution u of P in D, form Phat = P o_u C4 and compare Ghat_v, Mhat, Nhat.
Inv:=function(G) local Z,D; Z:=Centre(G); D:=DerivedSubgroup(G);
  return [AbelianInvariants(G),AbelianInvariants(Z),List(LowerCentralSeries(G),Size),Exponent(G),
   AbelianInvariants(FrattiniSubgroup(G)),Size(Omega(G,2,1)),Size(Agemo(G,2,1)),AbelianInvariants(Centralizer(G,D)),
   Collected(List(ConjugacyClasses(G),c->[Order(Representative(c)),Size(c)]))]; end;;
P:=Candidate();; f:=Pcgs(P);;
N:=Subgroup(P,f{[3..10]});;
M:=Subgroup(P,[f[1]*f[9],f[2],f[3]*f[4]*f[9],f[5]*f[9],f[6],f[7],f[8],f[10]]);;
D:=Intersection(M,N);;
Print("check ",Size(P)," ",AbelianInvariants(P/M)," ",AbelianInvariants(P/N)," ",Index(P,D),"\n");
Gs:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));;
Print("G invariants equal pairs: ",List([[1,2],[1,3],[2,3]],p->Inv(Gs[p[1]])=Inv(Gs[p[2]])),"\n");
for i in [1..3] do Print("G",i," Omega ",Size(Omega(Gs[i],2,1))," Z ",AbelianInvariants(Centre(Gs[i])),"\n"); od;
us:=Filtered(Elements(Omega(Centre(P),2,1)),x->x<>One(P) and x in D);;
Print("central involutions in D: ",Length(us),"\n");
for u in us do
  C4:=CyclicGroup(IsPcGroup,4);; W:=DirectProduct(P,C4);;
  e1:=Embedding(W,1);; e2:=Embedding(W,2);; c:=Image(e2,C4.1);;
  c:=First(Elements(Image(e2)),x->Order(x)=4);;
  Q:=NaturalHomomorphismByNormalSubgroup(W,Subgroup(W,[Image(e1,u)*c^2]));;
  lift:=X->Image(Q,ClosureGroup(Image(e1,X),c));;
  Gh:=List(Gs,lift);; Mh:=lift(M);; Nh:=lift(N);;
  iv:=List(Gh,Inv);;
  Print("u ",u," Ghat inv eq ",[iv[1]=iv[2],iv[1]=iv[3],iv[2]=iv[3]]," Mhat~Nhat inv ",Inv(Mh)=Inv(Nh),"\n");
od;
QUIT;

