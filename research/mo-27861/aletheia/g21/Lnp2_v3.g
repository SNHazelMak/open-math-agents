# Successor-level test of the local lemma (2) on the central twists over D8 and Q8.
Read("../screenlib.g");; ScreenSelfTest();
Read("Lnp2_vlib.g");;
SizeScreen([200,100]);;
Reset(GlobalMersenneTwister,4);; Reset(GlobalRandomSource,4);;
Twist := function(Q)
  local xy,N,t,ng,acts,a,P,iso,K,U;
  xy:=MinimalGeneratingSet(Q);
  N:=DirectProduct(Q,CyclicGroup(2));
  ng:=List(xy,x->Image(Embedding(N,1),x));
  t:=Image(Embedding(N,2),GeneratorsOfGroup(Source(Embedding(N,2)))[1]);
  Add(ng,t);
  acts:=List([1,2],i->GroupHomomorphismByImages(N,N,ng,
           List([1..3],j->ng[j]*t^([ [0,1,0],[1,0,0] ][i][j]))));
  a:=GroupHomomorphismByImages(Q,Group(acts),xy,acts);
  P:=SemidirectProduct(Q,a,N); iso:=IsomorphismPcGroup(P);
  K:=Image(Embedding(P,1)*iso); U:=Image(Embedding(P,2)*iso);
  return [Image(iso),U,K];
end;
for Q in [SmallGroup(8,3),SmallGroup(8,4)] do
  XX:=Twist(Q); P:=XX[1]; N:=XX[2]; K:=XX[3];
  F:=Intersection(N,Centralizer(P,K));
  Print("input ",[Size(P),Size(N),Size(F),IsSubgroup(Centre(P),Centre(N)),IsSubgroup(Centre(P),DerivedSubgroup(K))],"\n");
  S:=VSucc(P,N,K); T:=S.T; Np:=S.N; Kp:=S.K; Jp:=S.J;
  Fp:=Intersection(Np,Centralizer(T,Kp));
  Print("output ",[Size(T),Size(Np),Size(Jp),Size(Fp),IsSubgroup(Centre(T),Centre(Np)),
        IsSubgroup(Centre(T),DerivedSubgroup(Kp)),VCond1(Np,Fp,Jp)],"\n");
  if not VCond1(Np,Fp,Jp) then Error("(1) at output"); fi;
  st:=VLocal(T,Np,Kp,[Jp,TrivialSubgroup(Np)]{Filtered([1,2],i->i=1 or VCond1(Np,Fp,TrivialSubgroup(Np)))},[],400);
  Print("local at output ",st,"\n");
od;
Print("V3 PASS\n");
QUIT_GAP(0);
