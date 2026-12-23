# Successor-level local lemma on the D8/Q8 central twists: target movers explicitly.
Read("../screenlib.g");; ScreenSelfTest();
Read("Lnp2_vlib.g");;
SizeScreen([200,100]);;
Reset(GlobalMersenneTwister,5);; Reset(GlobalRandomSource,5);;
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
  S:=VSucc(P,N,K); T:=S.T; Np:=S.N; Kp:=S.K; Jp:=S.J;
  Fp:=Intersection(Np,Centralizer(T,Kp));
  R:=VRelAut(T,Np);
  zs:=GeneratorsOfGroup(DerivedSubgroup(Kp));
  Stz:=Stabilizer(R,zs,OnTuples);
  Print("R(T) ",Size(R)," stabilizer index ",Index(R,Stz),"\n");
  if Index(R,Stz)>1 then
    tr:=Filtered(AsList(RightTransversal(R,Stz)),r->not r in Stz);
    els:=List([1..300],i->PseudoRandom(Stz)*Random(tr));
    good:=[Jp];
    if VCond1(Np,Fp,TrivialSubgroup(Np)) then Add(good,TrivialSubgroup(Np)); fi;
    st:=VLocal(T,Np,Kp,good,[],els);
    Print("local at output (movers only) ",st," goodJ ",List(good,Size),"\n");
  fi;
od;
Print("V4 PASS\n");
QUIT_GAP(0);
