Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([170,100]);

LC4rel:=function(P,N)
  local h,B;
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  B:=Stabilizer(AutomorphismGroup(P),N,function(U,a) return Image(a,U); end);
  return Kernel(ActionHomomorphism(B,AsList(Image(h)),
    function(x,a) return Image(h,Image(a,PreImagesRepresentative(h,x))); end));
end;

LC4test:=function(kind)
  local Q,N,x,y,z,qgens,ngens,acts,iq,pr,cc,tw,act,A,P,iP,S,U,R,BB,D,sB,
        quo,P0,U0,R0,gens,pg,a,psi,G,J,impl,D1,D0,E0,ev,ZZ,valid,
        lift,fix,ord,den,f;
  Q:=SmallGroup(8,3);
  if kind="mutant" then Q:=SmallGroup(27,3); fi;
  qgens:=MinimalGeneratingSet(Q);
  if kind<>"mutant" then
    qgens:=First(Tuples(Filtered(AsList(Q),x->Order(x)=2),2),u->Size(Group(u))=8);
  fi;
  x:=qgens[1]; y:=qgens[2]; z:=Comm(x,y);
  if kind="twist" or kind="inflate" then
    N:=DirectProduct(Q,CyclicGroup(2)); pr:=Projection(N,1);
    cc:=Image(Embedding(N,2),GeneratorsOfGroup(Source(Embedding(N,2)))[1]);
    ngens:=MinimalGeneratingSet(N);
    tw:=q->GroupHomomorphismByImages(N,N,ngens,
      List(ngens,n->n*cc^Position([z,One(Q)],Comm(Image(pr,n),q))));
    acts:=List(qgens,tw);
    if kind="inflate" then
      iq:=DirectProduct(Q,Q);
      qgens:=[Image(Embedding(iq,1),x)*Image(Embedding(iq,2),x),
              Image(Embedding(iq,1),y),Image(Embedding(iq,2),y)];
      Q:=Group(qgens); Add(acts,IdentityMapping(N));
    fi;
  elif kind="inner" then
    N:=SmallGroup(8,4);
    acts:=[ConjugatorAutomorphism(N,MinimalGeneratingSet(N)[1]),IdentityMapping(N)];
  else
    N:=Q; acts:=List(qgens,q->ConjugatorAutomorphism(N,q));
  fi;
  A:=AutomorphismGroup(N);
  act:=GroupHomomorphismByImages(Q,A,qgens,acts);
  if act=fail or not IsSubgroup(Kernel(act),Centre(Q)) then Error("input"); fi;
  P:=SemidirectProduct(Q,act,N); iP:=IsomorphismPcGroup(P);
  S:=Embedding(P,1)*iP; U:=Image(Embedding(P,2)*iP); P:=Image(iP);
  if not IsSubgroup(Centre(P),Centre(U)) then Error("centre input"); fi;
  D:=PreImage(S,Intersection(Image(S),ClosureGroup(U,Centralizer(P,U))));
  BB:=CommutatorSubgroup(D,Q); sB:=Image(S,BB);
  valid:=IsSubgroup(Centralizer(U,Image(S)),Intersection(U,ClosureGroup(Image(S),Centralizer(P,U))));
  if valid=(kind="mutant") then Error("implementer hypothesis"); fi;
  R:=LC4rel(P,U); gens:=GeneratorsOfGroup(R);
  fix:=ForAll(gens,f->ForAll(GeneratorsOfGroup(sB),v->Image(f,v)=v));
  if fix<>valid then Error("derived lift"); fi;
  if valid then
    quo:=NaturalHomomorphismByNormalSubgroup(P,sB); P0:=Image(quo); U0:=Image(quo,U);
    R0:=LC4rel(P0,U0);
    if Size(R)<>Size(R0) then Error("descent order"); fi;
    pg:=GeneratorsOfGroup(P);
    for f in gens do
      lift:=GroupHomomorphismByImages(P0,P0,List(pg,v->Image(quo,v)),List(pg,v->Image(quo,Image(f,v))));
      if lift=fail or not lift in R0 then Error("descent"); fi;
    od;
  fi;
  # Work in the second-coordinate image: the omitted Z(Q) is central.
  pg:=Concatenation(GeneratorsOfGroup(U),List(qgens,q->Image(S,q)));
  psi:=List(qgens,q->GroupHomomorphismByImages(P,P,pg,
    Concatenation(GeneratorsOfGroup(U),List(qgens,l->Image(S,l^q)))));
  G:=Group(Concatenation(gens,psi)); J:=Group(psi);
  a:=GroupHomomorphismByImages(Q,G,qgens,psi);
  if a=fail or Kernel(a)<>Centre(Q) then Error("lift"); fi;
  impl:=Intersection(R,ClosureGroup(J,Centralizer(G,R)));
  if not IsSubgroup(Centralizer(R,J),impl) or not IsSubgroup(impl,Centre(R)) then Error("implementers"); fi;
  if not IsTrivial(CommutatorSubgroup(CommutatorSubgroup(R,J),J)) then Error("square"); fi;
  D1:=PreImage(a,Intersection(J,ClosureGroup(R,Centralizer(G,R))));
  D0:=PreImage(a,Intersection(J,Centralizer(G,R)));
  E0:=Filtered(AsList(Q),q->ForAll(qgens,l->ForAll(gens,f->Image(f,Image(S,Comm(l,q)))=Image(S,Comm(l,q)))));
  if Set(E0)<>Set(AsList(D0)) or not IsSubgroup(D1,D0) then Error("radical"); fi;
  if valid and not IsSubgroup(D0,D) then Error("monotonicity"); fi;
  ev:=Size(Orbit(R,List(GeneratorsOfGroup(DerivedSubgroup(Q)),l->Image(S,l)),
      function(v,b) return List(v,l->Image(b,l)); end));
  ZZ:=Centre(U);
  ord:=Product(AbelianInvariants(Q),n->Number(AsList(ZZ),v->v^n=One(ZZ)));
  den:=ord*Index(U,ZZ)*Index(Q,D)*ev;
  if Size(R) mod den<>0 then Error("index bound"); fi;
  Print(kind," ",[Size(Q),Size(N),Size(D),Size(BB),valid,fix,Size(R),ev,Size(D0),Size(D1),Size(R)/den],"\n");
end;
Print("[Q,N,D,[D,Q],fixed implementers,derived lift fixed,R,orbit,D0 next,D next,slack]\n");
for LC4kind in ["inner","twist","inflate","mutant"] do LC4test(LC4kind); od;
Print("Lnc CHECK4 PASS\n");
QUIT_GAP(0);
