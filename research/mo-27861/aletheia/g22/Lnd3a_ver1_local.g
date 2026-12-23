# Independent class-free test. Q=D10 acts on four-dimensional F5 space
# through a transvection module and its sign twist, and trivially on C5.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
LocalAudit:=function()
  local Q,V,B,M,i,j,k,l,a,d,e,act,P,T,X,Y,Z,w,U,N,C,F,J,g,sigma,s,r,
        pi,comm,valid,ns,sharp,checked,active,notinv,
        normal,good,x,y,h,t,f,D,rN,rJ,vals,st,gens,maps;
  Q:=DihedralGroup(10);
  x:=First(Elements(Q),z->Order(z)=2);
  y:=First(Elements(Q),z->Order(z)=5);
  V:=ElementaryAbelianGroup(625); B:=GeneratorsOfGroup(V);
  M:=DirectProduct(CyclicGroup(2),Q,CyclicGroup(5));
  i:=Image(Embedding(M,1),GeneratorsOfGroup(Source(Embedding(M,1)))[1]);
  j:=Image(Embedding(M,2),x); k:=Image(Embedding(M,2),y);
  l:=Image(Embedding(M,3),GeneratorsOfGroup(Source(Embedding(M,3)))[1]);
  a:=GroupHomomorphismByImages(V,V,B,List(B,Inverse));
  d:=GroupHomomorphismByImages(V,V,B,[B[1],B[2]^-1,B[3]^-1,B[4]]);
  e:=GroupHomomorphismByImages(V,V,B,[B[1],B[1]*B[2],B[3],B[3]*B[4]]);
  act:=GroupHomomorphismByImages(M,Group(a,d,e),[i,j,k,l],[a,d,e,One(a)]);
  P:=SemidirectProduct(M,act,V);
  pi:=Projection(P)*Projection(M,2);
  T:=Image(Embedding(P,1),i); X:=Image(Embedding(P,1),j);
  Y:=Image(Embedding(P,1),k); Z:=Image(Embedding(P,1),l);
  w:=List(B,v->Image(Embedding(P,2),v));
  U:=Group(X,Y); N:=Kernel(pi); C:=Center(N); F:=Centralizer(N,U); D:=DerivedSubgroup(U);
  if not IsSubgroup(Center(P),C) or Size(C)<>5 or Size(F)<>50 or
     Size(CommutatorSubgroup(D,N))=1 or Size(U)<>Size(Q) then Error("invalid base"); fi;
  gens:=Concatenation([T,X,Y,Z],w);
  sigma:=GroupHomomorphismByImages(P,P,gens,[T,T*X,Y,Z^2,w[3],w[4],w[1],w[2]]);
  comm:=function(a,b) return a*b/a/b; end;
  ns:=Elements(N);
  normal:=Filtered(NormalSubgroups(F),J->IsNormal(N,J));
  valid:=J->ForAll(ns,t-> t in F or ForAny(GeneratorsOfGroup(F),v->not comm(t,v) in J));
  good:=Filtered(normal,valid);
  r:=function(H,h)
    return Length(Set(Elements(H),b->RightCoset(C,Image(h,b)/b)));
  end;
  maps:=[];
  for f in [One(sigma),sigma] do
    for st in [w[2],w[4],w[2]*w[4],w[2]^2*w[4]*T] do
      Add(maps,f*InnerAutomorphism(P,st));
    od;
  od;
  sharp:=0; checked:=0; notinv:=0;
  for g in maps do
    if g=fail or not IsBijective(g) or not ForAll(gens,z->Image(pi,Image(g,z))=Image(pi,z))
       or ForAll(Elements(D),z->Image(g,z)=z) then Error("not a relative mover"); fi;
    active:=[];
    for h in [g,g^-1] do
      for s in Elements(U) do
        t:=Image(h,s)/s;
        if not t in F then AddSet(active,t); fi;
      od;
    od;
    if IsEmpty(active) then Error("no active displacement"); fi;
    rN:=r(N,g);
    if rN<>r(N,g^-1) then Error("inverse discrepancy N"); fi;
    for J in good do
      rJ:=r(J,g);
      if rJ<>r(J,g^-1) then Error("inverse discrepancy J"); fi;
      if not ForAll(Elements(J),z->Image(g,z) in J) then notinv:=notinv+1; fi;
      if rJ>=rN then Error("strictness fails"); fi;
      for t in active do
        vals:=Length(Set(Elements(J),z->comm(t,z)));
        if vals>rJ then Error("upper bound fails"); fi;
        if vals=rJ and vals>1 then sharp:=sharp+1; fi;
        checked:=checked+1;
      od;
    od;
  od;
  Print("|P|=",Size(P)," |N|=",Size(N)," |C|=",Size(C)," |F|=",Size(F),
        " J sizes=",List(good,Size)," movers=",Length(maps)," tests=",checked,
        " sharp>1=",sharp," gJ!=J=",notinv,"\n");
  if sharp=0 or notinv=0 then Error("weak control"); fi;
end;;
LocalAudit();
Print("LOCAL PASS\n");
QUIT_GAP(0);
