# Constructed nonvacuous inputs: P = N x|_alpha Q with alpha through Q/Z(Q),
# acting by central automorphisms n -> n*lambda(n), lambda in Hom(N,Z(N)) killing Z(N).
Read("../screenlib.g");; ScreenSelfTest();
Read("Lnp2_vlib.g");;
SizeScreen([200,100]);;
Reset(GlobalMersenneTwister,27861);; Reset(GlobalRandomSource,27861);;
tot:=rec(inputs:=0,withMover:=0,tests:=0,badtests:=0,badstrict:=0);
Run := function(Q,N,ntries)
  local p,xy,Z,lams,cand,lam,a,tries,i,j,b1,b2,acts,hom,P,iso,S,U,K,F,js,st,seen,key,gq;
  p:=PrimePGroup(Q);
  Z:=Centre(N);
  lams:=Filtered(AllHomomorphisms(N,Z),l->ForAll(GeneratorsOfGroup(Z),z->Image(l,z)=One(N)));
  cand:=[];
  for lam in lams do
    a:=GroupHomomorphismByImages(N,N,GeneratorsOfGroup(N),List(GeneratorsOfGroup(N),x->x*Image(lam,x)));
    if a<>fail and IsBijective(a) and IsOne(a^p) then Add(cand,a); fi;
  od;
  cand:=Set(cand);
  xy:=MinimalGeneratingSet(Q);
  if Length(xy)<>2 then Error("gens"); fi;
  seen:=[]; tries:=0; i:=0;
  while tries<ntries and i<20*ntries do
    i:=i+1;
    b1:=Random(cand); b2:=Random(cand);
    if b1*b2<>b2*b1 then continue; fi;
    key:=[b1,b2]; if key in seen then continue; fi; Add(seen,key);
    hom:=GroupHomomorphismByImages(Q,Group(Concatenation([b1,b2],[IdentityMapping(N)])),xy,[b1,b2]);
    if hom=fail or not IsSubgroup(Kernel(hom),Centre(Q)) then continue; fi;
    tries:=tries+1;
    P:=SemidirectProduct(Q,hom,N); iso:=IsomorphismPcGroup(P);
    K:=Image(Embedding(P,1)*iso); U:=Image(Embedding(P,2)*iso); P:=Image(iso);
    if not IsSubgroup(Centre(P),Centre(U)) then Error("centre"); fi;
    F:=Intersection(U,Centralizer(P,K));
    js:=VJs(U,F);
    st:=VLocal(P,U,K,js[1],js[2],4000);
    tot.inputs:=tot.inputs+1;
    if st.movers>0 then tot.withMover:=tot.withMover+1; fi;
    tot.tests:=tot.tests+st.tests; tot.badtests:=tot.badtests+st.badtests;
    tot.badstrict:=tot.badstrict+st.badstrictfail;
    Print([IdGroup(Q),IdGroup(N),Size(F),Length(js[1]),Length(js[2]),st],"\n");
  od;
end;
D8:=SmallGroup(8,3);; Q8:=SmallGroup(8,4);;
E27:=SmallGroup(27,3);; M27:=SmallGroup(27,4);;
for Q in [D8,Q8] do
  for N in [DirectProduct(D8,CyclicGroup(2)),DirectProduct(Q8,CyclicGroup(2)),
            DirectProduct(D8,CyclicGroup(4)),DirectProduct(D8,CyclicGroup(2),CyclicGroup(2)),
            SmallGroup(32,49),SmallGroup(32,27),DirectProduct(SymmetricGroup(3),CyclicGroup(2),CyclicGroup(2))] do
    if IsPermGroup(N) then N:=Image(IsomorphismPcGroup(N)); fi;
    Run(Q,N,12);
  od;
od;
for Q in [E27,M27] do
  for N in [DirectProduct(E27,CyclicGroup(3)),DirectProduct(M27,CyclicGroup(3))] do
    Run(Q,N,6);
  od;
od;
Print("V2 PASS ",tot,"\n");
QUIT_GAP(0);
