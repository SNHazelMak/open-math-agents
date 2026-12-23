# Search for nonvacuous instances of the local lemma: central-shear actions of D8/Q8 on
# N = D8xD8, D8xQ8, Q8xQ8, D8xD8xC2; movers sampled from non-stabilizer cosets.
Read("../screenlib.g");; ScreenSelfTest();
Read("Lnp2_vlib.g");;
SizeScreen([200,100]);;
Reset(GlobalMersenneTwister,77);; Reset(GlobalRandomSource,77);;
tot:=rec(inputs:=0,goodJ:=0,withMover:=0,nonvac:=0,tests:=0,badstrict:=0,badtests:=0);
Run := function(Q,N,ntries)
  local p,xy,Z,lams,cand,lam,a,tries,i,b1,b2,hom,P,iso,K,U,F,js,st,R,zs,Stz,tr,els,seen;
  p:=PrimePGroup(Q);
  Z:=Centre(N);
  lams:=Filtered(AllHomomorphisms(N,Z),l->ForAll(GeneratorsOfGroup(Z),z->Image(l,z)=One(N)));
  cand:=[];
  for lam in lams do
    a:=GroupHomomorphismByImages(N,N,GeneratorsOfGroup(N),List(GeneratorsOfGroup(N),x->x*Image(lam,x)));
    if a<>fail and IsBijective(a) and IsOne(a^p) then Add(cand,a); fi;
  od;
  xy:=MinimalGeneratingSet(Q);
  tries:=0; i:=0; seen:=[];
  while tries<ntries and i<50*ntries do
    i:=i+1;
    b1:=Random(cand); b2:=Random(cand);
    if b1*b2<>b2*b1 or [b1,b2] in seen then continue; fi;
    Add(seen,[b1,b2]);
    hom:=GroupHomomorphismByImages(Q,Group(Concatenation([b1,b2],[IdentityMapping(N)])),xy,[b1,b2]);
    if hom=fail or not IsSubgroup(Kernel(hom),Centre(Q)) then continue; fi;
    P:=SemidirectProduct(Q,hom,N); iso:=IsomorphismPcGroup(P);
    K:=Image(Embedding(P,1)*iso); U:=Image(Embedding(P,2)*iso); P:=Image(iso);
    if not IsSubgroup(Centre(P),Centre(U)) then continue; fi;
    F:=Intersection(U,Centralizer(P,K));
    js:=VJs(U,F);
    tries:=tries+1; tot.inputs:=tot.inputs+1;
    if js[1]=[] then continue; fi;
    tot.goodJ:=tot.goodJ+1;
    R:=VRelAut(P,U);
    zs:=GeneratorsOfGroup(DerivedSubgroup(K));
    Stz:=Stabilizer(R,zs,OnTuples);
    if Index(R,Stz)=1 then continue; fi;
    tot.withMover:=tot.withMover+1;
    tr:=Filtered(AsList(RightTransversal(R,Stz)),r->not r in Stz);
    els:=List([1..150],k->PseudoRandom(Stz)*Random(tr));
    st:=VLocal(P,U,K,js[1],js[2],els);
    if st.tests>0 then tot.nonvac:=tot.nonvac+1; fi;
    tot.tests:=tot.tests+st.tests; tot.badstrict:=tot.badstrict+st.badstrictfail;
    tot.badtests:=tot.badtests+st.badtests;
    Print("nonvacuous ",[IdGroup(Q),IdGroup(N),Size(R),Index(R,Stz),Size(F),List(js[1],Size),Length(js[2]),st.movers,st.tests,st.badstrictfail,st.badtests],"\n");
  od;
end;
D8:=SmallGroup(8,3);; Q8:=SmallGroup(8,4);;
for Q in [D8,Q8] do
  for N in [DirectProduct(D8,D8),DirectProduct(D8,Q8),DirectProduct(Q8,Q8),SmallGroup(32,49),SmallGroup(32,50)] do
    Run(Q,N,25);
    Print("progress ",[IdGroup(Q),IdGroup(N)]," ",tot,"\n");
  od;
od;
Print("V5 PASS ",tot,"\n");
QUIT_GAP(0);
