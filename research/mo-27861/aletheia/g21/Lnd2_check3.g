Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);

LRel := function(P,N)
  local B,h,F;
  B:=Stabilizer(AutomorphismGroup(P),N,function(U,a) return Image(a,U); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N); F:=Image(h);
  return Kernel(ActionHomomorphism(B,AsList(F),
    function(v,a) return Image(h,Image(a,PreImagesRepresentative(h,v))); end));
end;

LDispOK := function(N,x,y)
  local n,d;
  for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(x,n);
    if d^-1*Image(y,d)<>One(N) then return false; fi;
  od;
  return true;
end;

LShearFamily := function(p,Q,m,baseN)
  local D,C,N,iD,iC,dg,t,tg,gens,a1i,a2i,A,Inn,a1,a2,hq,VQ,vg,av,act,P0,iso;
  D:=SmallGroup(p^3,baseN); C:=CyclicGroup(p^m); N:=DirectProduct(D,C);
  iD:=Embedding(N,1); iC:=Embedding(N,2);
  dg:=MinimalGeneratingSet(D); t:=Image(iC,GeneratorsOfGroup(C)[1]); tg:=t^(p^(m-1));
  gens:=[Image(iD,dg[1]),Image(iD,dg[2]),t];
  a1i:=[Image(iD,dg[1])*tg,Image(iD,dg[2]),t];
  a2i:=[Image(iD,dg[1]),Image(iD,dg[2])*tg,t];
  A:=AutomorphismGroup(N);
  Inn:=Subgroup(A,List(GeneratorsOfGroup(N),n->ConjugatorAutomorphism(N,n)));
  a1:=GroupHomomorphismByImages(N,N,gens,a1i);
  a2:=GroupHomomorphismByImages(N,N,gens,a2i);
  if a1=fail or a2=fail or not IsBijective(a1) or not IsBijective(a2) then Error("shears"); fi;
  if not ForAll([a1,a2,a1*a2],a->not a in Inn) then Error("inner shear"); fi;
  if not ForAll([a1,a2,a1*a2],a->ForAll(GeneratorsOfGroup(Centre(N)),z->Image(a,z)=z)) then Error("centre move"); fi;
  if not ForAll([a1,a2,a1*a2],a->ForAll([a1,a2,a1*a2],b->LDispOK(N,a,b))) then Error("double move"); fi;
  hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
  VQ:=Image(hq); vg:=MinimalGeneratingSet(VQ);
  if Length(vg)<>2 then Error("base rank"); fi;
  av:=GroupHomomorphismByImages(VQ,A,vg,[a1,a2]);
  act:=CompositionMapping(av,hq);
  if act=fail then Error("base action"); fi;
  P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0);
  return rec(P:=Image(iso),N:=Image(Embedding(P0,2)*iso),Q:=Image(Embedding(P0,1)*iso));
end;

LRunCheck3 := function()
  local p,m,qid,Q,case,N,R,gain,cases,profile,noninc,normQ;
  cases:=0; noninc:=0; profile:=[];
  for m in [1..7] do
    for qid in [[8,3],[8,4],[16,3]] do
      Q:=SmallGroup(qid[1],qid[2]);
      case:=LShearFamily(2,Q,m,3);
      R:=LRel(case.P,case.N);
      if not IsPGroup(R) then Error("binary family left p-group class"); fi;
      gain:=LogInt(Size(R),2)-LogInt(Size(case.N),2);
      if gain<=0 then noninc:=noninc+1; fi;
      cases:=cases+1; Add(profile,[2,qid,m,Size(case.N),Size(R),gain]);
      Print("BINARY Q=",qid," m=",m," |N|=",Size(case.N)," |R|=",Size(R)," gain=",gain,"\n");
    od;
  od;
  for m in [1..4] do
    for qid in [[27,3],[27,4]] do
      Q:=SmallGroup(qid[1],qid[2]);
      case:=LShearFamily(3,Q,m,4);
      R:=LRel(case.P,case.N);
      if not IsPGroup(R) or Size(R)<>3^LogInt(Size(R),3) then Error("ternary family left p-group class"); fi;
      gain:=LogInt(Size(R),3)-LogInt(Size(case.N),3);
      if gain<=0 then noninc:=noninc+1; fi;
      cases:=cases+1; Add(profile,[3,qid,m,Size(case.N),Size(R),gain]);
      Print("TERNARY Q=",qid," m=",m," |N|=",Size(case.N)," |R|=",Size(R)," gain=",gain,"\n");
    od;
  od;
  Print("SUMMARY cases=",cases," profiles=",Collected(List(profile,r->r[1])) ,
    " minGain=",Minimum(List(profile,r->r[6]))," nonincreasing=",noninc,"\n");
  if cases<>29 or noninc<>0 then Error("check3 totals"); fi;
  Print("Lnd2 CHECK3 PASS\n");
end;

LRunCheck3();
QUIT_GAP(0);
