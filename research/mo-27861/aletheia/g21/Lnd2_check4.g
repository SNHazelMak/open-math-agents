Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);

Rel := function(P,N)
  local B,h,F;
  B:=Stabilizer(AutomorphismGroup(P),N,function(U,a) return Image(a,U); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N); F:=Image(h);
  return Kernel(ActionHomomorphism(B,AsList(F),
    function(x,a) return Image(h,Image(a,PreImagesRepresentative(h,x))); end));
end;
FixCentre := function(A,N)
  local C,z; C:=A;
  for z in GeneratorsOfGroup(Centre(N)) do C:=Stabilizer(C,z,function(x,a) return Image(a,x); end); od;
  return C;
end;
DispOK := function(N,x,y)
  local n,d;
  for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(x,n);
    if d^-1*Image(y,d)<>One(N) then return false; fi;
  od;
  return true;
end;

BuildSeed := function()
  local N,A,C,Inn,cs,cl,V,els,x,y,Q,hq,VQ,vg,av,act,P0,iso,P,kern,comp;
  N:=SmallGroup(16,3); A:=AutomorphismGroup(N); C:=FixCentre(A,N);
  Inn:=Subgroup(A,List(GeneratorsOfGroup(N),n->ConjugatorAutomorphism(N,n)));
  cs:=ConjugacyClassesSubgroups(C);
  cl:=cs[17]; V:=Representative(cl);
  els:=Filtered(AsList(V),a->a<>One(C)); x:=els[1]; y:=els[2];
  Q:=SmallGroup(8,3); hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
  VQ:=Image(hq); vg:=MinimalGeneratingSet(VQ);
  av:=GroupHomomorphismByImages(VQ,A,vg,[x,y]); act:=CompositionMapping(av,hq);
  P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0);
  P:=Image(iso); kern:=Image(Embedding(P0,2)*iso); comp:=Image(Embedding(P0,1)*iso);
  return rec(P:=P,N:=kern,S:=comp);
end;

PsiSucc := function(P,N,S,q)
  local gens,imgs,n,s;
  gens:=Concatenation(MinimalGeneratingSet(N),MinimalGeneratingSet(S));
  imgs:=[];
  for n in MinimalGeneratingSet(N) do Add(imgs,n); od;
  for s in MinimalGeneratingSet(S) do Add(imgs,s^q); od;
  return GroupHomomorphismByImages(P,P,gens,imgs);
end;

SuccessorCover := function(P,N,S,R)
  local ri,pcR,sg,actimgs,act,P0,iso;
  ri:=IsomorphismPcGroup(R); pcR:=Image(ri); sg:=MinimalGeneratingSet(S);
  actimgs:=List(sg,q->GroupHomomorphismByImages(pcR,pcR,AsList(Pcgs(pcR)),
    List(Pcgs(pcR),g->Image(ri,PsiSucc(P,N,S,q)^-1*
      PreImagesRepresentative(ri,g)*PsiSucc(P,N,S,q)))));
  act:=GroupHomomorphismByImages(S,Group(actimgs),sg,actimgs);
  if act=fail then Error("successor action failed"); fi;
  P0:=SemidirectProduct(S,act,pcR); iso:=IsomorphismPcGroup(P0);
  return rec(P:=Image(iso),N:=Image(Embedding(P0,2)*iso),
    S:=Image(Embedding(P0,1)*iso));
end;

state:=BuildSeed();
if IdGroup(state.P)<>[128,1401] or Size(state.N)<>16 then Error("wrong seed"); fi;
for level in [0..2] do
  Print("LEVEL ",level," P=",Size(state.P)," kernel=",Size(state.N),
    " class=",NilpotencyClassOfGroup(state.P),"\n");
  rr:=Rel(state.P,state.N);
  Print("LEVEL ",level," R=",Size(rr)," R/kernel gain=",
    LogInt(Size(rr),2)-LogInt(Size(state.N),2)," Rpgroup=",IsPGroup(rr),
    " factors=",Collected(Factors(Size(rr))),"\n");
  if level=2 or not IsPGroup(rr) then break; fi;
  state:=SuccessorCover(state.P,state.N,state.S,rr);
od;
Print("Lnd2 CHECK4 PASS\n");
QUIT_GAP(0);
