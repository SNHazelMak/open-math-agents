Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);

LFixCentre := function(A,N)
  local C,z;
  C:=A;
  for z in GeneratorsOfGroup(Centre(N)) do C:=Stabilizer(C,z,function(v,a) return Image(a,v); end); od;
  return C;
end;
LDispOK := function(N,x,y)
  local n,d;
  for n in GeneratorsOfGroup(N) do
    d:=n^-1*Image(x,n);
    if d^-1*Image(y,d)<>One(N) then return false; fi;
  od;
  return true;
end;
LRel := function(P,N)
  local B,h,F;
  B:=Stabilizer(AutomorphismGroup(P),N,function(U,a) return Image(a,U); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N); F:=Image(h);
  return Kernel(ActionHomomorphism(B,AsList(F),
    function(v,a) return Image(h,Image(a,PreImagesRepresentative(h,v))); end));
end;

LRunCheck2 := function()
  local N,A,C,Inn,cs,cl,V,els,x,y,qid,Q,hq,VQ,vg,av,act,P0,iso,P,kern,R,gain,
        profile,covers,classes,minGain,noninc,struct,bases;
  N:=SmallGroup(16,3); A:=AutomorphismGroup(N); C:=LFixCentre(A,N);
  Inn:=Subgroup(A,List(GeneratorsOfGroup(N),n->ConjugatorAutomorphism(N,n)));
  cs:=ConjugacyClassesSubgroups(C);
  profile:=[]; covers:=0; classes:=0; minGain:=1000; noninc:=0;
  for cl in cs do
    V:=Representative(cl);
    if Size(V)<>4 or AbelianInvariants(V)<>[2,2] then continue; fi;
    els:=Filtered(AsList(V),a->a<>One(V));
    if not ForAll(els,a->not a in Inn) then continue; fi;
    if not ForAll(els,a->ForAll(els,b->LDispOK(N,a,b))) then continue; fi;
    classes:=classes+1; bases:=[];
    for x in els do for y in els do if x<>y then Add(bases,[x,y]); fi; od; od;
    for struct in bases do
      x:=struct[1]; y:=struct[2];
      for qid in [[8,3],[8,4],[16,3],[16,4],[16,6],[16,11],[16,12],[16,13]] do
        Q:=SmallGroup(qid[1],qid[2]);
        hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
        VQ:=Image(hq); vg:=MinimalGeneratingSet(VQ);
        if AbelianInvariants(VQ)<>[2,2] or Length(vg)<>2 then Error("unexpected Q"); fi;
        av:=GroupHomomorphismByImages(VQ,A,vg,[x,y]);
        if av=fail then Error("quotient action failed"); fi;
        act:=CompositionMapping(av,hq);
        P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0);
        P:=Image(iso); kern:=Image(Embedding(P0,2)*iso); R:=LRel(P,kern);
        if not IsPGroup(R) then Error("nonbinary relative group"); fi;
        gain:=LogInt(Size(R),2)-LogInt(Size(N),2);
        covers:=covers+1; minGain:=Minimum(minGain,gain);
        if gain<=0 then noninc:=noninc+1; fi;
        Add(profile,[qid,gain]);
      od;
    od;
  od;
  Print("SUMMARY classes=",classes," covers=",covers," minimumGain=",minGain,
    " nonincreasing=",noninc,"\n");
  for qid in [[8,3],[8,4],[16,3],[16,4],[16,6],[16,11],[16,12],[16,13]] do
    Print("Q ",qid," gains=",
      Collected(List(Filtered(profile,u->u[1]=qid),u->u[2])),"\n");
  od;
  if classes<>16 or covers<>768 or minGain<>4 or noninc<>0 then Error("check2 totals"); fi;
  Print("Lnd2 CHECK2 PASS\n");
end;

LRunCheck2();
QUIT_GAP(0);
