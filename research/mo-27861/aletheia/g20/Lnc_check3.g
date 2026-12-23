Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([160,100]);
LCRel:=function(P,N)
  local h,A,B;
  h:=NaturalHomomorphismByNormalSubgroup(P,N); A:=AutomorphismGroup(P);
  B:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  return Kernel(ActionHomomorphism(B,AsList(Image(h)),
    function(x,a) return Image(h,Image(a,PreImagesRepresentative(h,x))); end));
end;
LCstats:=[0,0,0,0,0,0];
LCProbe:=function(P,N)
  local h,Q,A,B,ij,d,ins,delta,V,Y,pr,cx,gh,gy,iso,U,T,ps,W,ww,a,z,w;
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  h:=h*IsomorphismPermGroup(Image(h)); Q:=Image(h);
  A:=LCRel(P,N); B:=ClosureGroup(A,Group(List(GeneratorsOfGroup(P),x->ConjugatorAutomorphism(P,x))));
  ij:=IsomorphismPermGroup(B); d:=DirectProduct(Q,Image(ij));
  ins:=u->Image(Embedding(d,2),Image(ij,u));
  delta:=x->Image(Embedding(d,1),Image(h,x))*ins(ConjugatorAutomorphism(P,x));
  V:=Group(List(GeneratorsOfGroup(A),ins),());
  Y:=ClosureGroup(V,Group(List(GeneratorsOfGroup(P),delta)));
  if Size(Y)<>Size(Q)*Size(A) then Error("T"); fi;
  LCstats[1]:=LCstats[1]+1;
  if Size(Y)>512 or not IsPGroup(Y) then return; fi;
  LCstats[2]:=LCstats[2]+1;
  pr:=Projection(d,1);
  iso:=IsomorphismPcGroup(Y); T:=Image(iso); U:=Image(iso,V);
  gh:=MinimalGeneratingSet(Q); gy:=MinimalGeneratingSet(T);
  cx:=function(q)
    local y,im,b;
    im:=[];
    for y in gy do
      b:=PreImagesRepresentative(iso,y);
      Add(im,Image(iso,b*Image(Embedding(d,1),Comm(Image(pr,b),q))));
    od;
    return GroupHomomorphismByImages(T,T,gy,im);
  end;
  ps:=List(gh,cx);
  if ForAny(ps,w->w=fail or not IsBijective(w)) then Error("canonical lift"); fi;
  a:=GroupHomomorphismByImages(Q,Group(ps),gh,ps);
  if a=fail or Kernel(a)<>Centre(Q) then Error("section"); fi;
  W:=LCRel(T,U); ww:=GeneratorsOfGroup(W);
  if not ForAll(ps,f->ForAll(ww,w->w^f in W)) then Error("action"); fi;
  if not ForAll(ps,f->ForAll(ww,w->ForAll(ps,g->Comm(Comm(w,f),g)=One(W)))) then Error("square"); fi;
  if Size(W)<>1 and IsPGroup(W) then LCstats[3]:=LCstats[3]+1; fi;
  if ForAny(ps,f->ForAny(ww,w->w^f<>w)) then LCstats[4]:=LCstats[4]+1; fi;
  if Size(W)<=Size(U) then LCstats[5]:=LCstats[5]+1; fi;
  # Commuting with lifts of both generator conjugations is equivalent
  # to fixing the distinguished derived lift.
  z:=Image(iso,Image(Embedding(d,1),Comm(gh[1],gh[2])));
  for w in ww do
    if (Image(w,z)=z)<>ForAll(ps,f->w^f=w) then Error("evaluation"); fi;
  od;
  if not IsSubgroup(Centre(P),N) then LCstats[6]:=LCstats[6]+1; fi;
end;
Print("[all, T p-group <=512, nontrivial p-kernel at T^2, nontrivial section action at T^2, nonincreasing second edge, noncentral original kernel tested]\n");
for LCn in [16,32,81] do
  LCstats:=[0,0,0,0,0,0];
  for LCi in [1..NrSmallGroups(LCn)] do
    LCP:=SmallGroup(LCn,LCi);
    for LCN in NormalSubgroups(LCP) do
      if Index(LCP,LCN) in [8,27] and not IsAbelian(LCP/LCN) then LCProbe(LCP,LCN); fi;
    od;
  od;
  Print(LCn," ",LCstats,"\n");
od;
# The direct control has a centre exponent strictly above exp(Q^ab)
# both before and after a step. This tests the independent high-order line.
LCexp:=0;
LCt:=fail;
for LCn in [16,32,64] do
  LCQ:=SmallGroup(8,3); LCP:=DirectProduct(LCQ,CyclicGroup(LCn));
  LCN:=Image(Embedding(LCP,2)); LCS:=Image(Embedding(LCP,1));
  LCR:=LCRel(LCP,LCN); LCZ:=Centre(LCR); LCexp:=Exponent(LCZ);
  if LCexp<=2 or LCexp>LCn then Error("exponent"); fi;
  LCf:=First(AsList(LCZ),x->Order(x)=LCexp);
  LCt:=LCf^(LCexp/2);
  if not ForAll(GeneratorsOfGroup(LCS),x->Image(LCt,x)=x) or
     ForAll(GeneratorsOfGroup(LCN),x->Image(LCt,x)=x) then Error("high-order line"); fi;
  Print("direct [|N|,|R|,exp Z(R),rank Z(R)] = ",[LCn,Size(LCR),LCexp,Length(AbelianInvariants(LCZ))],"\n");
od;
Print("Lnc CHECK3 PASS\n");
QUIT_GAP(0);
